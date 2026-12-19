module

public import ZkLeanVM.Extract.Sound

@[expose] public section

/-!
# Work of the direct extractor

Counts are for arbitrary input, including rejected proofs. One read of the raw
log is necessary even for free coin queries. Only permutation entries are indexed.
The costs of field operations and the scalar decoder are separate.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Fs ZkLeanVM.Whir
open ZkLeanVM.Terminal

theorem selectRow_spec {rows : List ProfileRow} {lb : ℕ} {t : Array F} {d : ZkHeader} {r : ProfileRow}
    (h : selectRow rows lb t = some (d, r)) :
    r ∈ rows ∧ d.bounded lb = true ∧ r.cfg.numVariables = d.nVars lb := by
  cases hh : readHeader t with
  | none => simp [selectRow, hh] at h
  | some c =>
    cases hb : c.bounded lb with
    | false => simp [selectRow, hh, hb] at h
    | true =>
      cases hs : findRow rows c.invRate.val (c.nVars lb) with
      | none => simp [selectRow, hh, hb, hs] at h
      | some a =>
        simp [selectRow, hh, hb, hs] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨List.mem_of_find?_eq_some hs, hb, (findRow_key hs).2⟩

/-- Sizes used for the first opening. No bounds on the contents of the log or proof. -/
def rowBounds (r : ProfileRow) : Bool :=
  let o := r.cfg.oracle 0
  let k := zD r.cfg 0
  let m := multiplicity r
  let a := certA r.certificates 0
  decide (o.fold = 6 ∧ o.logHeight ≤ 24 ∧ oracleListBound r.cfg r.certificates 0 ≤ 32 ∧
    k ≤ 2 ^ o.logHeight ∧ m ≤ 22 ∧ (m*a - 1) / (k - 1) ≤ 31)

theorem direct_row_bounds : directRows.all rowBounds = true := by decide +kernel

variable (backend : Decoder.Backend)

theorem decoding_cost {r : ProfileRow} (hr : r ∈ directRows) (u : Masked.ColumnTable) :
    let o := r.cfg.oracle 0
    let run := Masked.recover (decoder backend r) (2 ^ o.logHeight) (zD r.cfg 0) (domPt o.logHeight)
      (certA r.certificates 0) o.fold u
    run.decodes = 64 ∧ run.tests ≤ 66560 ∧ run.blocks.length ≤ 32 := by
  have g := List.all_eq_true.mp direct_decoder_checked r hr
  have h := List.all_eq_true.mp direct_rows_checked r hr
  have pos := lt_of_lt_of_le (Nat.two_pow_pos _) (decoder_complete backend g).2.1
  have code := (CheckedRow.ofChecks h).params.code 0 (Nat.zero_le _)
  have sz := List.all_eq_true.mp direct_row_bounds r hr
  simp only [rowBounds, decide_eq_true_eq] at sz
  obtain ⟨fold, _, bound, _⟩ := sz
  obtain ⟨n, tested⟩ := Masked.work pos code (decoder_length backend g) (r.cfg.oracle 0).fold u
  have len := Masked.length_le pos code (decoder backend r) (r.cfg.oracle 0).fold u
  refine ⟨n.trans (by rw [fold]; rfl), tested.trans ?_, len.trans bound⟩
  rw [fold]
  exact Nat.add_le_add (Nat.mul_le_mul_left 64 bound)
    (Nat.mul_le_mul_left 63 (Nat.pow_le_pow_left bound 2))

theorem candidate_bounds (p : Program) (log : Log) (b : Proof) :
    (executionCandidates backend directRows p log b).length ≤ 32 ∧
      ∀ e ∈ executionCandidates backend directRows p log b, e.steps ≤ maxSteps ∧ e.memory.size ≤ 2 ^ 26 := by
  simp only [executionCandidates]
  split
  · simp
  · next d r hit =>
      obtain ⟨hr, size, _⟩ := selectRow_spec hit
      simp only [ZkHeader.bounded, decide_eq_true_eq] at size
      constructor
      · simp only [decodeRow, List.length_map]
        split
        · simp
        · rw [Masked.tables, List.length_map]
          exact (decoding_cost backend hr _).2.2
      intro e mem
      obtain ⟨pol, _, rfl⟩ := List.mem_map.mp mem
      exact ⟨Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) size.2.2.1.2) 1,
        Nat.pow_le_pow_right (by decide) size.2.1.2⟩

theorem merkle_lookups {r : ProfileRow} (hr : r ∈ directRows) (get : Merkle.Index) (root : List F) :
    let o := r.cfg.oracle 0
    let fuel := o.logHeight + leafWidth (2 ^ o.fold) / 8
    ((List.range (2 ^ o.logHeight)).map fun i =>
      (Merkle.read get fuel root o.logHeight i).1).sum ≤ 33 * 2 ^ o.logHeight := by
  have sz := List.all_eq_true.mp direct_row_bounds r hr
  simp only [rowBounds, decide_eq_true_eq] at sz
  obtain ⟨fold, height, _⟩ := sz
  dsimp only
  have h : (r.cfg.oracle 0).logHeight + leafWidth (2 ^ (r.cfg.oracle 0).fold) / 8 ≤ 33 := by
    rw [fold]
    exact Nat.add_le_add_right height 9
  calc
    _ ≤ ((List.range (2 ^ (r.cfg.oracle 0).logHeight)).map fun _ => (33 : ℕ)).sum :=
      List.sum_le_sum (fun i _ => (Merkle.lookups _ _ _ _ _).trans h)
    _ ≤ _ := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range, Nat.mul_comm]

/-- A direct codeword has twice as many base symbols as the padded witness table. -/
theorem layout {r : ProfileRow} (hr : r ∈ directRows) :
    2 ^ (r.cfg.oracle 0).fold * 2 ^ (r.cfg.oracle 1).vars = 2 ^ r.cfg.numVariables ∧
      2 ^ r.cfg.numVariables = 32 * 2 ^ (r.cfg.oracle 0).logHeight := by
  have ok : (directRows.all fun a => decide
      ((a.cfg.oracle 0).fold + (a.cfg.oracle 1).vars = a.cfg.numVariables ∧
        a.cfg.numVariables = 5 + (a.cfg.oracle 0).logHeight)) = true := by decide +kernel
  obtain ⟨width, size⟩ := of_decide_eq_true (List.all_eq_true.mp ok r hr)
  rw [← pow_add, width, size, pow_add]
  exact ⟨rfl, rfl⟩

/-- Both the exact-word and list-decoding branches reconstruct the same number of
table entries, even for an adversarially chosen word. -/
theorem decoded_table_size {r : ProfileRow} (hr : r ∈ directRows) {w : Word} {tab : List EF}
    (mem : tab ∈ decodeRow backend r w) :
    tab.length = 2 ^ (r.cfg.oracle 0).fold * 2 ^ (r.cfg.oracle 1).vars := by
  simp only [decodeRow] at mem
  split at mem
  · next msg yes =>
      obtain rfl := List.mem_singleton.mp mem
      unfold Transform.tryTable at yes
      split at yes
      case isFalse => contradiction
      dsimp only at yes
      split at yes
      case isFalse => contradiction
      cases yes
      simp only [List.length_flatMap, Transform.messageColumn, length_evalsOf, List.map_const',
        List.length_map, List.length_range, List.sum_replicate, smul_eq_mul]
  · obtain ⟨cs, ok, rfl⟩ := List.mem_map.mp mem
    have g := List.all_eq_true.mp direct_decoder_checked r hr
    have pos := lt_of_lt_of_le (Nat.two_pow_pos _) (decoder_complete backend g).2.1
    have width := (Masked.sound pos ok).2.1
    rw [List.length_map] at width
    simp only [List.length_flatMap, length_evalsOf, List.map_const', width,
      List.sum_replicate, smul_eq_mul]

/-- The header cannot name a short row and request a disproportionately long replay. -/
private theorem trace_room (d : ZkHeader) (lb : ℕ) :
    2 ^ d.memory.val + 2 ^ d.execution.val ≤ 2 ^ d.nVars lb := by
  have h : d.execution.val ≤ max lb
      ([d.execution.val, d.extension.val, d.poseidon.val].foldl max 0) := by
    simp only [List.foldl_cons, List.foldl_nil]
    omega
  unfold ZkHeader.nVars
  refine le_trans ?_ (le_two_pow_log2Ceil _)
  exact le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- Budget all candidate replays and extracted memories, even on a rejection. -/
theorem replay_size {p : Program} {b : Proof} {d : ZkHeader} {r : ProfileRow}
    (hit : selectRow directRows (logCode p) b.transcript = some (d, r)) (log : Log) :
    ((executionCandidates backend directRows p log b).map fun e => e.memory.size + e.steps + 1).sum ≤
      1024 * 2 ^ (r.cfg.oracle 0).logHeight := by
  have count := (candidate_bounds backend p log b).1
  obtain ⟨hr, _, eq⟩ := selectRow_spec hit
  refine le_trans (List.sum_le_length_nsmul _ (2 ^ r.cfg.numVariables) ?_) ?_
  · intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    simp only [executionCandidates, hit] at he
    obtain ⟨tab, _, rfl⟩ := List.mem_map.mp he
    rw [eq]
    change 2 ^ d.memory.val + (2 ^ d.execution.val - 1) + 1 ≤ _
    rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.two_pow_pos _)]
    exact trace_room _ _
  · rw [List.length_map, smul_eq_mul, (layout hr).2, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 32 count)

/-- The full pool, counting instruction fetches and all requested extension terms.
Malformed programs are rejected by programOK before any replay. -/
theorem replay_cost {p : Program} {b : Proof} {d : ZkHeader} {r : ProfileRow}
    (hit : selectRow directRows (logCode p) b.transcript = some (d, r)) (log : Log)
    (ok : programOK p = true) :
    ((executionCandidates backend directRows p log b).map fun e =>
      (Replay.run p e.memory e.steps ⟨0, e.fp⟩ 0).1).sum ≤
        2^34 * 2 ^ (r.cfg.oracle 0).logHeight := by
  have work := Nat.mul_le_mul_left (2^24) (replay_size backend hit log)
  rw [← Nat.mul_assoc] at work
  refine le_trans ?_ work
  generalize executionCandidates backend directRows p log b = es
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add (2^24) (e.memory.size + e.steps + 1)]
    refine Nat.add_le_add ?_ ih
    have h := Replay.work_le p e.memory ((program_iff p).mp ok) e.steps ⟨0, e.fp⟩ 0
    rw [zero_add] at h
    exact h.trans (Nat.mul_le_mul_left _ (by omega))

end ZkLeanVM.Extract
