module

public import ZkLeanVM.Extract.Source
public import ZkLeanVM.Extract.Cost

@[expose] public section

/-! A word may decode to several tables. If a table agrees with the log on
enough rows to share k with every candidate, it fixes the only possible output. -/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Fs ZkLeanVM.Whir ZkLeanVM.Terminal
open Polynomial

private theorem unique_columns {h k w a b : ℕ} {u : Masked.ColumnTable} {p q : List EF[X]}
    (small : h ≤ 24) (enough : 2 ^ h + (k - 1) < a + b)
    (left : CClose (2 ^ h) k w (domPt h) a u p)
    (right : CClose (2 ^ h) k w (domPt h) b u q) : p = q := by
  by_contra diff
  let A := CAgrF (2 ^ h) (domPt h) u
  have union : (A p ∪ A q).card ≤ 2 ^ h := by
    simpa using (Finset.card_le_univ (A p ∪ A q))
  have inter := card_inter_CAgrF_le (domPt_inj small) u left.1 right.1 left.2.1 right.2.1 diff
  apply enough.not_ge
  calc
    a + b ≤ (A p).card + (A q).card := by
      simp only [A, card_CAgrF]
      exact Nat.add_le_add left.2.2 right.2.2
    _ = _ := (Finset.card_union_add_card_inter (A p) (A q)).symm
    _ ≤ _ := Nat.add_le_add union inter

theorem recover_plain (backend : Decoder.Backend) {cfg : WhirConfig} {a b mult lb : ℕ}
    {t : Array F} {get : List F → Word} {e v : Execution} {check : Execution → Bool}
    (ok : Plain.checks cfg a mult = true) (threshold : a ≤ b)
    (enough : 2 ^ lh cfg 0 + (2 ^ nv cfg 1 - 1) < a + b)
    (src : Committed cfg b lb t get e) (valid : v.steps ≤ maxSteps → check v = true) :
    (plainExecutions backend cfg a mult lb t get).find? check = some v ↔ v = e := by
  obtain ⟨d, p, bounds, size, head, close, eq⟩ := src
  have near : Committed cfg a lb t get e :=
    ⟨d, p, bounds, size, head, ⟨close.1, threshold.trans close.2⟩, eq⟩
  obtain ⟨mem, steps⟩ := plainExecutions_mem backend ok near
  have only : ∀ e' ∈ plainExecutions backend cfg a mult lb t get, e' = e := by
    intro e' he
    obtain ⟨d', p', _, _, head', other, eq'⟩ := plainExecutions_source backend ok he
    have same : d' = d := by
      cases d
      cases d'
      simpa [ZkHeader.cells] using head'.trans head.symm
    obtain ⟨left, first, repl⟩ := Plain.columns other
    obtain ⟨right, second, orig⟩ := Plain.columns close
    have cols := unique_columns (of_decide_eq_true ok).1 enough first second
    rw [eq', same, ← repl, cols, orig, eq]
  constructor
  · exact fun hit => only _ (List.mem_of_find?_eq_some hit)
  rintro rfl
  cases hit : (plainExecutions backend cfg a mult lb t get).find? check with
  | none =>
    have bad := List.find?_eq_none.mp hit _ mem
    simp [valid steps] at bad
  | some f => exact congrArg some (only f (List.mem_of_find?_eq_some hit))

/-- Enough rows to force an exact match with every direct list candidate. -/
def directRecoveryRows (r : ProfileRow) :=
  2 ^ (r.cfg.oracle 0).logHeight - (certA r.certificates 0 - zD r.cfg 0)

private theorem direct_threshold :
    (directRows.all fun r =>
      let a := certA r.certificates 0
      let n := 2 ^ (r.cfg.oracle 0).logHeight
      decide (a ≤ directRecoveryRows r ∧ n + (zD r.cfg 0 - 1) < a + directRecoveryRows r ∧
        1024 * directRecoveryRows r ≤ 843 * n)) = true := by
  decide +kernel

theorem direct_recovery_rate {r : ProfileRow} (mem : r ∈ directRows) :
    1024 * directRecoveryRows r ≤ 843 * 2 ^ (r.cfg.oracle 0).logHeight :=
  (of_decide_eq_true (List.all_eq_true.mp direct_threshold _ mem)).2.2

theorem recover_direct (backend : Decoder.Backend) {p : Program} {x : List F}
    {log : Log} {b : Proof} {d : ZkHeader} {r : ProfileRow} {cols : List EF[X]} {e v : Execution}
    (sel : selectRow directRows (logCode p) b.transcript = some (d, r))
    (src : ZClose0 r.cfg (directRecoveryRows r)
      (Merkle.word (index log).get (firstRoot b.transcript) (2^(r.cfg.oracle 0).fold)) cols)
    (eq : e = d.recover (logCode p) (colTable (r.cfg.oracle 1).vars cols)) :
    extract backend directRows p x log b = some v ↔
      v = e ∧ p.WellFormed ∧ v.Valid Poseidon.permute p x := by
  have mem := (selectRow_spec sel).1
  obtain ⟨near, enough, _⟩ := of_decide_eq_true (List.all_eq_true.mp direct_threshold _ mem)
  let spec := CheckedRow.ofChecks (cs := r.certificates) (mask := r.maskCert)
    (List.all_eq_true.mp direct_rows_checked r mem)
  have forced {y : Execution} (hit : extract backend directRows p x log b = some y) : y = e := by
    obtain ⟨d', r', ps, row, close, outEq⟩ := extract_source backend direct_decoder_checked hit
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (row.symm.trans sel))
    rw [outEq, unique_columns spec.height enough close src, eq]
  constructor
  · intro hit
    exact ⟨forced hit, extract_wellFormed backend hit, extract_valid backend hit⟩
  rintro ⟨same, wf, valid⟩
  subst v
  obtain ⟨full, size, field⟩ := decoder_complete backend (List.all_eq_true.mp direct_decoder_checked _ mem)
  have candidate : e ∈ executionCandidates backend directRows p log b := by
    simp only [executionCandidates_eq, sel]
    refine List.mem_map.mpr ⟨colTable (r.cfg.oracle 1).vars cols, ?_, (unpack_eq ..).trans eq.symm⟩
    exact decodeTables_complete spec.height spec.dimension full size field
      (fun _ _ => zkTable_base _ _ _ _) ⟨src.1, src.2.1, near.trans src.2.2⟩
  have steps := ((candidate_bounds backend p log b).2 e candidate).1
  obtain ⟨out, hit, _⟩ := extract_of_candidate backend wf candidate steps valid
  exact hit.trans (congrArg some (forced hit))

end ZkLeanVM.Extract
