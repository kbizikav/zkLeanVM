module

public import ZkGuest.Node.ReductionProof
public import ZkGuest.ReaderEvidence
public import ZkLeanVM.Chain.Probability

@[expose] public section

/-! Soundness of the two bytecode reductions chosen after a shared
permutation transcript. The checker appends its own queries to that transcript. -/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Guest ZkGuest.Recursion

namespace ReductionProof

open Sponge

variable {σ : Relabel} {E : Edges} {k : Reduction.Key} {p : ReductionProof} {n : ℕ}

private theorem layout (ok : p.wellShaped k = true) :
    (p.claims.length = 2 ∧ ∀ c ∈ p.claims, c.1.length = k.n) ∧
      p.coeffs.length = k.n ∧ ∀ r ∈ p.coeffs, r.length = 3 := by
  simpa only [wellShaped, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc] using ok

private theorem data_width {cs : List BClaim}
    (ok : cs.length = 2 ∧ ∀ c ∈ cs, c.1.length = n) :
    (cs.flatMap flatClaim).length = 2 * (5 * (n + 1) + ClaimReduction.padding n) := by
  have len : ∀ c ∈ cs, (flatClaim c).length = 5 * (n + 1) + ClaimReduction.padding n :=
    fun c hc => flatClaim_length (ok.2 c hc)
  rw [List.length_flatMap, List.map_congr_left len, List.map_const',
    List.sum_replicate, smul_eq_mul, ok.1]

def calls (k : Reduction.Key) : ℕ :=
  2 * (5 * (k.n + 1) + ClaimReduction.padding k.n) / 8 + 1 + 2 * k.n

private theorem rounds_cost (s : List F) (rows : List (List EF)) :
    (rounds oraclePermutation s rows).QueryCostAtMost permutationCallCost (2 * rows.length) := by
  induction rows generalizing s with
  | nil => trivial
  | cons r rs ih =>
    rw [rounds, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact qc_bind _ _ (feed_cost _ _ _) fun _ =>
      qc_bind (n₂ := 0) _ _ (ih _) fun _ => trivial

theorem inconsistent_cost (k : Reduction.Key) (p : ReductionProof) :
    (p.inconsistentWith oraclePermutation k).QueryCostAtMost permutationCallCost (calls k) := by
  rw [inconsistentWith]
  refine qc_bind (n₁ := calls k) (n₂ := 0) _ _ ?_ (fun _ => trivial)
  rw [verifyWith]
  split
  · next h =>
    obtain ⟨sz, len, _⟩ := layout h
    rw [seed, calls, ← data_width sz, ← len]
    exact qc_bind _ _ (feed_cost _ _ _) fun _ =>
      qc_bind (n₂ := 0) _ _ (rounds_cost _ _) fun _ => trivial
  · trivial

private theorem draw_eq (e : Edge) : draw e.2.toList = Reduction.challenge e := by
  change (embedEF ((rateOf e.2).take 5)).headD 0 = _
  rw [rateOf_eq]
  rfl

private theorem block_eq (row : List EF) :
    embedEF (row.flatMap EF.toList) = row := by
  induction row with
  | nil => rfl
  | cons c cs ih =>
    change c :: embedEF (cs.flatMap EF.toList) = _
    rw [ih]

private theorem checked_rounds {rows : List (List EF)} {rs : List (List EF × EF)}
    {e : Edge} {v z : EF} (ok : NoFail (relabel σ E))
    (width : ∀ row ∈ rows, row.length = 3)
    (run : MayIn E (rounds oraclePermutation e.2.toList rows) rs)
    (eq : sumcheckClaim v rs = some z) :
    rs.length = rows.length ∧ Reduction.Rounds E e v (rs.map Prod.snd) z := by
  induction rows generalizing e v rs with
  | nil =>
    change rs = [] at run
    subst rs
    have vz : v = z := Option.some.inj eq
    exact ⟨rfl, vz ▸ .done⟩
  | cons r rows ih =>
    rw [rounds, mayIn_bind] at run
    obtain ⟨s, first, rest⟩ := run
    obtain ⟨tail, recRun, ret⟩ := (mayIn_bind _ _ _ _).mp rest
    change rs = (r, draw s) :: tail at ret
    subst rs
    let data := r.flatMap EF.toList ++ [0]
    have hl : data.length = 16 := by
      unfold data
      rw [List.length_append, length_flatMap_toList, width r (List.mem_cons_self ..)]
      rfl
    obtain ⟨log, hs⟩ := feed_logged ok (by simp) (show data.length = 8 * 2 from hl) first
    have hx : (data.take 8).length = 8 := by simp [hl]
    have hy : (data.drop 8).length = 8 := by simp [hl]
    have parts : data.take 8 ++ data.drop 8 = data := List.take_append_drop 8 data
    have two : Logged (edgeValue E) E (0 + 2) e.2.toList
        (data.take 8 ++ data.drop 8 ++ []) := by rw [List.append_nil, parts]; exact log
    obtain ⟨a, b, ha, hb, hout, _⟩ := two.two hx hy
    rw [parts] at hout
    have state : s = b.2.toList := hs.trans hout.symm
    rw [state] at recRun eq ⊢
    rw [draw_eq, sumcheckClaim] at eq
    split at eq
    · next sum =>
      obtain ⟨len, h⟩ := ih (fun row mem => width row (List.mem_cons_of_mem _ mem)) recRun eq
      rw [draw_eq, List.length_cons, List.length_cons, List.map_cons]
      refine ⟨congrArg Nat.succ len,
        .step (block := r.flatMap EF.toList) ha hb parts ?_ ?_⟩
      · rwa [block_eq]
      · rwa [block_eq]
    · contradiction

theorem consistent {k : Reduction.Key} (ok : k.Good E)
    (size : k.table.bytecode.length = 2 ^ k.n)
    (run : MayIn E (p.inconsistentWith oraclePermutation k) true) : False := by
  rw [inconsistentWith, mayIn_bind] at run
  obtain ⟨pass, verify, ret⟩ := run
  have test : (pass && decide (p.claims.map Prod.snd ≠
      (p.claims.map Prod.fst).map (evalMultilinearByEvals (progTable k.table)))) = true :=
    Eq.symm ret
  obtain ⟨rfl, wrong⟩ := Bool.and_eq_true _ _ |>.mp test
  rw [verifyWith] at verify
  split at verify
  · next shape =>
    obtain ⟨start, seedRun, rest⟩ := (mayIn_bind _ _ _ _).mp verify
    obtain ⟨rs, loop, result⟩ := (mayIn_bind _ _ _ _).mp rest
    obtain ⟨sz, len, widths⟩ := layout shape
    let batch : Reduction.Batch k.n := ⟨p.claims, fun _ => 0, by rw [sz.1]; decide, sz.2⟩
    let data := p.claims.flatMap flatClaim
    have aligned := flatClaims_aligned p.claims
    have full : (batch.countBlock ++ data).length = 8 * (data.length / 8 + 1) := by
      have head : batch.countBlock.length = 8 := rfl
      rw [List.length_append, head, Nat.mul_add, Nat.mul_one, ← show data.length = 8 * _ from aligned,
        Nat.add_comm]
    obtain ⟨log, state⟩ := feed_logged (state := List.ofFn k.iv) ok.1 (by simp) full seedRun
    obtain ⟨e, first, value⟩ := log.seed (by simp) rfl aligned
    let point := rs.map Prod.snd
    let out : BClaim := (point, evalMultilinearByEvals (progTable k.table) point)
    have eq : sumcheckClaim (evalUnivariate batch.values (draw start)) rs =
        some (out.2 * claimsWeight (draw start) batch.points point) :=
      beq_iff_eq.mp (Eq.symm result)
    have origin : start = e.2.toList := state.trans value.symm
    rw [origin] at loop eq
    rw [draw_eq] at eq
    obtain ⟨count, accepted⟩ := checked_rounds ok.1 widths loop eq
    have n : out.1.length = k.n := (List.length_map ..).trans (count.trans len)
    have good := Reduction.Key.sound ok (out := out) (cs := p.claims)
      ⟨batch, e, rfl, n, first, accepted⟩ ⟨size.trans (congrArg (2 ^ ·) n.symm), rfl⟩
    apply of_decide_eq_true wrong
    rw [List.map_map]
    exact List.map_congr_left fun c hc => (good c hc).2.symm
  · change true = false at verify
    contradiction

end ReductionProof

abbrev Batches := ReductionProof × ReductionProof

def batchTest {m : Type → Type} [Monad m] (π : List F → m (List F)) : Option Batches → m Bool
  | none => pure false
  | some (l, r) => do
    let a ← l.inconsistentWith π liftKey
    let b ← r.inconsistentWith π pairKey
    return a || b

theorem batchTest_fixed (v : Option Batches) :
    batchTest (m := Id) Poseidon.permute v = v.any inconsistentReduction := by
  cases v <;> rfl

def batchCalls : ℕ := ReductionProof.calls liftKey + ReductionProof.calls pairKey

theorem batch_size : batchCalls = 146 := by decide +kernel

private theorem check_cost (v : Option Batches) :
    (batchTest oraclePermutation v).QueryCostAtMost permutationCallCost batchCalls := by
  rcases v with _ | ⟨l,r⟩
  · trivial
  · rw [batchTest]
    exact qc_bind _ _ (ReductionProof.inconsistent_cost _ _) fun _ =>
      qc_bind (n₂ := 0) _ _ (ReductionProof.inconsistent_cost _ _) fun _ => trivial

private theorem batch_failure {E : Edges} {v : Option Batches}
    (run : MayIn E (batchTest oraclePermutation v) true) :
    ¬ ∀ k ∈ [liftKey, pairKey], k.Good E := by
  intro good
  rcases v with _ | ⟨l,r⟩
  · change true = false at run
    contradiction
  rw [batchTest, mayIn_bind] at run
  obtain ⟨a, left, rest⟩ := run
  obtain ⟨b, right, ret⟩ := (mayIn_bind _ _ _ _).mp rest
  change true = (a || b) at ret
  rcases Bool.or_eq_true _ _ |>.mp ret.symm with rfl | rfl
  · exact ReductionProof.consistent (good liftKey (by simp)) lift_width left
  · exact ReductionProof.consistent (good pairKey (by simp)) pair_width right

noncomputable def batchError (q : ℕ) : ℚ :=
  let n := q + batchCalls
  if n < stateCount then 2 * (n * fsDelta Reduction.error n) else 1

/-- The two pairs of claims and all coefficient triples may be selected after
adaptive forward and inverse calls. Their challenges use the same permutation. -/
theorem batch_soundness {q : ℕ} (A : Comp (Option Batches))
    (cost : A.QueryCostAtMost permutationCallCost q) :
    Pr (Rpm.run (A >>= batchTest oraclePermutation)) (· = true) ≤ batchError q := by
  unfold batchError
  dsimp only
  split
  swap
  · exact pr_le_one _ _
  rename_i small
  let game := A >>= batchTest oraclePermutation
  have bound := Protocol.pr_bad_keys game small (qc_bind A _ cost check_cost) [liftKey, pairKey]
  have eq : Pr (Rpm.run game) (· = true) =
      Pr ((game.interp lazyPermutation).run []) (fun o => o.1 = true) := by
    change Pr (Prod.fst <$> (game.interp lazyPermutation).run []) _ = _
    rw [pr_eq_ex, ex_map, pr_eq_ex]
    rfl
  rw [eq]
  simp only [List.length_cons, List.length_nil] at bound
  refine (pr_mono_may _ ?_).trans bound
  rintro ⟨r, E⟩ run (hit : r = true)
  subst r
  obtain ⟨v, M, _, test⟩ := (runs_bind _ _ _ _ _).mp run
  exact batch_failure (runs_mayIn _ test (fun _ h => h))

theorem batch_error_40 : batchError (2 ^ 40) < 1 / 2 ^ 112 := by
  rw [batchError, batch_size, Reduction.error, card_EF]
  decide +kernel

end ZkGuest.Node
