module

public import ZkGuest.Node.Collision
public import ZkGuest.Node.Knowledge
public import ZkGuest.Node.Simulation

@[expose] public section

/-! Reduction to three tests on the fixed primitive. Only two batches of claims
and coefficients, two 136-cell messages, or standalone Lift proofs are
passed to a test. The tests never inspect the parent VM. -/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Terminal ZkLeanVM.Extract ZkLeanVM.Guest ZkGuest.Recursion
open ZkGuest.Fixture.Base

variable {α : Type} {Q q : ℕ}

def submitReductions (a : Observation q) (hashes : HLog) : Option Batches :=
  selected reductions a.1 hashes

def recordMessages (idx : IndexData) (e : Execution) (j : Fin 2) : Option Messages := do
  let child ← extractChild idx e j
  return (infoCells leafHead (Lift.leaf child), infoCells leafHead (leaves e j))

def submitCollision (a : Observation q) (hashes : HLog) : Option Messages := do
  let e ← extractParent a.1.1 hashes
  let idx := indexEdges a.2.edges.reverse
  ((List.finRange 2).filterMap (recordMessages idx e)).find? recordCollision

/-- Both proofs have to verify in a reader failure. The first decoder's
result alone selects a failing side before the standalone verification. -/
def submitLift (a : Observation q) (hashes : HLog) : Option LiftRequest × Observed q :=
  ((selected requests a.1 hashes).map (fun r =>
    if ((r 0).decode (indexEdges a.2.edges.reverse)).isNone then r 0 else r 1), a.2)

def liftTest (v : Option LiftRequest × Observed q) : Bool :=
  v.1.any fun r => r.verify (m := Id) Poseidon.permute &&
    (r.decode (indexEdges v.2.edges.reverse)).isNone

private theorem single_of_pair (o : Observation q × HLog)
    (h : fixedReaderTest (projected requests o) = true) :
    liftTest (submitLift o.1 o.2) = true := by
  rw [fixedReaderTest, projected] at h
  unfold submitLift
  cases hit : selected requests o.1.1 o.2 with
  | none => rw [hit] at h; contradiction
  | some r =>
    rw [hit] at h
    let idx := indexEdges o.1.2.edges.reverse
    change ((r 0).verify (m := Id) Poseidon.permute &&
      (r 1).verify (m := Id) Poseidon.permute && missingChild r idx) = true at h
    obtain ⟨both, miss⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨left, right⟩ := (Bool.and_eq_true _ _).mp both
    rw [Option.map_some]
    by_cases first : ((r 0).decode idx).isNone = true
    · rw [ite_eq_left first]
      exact (Bool.and_eq_true _ _).mpr ⟨left, first⟩
    · rw [ite_eq_right first]
      exact (Bool.and_eq_true _ _).mpr ⟨right, ((Bool.or_eq_true _ _).mp miss).resolve_left first⟩

private theorem record_size {a : Record} (h : Sized a) :
    (infoCells leafHead a).length = 136 := by
  rw [infoCells, List.length_append, List.length_append, List.length_append,
    flatClaim_length h.1, h.2.1, h.2.2]
  rfl

private theorem collision_of_mismatch {a : Observation q} {hashes : HLog}
    {e child : Execution} {j : Fin 2} (hit : extractParent a.1.1 hashes = some e)
    (found : extractChild (indexEdges a.2.edges.reverse) e j = some child)
    (equal : programs.hashLeaf (Lift.leaf child) = liftInput e j)
    (diff : Lift.leaf child ≠ leaves e j) :
    (submitCollision a hashes).any recordCollision = true := by
  let idx := indexEdges a.2.edges.reverse
  let l := infoCells leafHead (Lift.leaf child)
  let r := infoCells leafHead (leaves e j)
  have left := sized_of_read (lift_calls (extractChild_valid found)).2.1.1
  have right := sized_of_read
    (node_calls (extractParent_valid hit).1 j).2.2.1.1
  have different : l ≠ r := by
    intro same
    simp only [l, r, infoCells, List.append_assoc, List.append_cancel_left_eq] at same
    exact diff (info_encoded_inj left.1 right.1 (left.2.1.trans right.2.1.symm)
      (by simpa only [List.append_assoc] using same))
  have test : recordCollision (l, r) = true :=
    decide_eq_true ⟨record_size left, record_size right, different, equal⟩
  have inside : (l, r) ∈ (List.finRange 2).filterMap (recordMessages idx e) := by
    exact List.mem_filterMap.mpr ⟨j, List.mem_finRange _, by
      unfold recordMessages idx
      rw [found]
      rfl⟩
  rw [submitCollision, hit]
  change (((List.finRange 2).filterMap (recordMessages idx e)).find? recordCollision).any
    recordCollision = true
  have someHit := List.find?_isSome.mpr ⟨(l, r), inside, test⟩
  obtain ⟨v, h⟩ := Option.isSome_iff_exists.mp someHit
  rw [h]
  change recordCollision v = true
  exact List.find?_some h

private theorem checked_of_consistent {b : TInput} {e : Execution} (cap : LiftCapacity)
    (w : ParentClaims b e) (valid : e.Valid Poseidon.permute program b.publicInput)
    (ok : inconsistentReduction (reductions e) ≠ true) : CheckedParent b e := by
  refine ⟨w, fun j => ?_⟩
  have truth := claims_of_consistent w ⟨_, valid⟩ ok j
  exact ⟨verify_lift cap valid j truth.1, truth⟩

/-- A terminal prover need not expose any local calls to recover its two
accepted standalone proofs. Only the two reductions enter this bound. -/
theorem parent_verifies_both (P : Prover vectorConfig 23 Q) (cap : LiftCapacity) :
    let p := setup vectorConfig 23 >>= fun d => P.propose (encode240 d)
    Pr (experiment vectorProfile P) (fun o => accepted 23 o ∧
      ¬ ∃ e, extractParent (input o) o.2.1 = some e ∧
        RegionRun (input o).publicInput (input o).region program e ∧ CheckedParent (input o) e) ≤
      nodeError 23 17 8 Q + Pr (hrun (withHashes p (selected reductions)))
        (fun v => v.any inconsistentReduction = true) := by
  intro p
  rw [← withHashes_marginal p (tVerify nodeTable vectorProfile 17)]
  refine (Protocol.pr_cover _ ?_).trans (add_le_add (parent_error P) le_rfl)
  rintro o ⟨accepted', miss⟩
  by_cases h : Selected o
  · obtain ⟨e, hit, w⟩ := h
    right
    rw [selected, show extractParent o.1.1 o.2.1 = some e from hit, Option.map_some]
    change inconsistentReduction (reductions e) = true
    by_contra ok
    have valid := extractParent_valid hit
    exact miss ⟨e, hit, valid, checked_of_consistent cap w valid.1 ok⟩
  exact .inl ⟨accepted', h⟩

private theorem local_cases (cap : LiftCapacity) (o : Observation q × HLog) (bad : failsLocally o) :
    (submitReductions o.1 o.2).any inconsistentReduction = true ∨
    (submitCollision o.1 o.2).any recordCollision = true ∨
    fixedReaderTest (projected requests o) = true := by
  obtain ⟨e, hit, w, failure⟩ := bad
  by_cases wrong : inconsistentReduction (reductions e) = true
  · left
    rw [submitReductions, selected, hit]
    exact wrong
  have valid := (extractParent_valid hit).1
  have truth := (checked_of_consistent cap w valid wrong).2
  right
  cases failure with
  | liftClaim j h => exact (h (truth j).2.1).elim
  | stepClaim j h => exact (h (truth j).2.2).elim
  | binding _ _ found same diff => exact .inl (collision_of_mismatch hit found same diff)
  | missing j _ miss =>
    right
    rw [fixedReaderTest, projected, selected, hit, Option.map_some]
    change ((requests e 0).verify (m := Id) Poseidon.permute &&
      (requests e 1).verify (m := Id) Poseidon.permute &&
      missingChild (requests e) (indexEdges o.1.2.edges.reverse)) = true
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(truth 0).1, (truth 1).1⟩,
      missing_iff.mpr ⟨j, ?_⟩⟩
    have samePrefix : (requests e j).prefix = liftPrefix e j := Reader.liftTranscript_prefix _ _
    rw [LiftRequest.decode, samePrefix]
    exact miss

variable (A : TracedProver Q q)

theorem reduction_cost :
    (withHashes A.submit submitReductions).QueryCostAtMost hashCost Q ∧
    (withHashes A.submit submitCollision).QueryCostAtMost hashCost Q ∧
    (withHashes A.submit submitLift).QueryCostAtMost hashCost Q :=
  ⟨withHashes_cost _ _ A.submit_cost, withHashes_cost _ _ A.submit_cost,
    withHashes_cost _ _ A.submit_cost⟩

noncomputable def reductionError : ℚ :=
  Pr (hrun (withHashes A.submit submitReductions)) (fun v => v.any inconsistentReduction = true)

noncomputable def collisionError : ℚ :=
  Pr (hrun (withHashes A.submit submitCollision)) (fun v => v.any recordCollision = true)

noncomputable def liftError : ℚ :=
  Pr (hrun (withHashes A.submit submitLift)) (fun v => liftTest v = true)

private theorem submit_probability (f : Observation q → HLog → α) (test : α → Prop) :
    Pr (hrun (withHashes A.submit f)) test =
      Pr (localTrials A) (fun o => test (f o.1 o.2)) := by
  rw [localTrials, ← withHashes_marginal A.submit (fun _ => pure true) f,
    ← withHashes_marginal A.submit (fun _ => pure true) Prod.mk]

theorem reduction_bound : reductionError A ≤ batchError q + batchGap A := by
  rw [reductionError, submit_probability]
  simpa only [fixedBatchTest, batchTest_fixed, submitReductions, projected] using fixed_batch_bound A

private theorem local_terms (cap : LiftCapacity) :
    localError A ≤ reductionError A + (collisionError A +
      Pr (localTrials A) (fun o => fixedReaderTest (projected requests o) = true)) := by
  rw [reductionError, collisionError, submit_probability, submit_probability]
  exact (Protocol.pr_cover _ (local_cases cap)).trans
    (add_le_add le_rfl (Protocol.pr_cover _ (fun _ h => h)))

/-- All three tests use fixed Poseidon. Selecting one Lift incurs no
factor of two and requires neither a terminal verdict nor new queries. -/
theorem one_level_fixed (cap : LiftCapacity) :
    oneLevelError A ≤ nodeError 23 17 8 Q + reductionError A + collisionError A + liftError A := by
  have h := local_terms A cap
  rw [oneLevelError, liftError, submit_probability, add_assoc, add_assoc]
  exact add_le_add le_rfl (h.trans (add_le_add le_rfl (add_le_add le_rfl
    (Terminal.pr_mono _ single_of_pair))))

theorem one_level_reduction (cap : LiftCapacity) :
    oneLevelError A ≤ nodeError 23 17 8 Q + fsBound Reader.error (2 * liftCalls) 2 q + batchError q +
      (batchGap A + collisionError A + readerGap A) := by
  have h := (local_terms A cap).trans
    (add_le_add (reduction_bound A) (add_le_add le_rfl (fixed_reader_bound A)))
  exact (add_le_add le_rfl h).trans_eq (by ring)

/-- The same error controls simultaneous failure and the loss for any event
on the public submission. The three fixed-permutation terms remain explicit. -/
theorem one_level_reduction_40 (B : TracedProver (2 ^ 40) (2 ^ 40)) (cap : LiftCapacity) :
    let δ := 1 / 2 ^ 59 + (batchGap B + collisionError B + readerGap B)
    (produceOneLevel B).QueryCostAtMost hashCost (2 ^ 40) ∧
    Pr (trials B) extractionFailure < δ ∧
    ∀ S : Submission → Prop,
      Pr (experiment vectorProfile B.forget) (fun o => accepted 23 o ∧ S o.1) <
        Pr (hrun (produceOneLevel B)) (returned S) + δ := by
  intro δ
  have risk : oneLevelError B < δ := by
    refine lt_of_le_of_lt (one_level_reduction B cap) ?_
    have bound := add_lt_add (add_lt_add nodeError_40.2 reader_pair_40) batch_error_40
    exact add_lt_add_left (bound.trans (by decide +kernel)) _
  exact ⟨produceOneLevel_cost B, lt_of_le_of_lt (one_level_failure B cap) risk,
    fun S => lt_of_le_of_lt (one_level_knowledge_soundness B cap S) (add_lt_add_right risk _)⟩

end ZkGuest.Node
