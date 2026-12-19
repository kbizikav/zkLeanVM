module

public import ZkGuest.Node.Knowledge
public import ZkGuest.Node.Simulation

@[expose] public section

/-!
# One Node and its two Lift executions

`one_level_fixed` separates three tests on fixed Poseidon. Each uses only
the selected data from the parent run. `one_level_reduction` instead
charges one joint ideal-permutation bound and the difference `localGap`.

`localGap_without_trace` explains why the local call budget alone cannot
make this difference small for all provers.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Terminal ZkLeanVM.Extract ZkLeanVM.Guest ZkGuest.Recursion
open ZkGuest.Fixture.Base

variable {α : Type} {Q q : ℕ}

def selected (f : Execution → α) (b : Submission) (hashes : HLog) : Option α :=
  (extractParent b.1 hashes).map f

def submitReductions (a : Observation q) (hashes : HLog) : Option Batches :=
  selected reductions a.1 hashes

def submitCollision (a : Observation q) (hashes : HLog) : Option Messages :=
  (extractParent a.1.1 hashes).bind (recordPair (indexEdges a.2.edges.reverse))

def fixedReaderTest (v : Option Execution × Edges) : Bool :=
  readerTest (m := Id) Poseidon.permute (indexEdges v.2.reverse) (v.1.map requests)

/-- Both proofs have to verify in a reader failure. The first decoder's
result alone selects a failing side before the standalone verification. -/
def submitLift (a : Observation q) (hashes : HLog) : Option LiftRequest × Observed q :=
  ((selected requests a.1 hashes).map (fun r =>
    if ((r 0).decode (indexEdges a.2.edges.reverse)).isNone then r 0 else r 1), a.2)

def liftTest (v : Option LiftRequest × Observed q) : Bool :=
  v.1.any fun r => r.verify (m := Id) Poseidon.permute &&
    (r.decode (indexEdges v.2.edges.reverse)).isNone

private theorem single_of_pair (o : Observation q × HLog)
    (h : fixedReaderTest (projected o) = true) :
    liftTest (submitLift o.1 o.2) = true := by
  rw [fixedReaderTest, projected] at h
  unfold submitLift selected
  cases hit : (extractParent o.1.1.1 o.2).map requests with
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

private theorem record_collision {b : TInput} {hashes : HLog} {e : Execution}
    {idx : IndexData} {i : Fin 2} {v : Messages} (hit : extractParent b hashes = some e)
    (get : recordMessages idx e i = some v) (ne : v.1 ≠ v.2) : recordCollision v = true := by
  unfold recordMessages at get
  obtain ⟨c, childHit, eq⟩ := Option.bind_eq_some_iff.mp get
  obtain rfl := Option.some.inj eq
  have facts := lift_calls (extractChild_valid childHit)
  have node := node_calls (extractParent_valid hit).1 i
  change recordCollision
    (infoCells leafHead (Lift.leaf c), infoCells leafHead (leaves e i)) = true
  exact decide_eq_true ⟨record_size (sized_of_read facts.2.1.1),
    record_size (sized_of_read node.2.2.1.1), ne, facts.1⟩

private theorem collision_of_mismatch {a : Observation q} {hashes : HLog}
    {e child : Execution} {j : Fin 2} (hit : extractParent a.1.1 hashes = some e)
    (found : extractChild (indexEdges a.2.edges.reverse) e j = some child)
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
  have inside : (l, r) ∈ (List.finRange 2).filterMap (recordMessages idx e) := by
    exact List.mem_filterMap.mpr ⟨j, List.mem_finRange _, by
      unfold recordMessages idx
      rw [found]
      rfl⟩
  rw [submitCollision, hit]
  let differentCells (v : Messages) := v.1 != v.2
  change (((List.finRange 2).filterMap (recordMessages idx e)).find? differentCells).any
    recordCollision = true
  have someHit := (List.find?_isSome (p := differentCells)).mpr
    ⟨(l, r), inside, bne_iff_ne.mpr different⟩
  obtain ⟨v, h⟩ := Option.isSome_iff_exists.mp someHit
  rw [h]
  have distinct := List.find?_some h
  have ne : v.1 ≠ v.2 := bne_iff_ne.mp distinct
  obtain ⟨i, _, get⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some h)
  exact record_collision hit get ne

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
    fixedReaderTest (projected o) = true := by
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
  | binding _ _ found _ diff => exact .inl (collision_of_mismatch hit found diff)
  | missing j _ miss =>
    right
    rw [fixedReaderTest, projected, hit, Option.map_some]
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

private theorem local_terms (cap : LiftCapacity) :
    localError A ≤ reductionError A + (collisionError A +
      Pr (localTrials A) (fun o => fixedReaderTest (projected o) = true)) := by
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

private theorem local_failure (cap : LiftCapacity) (o : Observation q × HLog) (h : failsLocally o) :
    fixedLocalTest (projected o) = true := by
  simpa only [fixedLocalTest, localTest_fixed, projected, localInputs, Bool.or_eq_true,
    submitReductions, selected, submitCollision, fixedReaderTest] using local_cases cap o h

theorem one_level_reduction (cap : LiftCapacity) :
    oneLevelError A ≤ nodeError 23 17 8 Q + jointError q + localGap A := by
  rw [oneLevelError, add_assoc]
  exact add_le_add le_rfl ((Terminal.pr_mono _ (local_failure cap)).trans (fixed_local_bound A))

private theorem terminal_rate (hQ : Q ≤ 2 ^ 100) :
    nodeError 23 17 8 Q ≤ ((Q + 97748862547 : ℕ) : ℚ) * ((1 + 1 / 2 ^ 32) / 2 ^ 102) := by
  let v := nodeQV 23 17 8 nodeCW
  let t := nodeT 23 17 8 nodeCW
  have cost : v = 97748862547 := by unfold v; decide +kernel
  have upper : kfsDelta (1 / 2 ^ nodeBits) (Q + v) ≤
      kfsDelta (1 / 2 ^ nodeBits) (2 ^ 100 + v) := by
    unfold kfsDelta
    gcongr
  have rate : kfsDelta (1 / 2 ^ nodeBits) (Q + v) + (t : ℚ) / 256 ^ 30 ≤
      (1 + 1 / 2 ^ 32) / 2 ^ 102 := by
    refine (add_le_add upper le_rfl).trans ?_
    unfold t v
    decide +kernel
  rw [← cost]
  exact mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg _)

/-- `Q` charges the input length plus one per terminal hash. `q` counts
explicit local permutation calls. The comparison term depends on the prover. -/
theorem one_level_budget (cap : LiftCapacity) (hQ : Q ≤ 2 ^ 100) (hq : q ≤ 2 ^ 100) :
    oneLevelError A ≤ ((1 + 1 / 2 ^ 32) *
      (((Q + 97748862547 : ℕ) : ℚ) / 2 ^ 102 + ((q + 558678 : ℕ) : ℚ) / 2 ^ 100)) +
      localGap A := by
  refine (one_level_reduction A cap).trans (add_le_add ?_ le_rfl)
  exact (add_le_add (terminal_rate hQ) (joint_rate hq)).trans_eq (by ring)

/-- Both failure and loss for any event on the submission use the same
comparison, with one shared permutation for all checks. -/
theorem one_level_reduction_40 (B : TracedProver (2 ^ 40) (2 ^ 40)) (cap : LiftCapacity) :
    let δ := 1 / 2 ^ 59 + localGap B
    (produceOneLevel B).QueryCostAtMost hashCost (2 ^ 40) ∧
    Pr (trials B) extractionFailure < δ ∧
    ∀ S : Submission → Prop,
      Pr (experiment vectorProfile B.forget) (fun o => accepted 23 o ∧ S o.1) <
        Pr (hrun (produceOneLevel B)) (returned S) + δ := by
  intro δ
  have risk : oneLevelError B < δ := by
    refine lt_of_le_of_lt (one_level_reduction B cap) ?_
    have bound := add_lt_add nodeError_40.2 joint_error_40
    exact add_lt_add_left (bound.trans (by decide +kernel)) _
  exact ⟨produceOneLevel_cost B, lt_of_le_of_lt (one_level_failure B cap) risk,
    fun S => lt_of_le_of_lt (one_level_knowledge_soundness B cap S) (add_lt_add_right risk _)⟩

-- The public-view comparison preserves setup without evaluating the compiled tree.
attribute [local irreducible] setup

/-- The budget is an upper bound. The same public proposal and query tree
can give an empty local observation on every branch at any budget. -/
theorem public_prover_without_trace (P : Prover vectorConfig 23 Q) (q : ℕ) :
    let empty (b : Submission) : Observation q := (b, ⟨[], by simp [Chain.Fixed], Nat.zero_le _⟩)
    ∃ B : TracedProver Q q, B.forget = P ∧
      (∀ r, (B.propose r).observe = (P.propose r >>= fun b => pure (empty b))) ∧
      Pr (trials B) extractionFailure = Pr (experiment vectorProfile P) (accepted 23) := by
  intro empty
  let view (p : HComp Submission) : Proposal q := Proposal.after Proposal.send p
  have keep (p : HComp Submission) :
      (view p).run = p ∧ (view p).observe = (p >>= fun b => pure (empty b)) := by
    induction p with
    | pure => exact ⟨rfl, rfl⟩
    | query x k ih =>
      exact ⟨congrArg (Free.query x) (funext fun r => (ih r).1),
        congrArg (Free.query x) (funext fun r => (ih r).2)⟩
  let B : TracedProver Q q := {
    propose := fun r => view (P.propose r)
    root := fun r e b e' h => P.root r e b e' (by rwa [(keep _).1] at h)
    budget := by simpa only [fun p => (keep p).1] using P.budget }
  have same : B.forget = P := by
    have eq : (fun r => (view (P.propose r)).run) = P.propose := funext fun _ => (keep _).1
    simp only [TracedProver.forget, B, eq]
  refine ⟨B, same, fun r => (keep (P.propose r)).2, ?_⟩
  let p := setup vectorConfig 23 >>= fun d => P.propose (encode240 d)
  have obs : B.submit = (p >>= fun b => pure (empty b)) := by
    simp only [p, TracedProver.submit, B, bind_assoc, fun a => (keep a).2]
  rw [trials, obs, ← public_experiment p empty (fun a => tVerify nodeTable vectorProfile 17 a.1)
    extractionFailure]
  simp only [extractionFailure, outcome, empty, attach, extractOneLevel, List.isEmpty_nil,
    ↓reduceIte, Option.filter_none, and_true]
  rfl

/-- A uniformly small gap for unrestricted traced provers would force even
ordinary public acceptance to be rare, for this particular log extractor. -/
theorem localGap_without_trace (P : Prover vectorConfig 23 (2 ^ 40)) (cap : LiftCapacity) :
    ∃ B : TracedProver (2 ^ 40) (2 ^ 40), B.forget = P ∧
      Pr (experiment vectorProfile P) (accepted 23) - 1 / 2 ^ 59 < localGap B := by
  obtain ⟨B, same, _, miss⟩ := public_prover_without_trace P (2 ^ 40)
  refine ⟨B, same, ?_⟩
  rw [← miss, sub_lt_iff_lt_add, add_comm]
  exact (one_level_reduction_40 B cap).2.1

end ZkGuest.Node
