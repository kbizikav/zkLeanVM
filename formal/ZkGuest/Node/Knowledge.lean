module

public import ZkGuest.Node.Sound
public import ZkLeanVM.Chain.Drift

@[expose] public section

/-!
# Knowledge error for one compiled Node

An accepted submission can fail extraction at the terminal verifier
or during recovery of the two Lift executions. `one_level_failure`
charges the second event on the actual fixed-Poseidon log. The ideal
permutation estimates below use a separate experiment.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Terminal ZkLeanVM.Extract

variable {α : Type} {Q q n : ℕ}

noncomputable def readerError (n : ℕ) : ℚ :=
  n * fsDelta Reader.error n + nodeKeys.length * (n * fsDelta Reduction.error n)

/-- Both reader sessions and both reduction keys use the same answers. -/
theorem ideal_checks (game : Comp α) (small : n < stateCount)
    (cost : game.QueryCostAtMost permutationCallCost n) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ Checks a.2) ≤ readerError n := by
  have h := pr_not_reliable Reader.liftFamily (Equiv.refl _) game small cost
  simp only [relabel_refl] at h
  exact (Protocol.pr_not_and _ (fun a : α × Edges => Reliable Reader.liftFamily a.2)
    (fun a => ∀ k ∈ nodeKeys, k.Good a.2)).trans
      (add_le_add h (Protocol.pr_bad_keys game small cost nodeKeys))

/-- A supported failure in any session of a single adaptive permutation game.
This estimate alone does not transfer to a VM with a fixed permutation. -/
theorem ideal_reader_extraction (cap : LiftCapacity) (game : Comp α) (small : n < stateCount)
    (cost : game.QueryCostAtMost permutationCallCost n) :
    Pr ((game.interp lazyPermutation).run []) (fun o =>
      ∃ b hashes prior e, ParentClaims b e ∧ extractParent b hashes = some e ∧
        Supported prior e o.2 ∧ ¬ ∃ w, extractOneLevel b hashes prior = some w ∧ w.Sound b)
      ≤ readerError n := by
  refine (Terminal.pr_mono _ ?_).trans (ideal_checks game small cost)
  rintro o ⟨_, _, _, _, w, hit, covered, miss⟩ ok
  exact miss (recover_both cap w hit (no_local_failure w covered ok))

def auditTrace (o : Observation q × HLog) : Edges :=
  match extractParent o.1.1.1 o.2 with
  | some e => supportingLog o.1.2.edges e
  | none => []

theorem audit_size (cap : LiftCapacity) (o : Observation q × HLog) :
    (auditTrace o).length ≤ q + extraCalls := by
  unfold auditTrace
  cases hit : extractParent o.1.1.1 o.2 with
  | none => exact Nat.zero_le _
  | some e =>
    have valid := (extractParent_valid hit).1
    exact (supporting_log cap valid o.1.2.fixed).2.2.1.trans
      (Nat.add_le_add_right o.1.2.bound _)

variable (A : TracedProver Q q)

noncomputable def fixedExcess : ℚ :=
  Trace.excess (localTrials A) auditTrace (Ψ Reader.liftFamily) (q + extraCalls) +
    (nodeKeys.map (Protocol.keyExcess (localTrials A) auditTrace (q + extraCalls))).sum

theorem fixed_checks (cap : LiftCapacity) (small : q + extraCalls < stateCount) :
    Pr (localTrials A) (fun o => ¬ Checks (auditTrace o)) ≤
      readerError (q + extraCalls) + fixedExcess A := by
  have r := Trace.pr_unreliable (localTrials A) auditTrace Reader.liftFamily small (audit_size cap)
  have k := Protocol.concrete_keys (localTrials A) auditTrace small (audit_size cap) nodeKeys
  refine (Protocol.pr_not_and (localTrials A) (fun o => Reliable Reader.liftFamily (auditTrace o))
    (fun o => ∀ key ∈ nodeKeys, key.Good (auditTrace o))).trans ?_
  rw [readerError, fixedExcess, add_add_add_comm]
  exact add_le_add r k

def extractionFailure (o : Trial q) : Prop :=
  accepted 23 (outcome o) ∧ (attach o.1 o.2.1).2 = none

/-- With no recorded local calls the first Lift root is always absent.
The equality concerns this extractor, even when a parent can be recovered. -/
theorem failure_without_local_calls (B : TracedProver Q 0) :
    Pr (trials B) extractionFailure = Pr (experiment vectorProfile B.forget) (accepted 23) := by
  rw [← public_marginal B]
  apply congrArg (Pr (trials B))
  funext o
  have empty : o.1.2.edges = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp o.1.2.bound)
  simp [extractionFailure, attach, empty, extractOneLevel]

def failsLocally (o : Observation q × HLog) : Prop :=
  ∃ e, extractParent o.1.1.1 o.2 = some e ∧ ParentClaims o.1.1.1 e ∧ LocalFailure o.1.2.edges e

noncomputable def localError : ℚ :=
  Pr (localTrials A) failsLocally

noncomputable def oneLevelError : ℚ := nodeError 23 17 8 Q + localError A

theorem failure_cases (cap : LiftCapacity) (o : Trial q)
    (bad : extractionFailure o) :
    (accepted 23 (outcome o) ∧ ¬ Selected (outcome o)) ∨
      failsLocally (o.1, o.2.1) := by
  by_cases h : Selected (outcome o)
  · obtain ⟨e, hr, w⟩ := h
    refine .inr ⟨e, hr, w, ?_⟩
    by_contra good
    obtain ⟨_, found, sound⟩ := recover_both cap w hr good
    have returned := (attach_iff (a := o.1) (log := o.2.1)).mpr ⟨found, sound⟩
    exact Option.some_ne_none _ (returned.symm.trans bad.2)
  exact .inl ⟨bad.1, h⟩

/-- Only the terminal term is an ideal-hash estimate. The other term is a
separate game on the actual fixed Poseidon, without a recursive witness premise. -/
theorem one_level_failure (cap : LiftCapacity) :
    Pr (trials A) extractionFailure ≤ oneLevelError A := by
  rw [oneLevelError, localError, localTrials,
    ← withHashes_marginal A.submit (fun a => tVerify nodeTable vectorProfile 17 a.1)]
  refine (Protocol.pr_cover _ (failure_cases cap)).trans (add_le_add ?_ le_rfl)
  rw [public_marginal A (fun o => accepted 23 o ∧ ¬ Selected o)]
  exact parent_error A.forget

def returned (S : Submission → Prop) (a : Submission × Option OneLevel) : Prop :=
  S a.1 ∧ ∃ w, a.2 = some w ∧ w.Sound a.1.1

theorem one_level_knowledge_soundness (cap : LiftCapacity) (S : Submission → Prop) :
    Pr (experiment vectorProfile A.forget) (fun o => accepted 23 o ∧ S o.1) ≤
      Pr (hrun (produceOneLevel A)) (returned S) + oneLevelError A := by
  rw [← public_marginal A, ← produceOneLevel_marginal A]
  refine (Protocol.pr_cover _ ?_).trans (add_le_add le_rfl (one_level_failure A cap))
  rintro o ⟨ha, hs⟩
  cases hit : (attach o.1 o.2.1).2 with
  | none => exact .inr ⟨ha, hit⟩
  | some w => exact .inl ⟨hs, w, hit, (attach_iff.mp hit).2⟩

theorem local_bound (cap : LiftCapacity) (small : q + extraCalls < stateCount) :
    localError A ≤ readerError (q + extraCalls) + fixedExcess A := by
  refine (Terminal.pr_mono _ ?_).trans (fixed_checks A cap small)
  rintro o ⟨e, hit, w, failure⟩ good
  rw [auditTrace, hit] at good
  have valid := (extractParent_valid hit).1
  exact no_local_failure w (supporting_log cap valid o.1.2.fixed).2.2.2 good failure

theorem ideal_terms_40 :
    nodeError 23 17 8 (2 ^ 40) + readerError (2 ^ 40 + extraCalls) < 1 / 2 ^ 59 := by
  rw [readerError, extra_size, show nodeKeys.length = 2 from rfl, Reduction.error, card_EF]
  decide +kernel

theorem one_level_40 (B : TracedProver (2 ^ 40) (2 ^ 40))
    (cap : LiftCapacity) :
    Pr (trials B) extractionFailure <
      1 / 2 ^ 59 + fixedExcess B := by
  refine lt_of_le_of_lt (one_level_failure B cap) ?_
  have localRisk := local_bound B cap (by rw [extra_size]; decide +kernel)
  rw [oneLevelError]
  refine lt_of_le_of_lt (add_le_add le_rfl localRisk) ?_
  rw [← add_assoc]
  exact add_lt_add_left ideal_terms_40 _

end ZkGuest.Node
