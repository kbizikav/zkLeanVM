module

public import ZkGuest.Composition
public import ZkGuest.Node.Prover

@[expose] public section

/-!
# Execution trees from the prover's own log

A `TracedProver` records each call it makes to fixed Poseidon. On the
original terminal experiment, acceptance without an execution tree costs
the terminal error plus four terms about that record (`tree_of_log`).

* Three local faults of the record (`Protocol.LocalFault`). Each is a test
  of the record alone, so its probability is a concrete game on fixed
  Poseidon. Under a random permutation they cost `logError` together
  (`Protocol.pr_local_fault`).
* `Unlogged`: a Node witness exists but none has its calls in the record.
  A prover can compute outside the recorded interface, so this term is an
  assumption about the prover.

The bound holds at every depth. No term compares the record with a random
permutation, unlike `Node.recursion_bounds`, whose missing-replay term is
close to the acceptance probability.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain ZkLeanVM.Terminal

variable {Q q : ℕ}

/-- The calls the prover made to fixed Poseidon, newest first. -/
def recorded (o : Trial q) : Edges := o.1.2.edges

/-- The checked Lift and masked Step rows and the six reduction keys. -/
noncomputable abbrev fixedProtocol : Protocol :=
  Recursion.protocol Reader.liftLayer Reader.stepLayer

/-- A Node witness exists, but the record misses calls of every one. -/
def Unlogged (o : Trial q) : Prop :=
  (∃ e, Witness 23 (input (outcome o)) e) ∧
    ¬ ∃ e, Witness 23 (input (outcome o)) e ∧ Recursion.LoggedCalls fixedProtocol (recorded o) e

variable (A : TracedProver Q q)

/-- **Execution trees with named assumptions on fixed Poseidon.** -/
theorem tree_of_log :
    let coins := trials A
    Pr coins (fun o => accepted 23 (outcome o) ∧ ¬ ExecutionTree 23 (input (outcome o))) ≤
      nodeError 23 17 8 Q +
        Pr coins (fun o => fixedProtocol.ReaderFault programs (recorded o)) +
        Pr coins (fun o => fixedProtocol.ReductionFault (recorded o)) +
        Pr coins (fun o => Protocol.CollisionFault (recorded o)) +
        Pr coins (fun o => accepted 23 (outcome o) ∧ Unlogged o) := by
  intro coins
  have hs := vectorConfig_spec
  have ht : Pr coins (fun o => accepted 23 (outcome o) ∧
      ¬ ∃ e, Witness 23 (input (outcome o)) e) ≤ nodeError 23 17 8 Q :=
    (public_marginal A (fun o => accepted 23 o ∧ ¬ ∃ e, Witness 23 (input o) e)).trans_le
      (terminal_error vectorProfile le_rfl hs.1 hs.2 A.forget)
  refine le_trans (Protocol.pr_cover _ (q := fun o =>
      (((accepted 23 (outcome o) ∧ ¬ ∃ e, Witness 23 (input (outcome o)) e) ∨
        fixedProtocol.ReaderFault programs (recorded o)) ∨
        fixedProtocol.ReductionFault (recorded o)) ∨ Protocol.CollisionFault (recorded o)) ?_)
    (add_le_add (le_trans (Protocol.pr_cover _ fun _ h => h) (add_le_add
      (le_trans (Protocol.pr_cover _ fun _ h => h) (add_le_add
        (le_trans (Protocol.pr_cover _ fun _ h => h) (add_le_add ht le_rfl)) le_rfl)) le_rfl))
      le_rfl)
  rintro o ⟨ha, hn⟩
  by_cases hw : ∃ e, Witness 23 (input (outcome o)) e
  · by_cases hl : ∃ e, Witness 23 (input (outcome o)) e ∧
        Recursion.LoggedCalls fixedProtocol (recorded o) e
    · obtain ⟨e, he, log⟩ := hl
      by_cases hf : fixedProtocol.LocalFault programs (recorded o)
      · rcases hf with h | h | h
        · exact .inl (.inl (.inl (.inr h)))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
      · exact absurd (log.tree_of_safe hf rfl he) hn
    · exact .inr ⟨ha, hw, hl⟩
  · exact .inl (.inl (.inl (.inl ⟨ha, hw⟩)))

theorem tree_of_log_40 (A : TracedProver (2 ^ 40) q) :
    let coins := trials A
    Pr coins (fun o => accepted 23 (outcome o) ∧ ¬ ExecutionTree 23 (input (outcome o))) <
      1 / 2 ^ 61 +
        Pr coins (fun o => fixedProtocol.ReaderFault programs (recorded o)) +
        Pr coins (fun o => fixedProtocol.ReductionFault (recorded o)) +
        Pr coins (fun o => Protocol.CollisionFault (recorded o)) +
        Pr coins (fun o => accepted 23 (outcome o) ∧ Unlogged o) := by
  refine lt_of_le_of_lt (tree_of_log A) ?_
  have := nodeError_40.2
  linarith

end ZkGuest.Node
