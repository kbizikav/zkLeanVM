module

public import Results.Terminal
public import Guest.ExecutionTree
public import Guest.Node.Traced
public import Guest.Programs

@[expose] public section

/-!
# Execution trees of any depth, with named assumptions on fixed Poseidon

A `TracedProver` records each call it makes to fixed Poseidon. On the
original terminal experiment, acceptance without an `ExecutionTree` (a
valid Node execution, both Lift executions and two finite trees of Step
executions, with every intermediate claim true) costs the terminal error
plus four terms about that record.

* `ReaderFault`, `ReductionFault`, `CollisionFault`: the local faults of the
  record. Each is a test of the record alone, a concrete game on fixed
  Poseidon. These are the named assumptions. Under a random permutation the
  three cost at most `logError` together (`Protocol.pr_local_fault`).
* `Unlogged`: a Node witness exists but none has its calls in the record.
  A prover can compute outside the recorded interface, so this term is an
  assumption about the prover. If a capacity compiled into a program
  differed from the standalone verifier's, the reader's calls would not be
  the verifier's and this term would absorb the difference.

Neither depth nor acyclicity is assumed.
-/

namespace Results

open LeanVMStatement LeanVMStatement.Rpm LeanVM LeanVM.Chain LeanVM.Terminal Guest Guest.Node

/-- The checked Lift and masked Step rows and the six reduction keys. -/
noncomputable abbrev protocol : Protocol :=
  ⟨Reader.liftLayer, Reader.stepLayer, Recursion.keys⟩

/-- A Node witness exists, but the record misses calls of every one. -/
def Unlogged {q : ℕ} (o : Trial q) : Prop :=
  (∃ e, Witness 23 (input (outcome o)) e) ∧
    ¬ ∃ e, Witness 23 (input (outcome o)) e ∧ Recursion.LoggedCalls protocol (recorded o) e

variable {Q q : ℕ}

theorem execution_trees (A : TracedProver programs Q q) :
    let coins := trials A
    Pr coins (fun o => accepted 23 (outcome o) ∧ ¬ ExecutionTree 23 (input (outcome o))) ≤
      nodeError 23 17 8 Q +
        Pr coins (fun o => protocol.ReaderFault programs (recorded o)) +
        Pr coins (fun o => protocol.ReductionFault (recorded o)) +
        Pr coins (fun o => Protocol.CollisionFault (recorded o)) +
        Pr coins (fun o => accepted 23 (outcome o) ∧ Unlogged o) := by
  intro coins
  have ht : Pr coins (fun o => accepted 23 (outcome o) ∧
      ¬ ∃ e, Witness 23 (input (outcome o)) e) ≤ nodeError 23 17 8 Q :=
    (public_marginal A (fun o => accepted 23 o ∧ ¬ ∃ e, Witness 23 (input o) e)).trans_le
      (le_trans (Terminal.pr_mono _ fun _ ⟨ha, hn⟩ => ⟨ha, fun ⟨e, w, _⟩ => hn ⟨e, w⟩⟩)
        (terminal_knowledge_soundness Node.compiled samples A.forget))
  refine le_trans (Protocol.pr_cover _ (q := fun o =>
      (((accepted 23 (outcome o) ∧ ¬ ∃ e, Witness 23 (input (outcome o)) e) ∨
        protocol.ReaderFault programs (recorded o)) ∨
        protocol.ReductionFault (recorded o)) ∨ Protocol.CollisionFault (recorded o)) ?_)
    (add_le_add (le_trans (Protocol.pr_cover _ fun _ h => h) (add_le_add
      (le_trans (Protocol.pr_cover _ fun _ h => h) (add_le_add
        (le_trans (Protocol.pr_cover _ fun _ h => h) (add_le_add ht le_rfl)) le_rfl)) le_rfl))
      le_rfl)
  rintro o ⟨ha, hn⟩
  by_cases hw : ∃ e, Witness 23 (input (outcome o)) e
  · by_cases hl : ∃ e, Witness 23 (input (outcome o)) e ∧
        Recursion.LoggedCalls protocol (recorded o) e
    · obtain ⟨e, he, log⟩ := hl
      by_cases hf : protocol.LocalFault programs (recorded o)
      · rcases hf with h | h | h
        · exact .inl (.inl (.inl (.inr h)))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
      · exact absurd (log.tree_of_safe hf rfl he) hn
    · exact .inr ⟨ha, hw, hl⟩
  · exact .inl (.inl (.inl (.inl ⟨ha, hw⟩)))

theorem execution_trees_40 (A : TracedProver programs (2 ^ 40) q) :
    let coins := trials A
    Pr coins (fun o => accepted 23 (outcome o) ∧ ¬ ExecutionTree 23 (input (outcome o))) <
      1 / 2 ^ 61 +
        Pr coins (fun o => protocol.ReaderFault programs (recorded o)) +
        Pr coins (fun o => protocol.ReductionFault (recorded o)) +
        Pr coins (fun o => Protocol.CollisionFault (recorded o)) +
        Pr coins (fun o => accepted 23 (outcome o) ∧ Unlogged o) := by
  refine lt_of_le_of_lt (execution_trees A) ?_
  have := nodeError_40.2
  linarith

end Results
