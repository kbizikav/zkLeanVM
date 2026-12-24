module

public import LeanVM.Chain.FixedLog

@[expose] public section

/-!
# What an application needs from the recursion

An application that hashes what the executions read assumes
one ideal family (`Programs.Ideal`) that holds a Node execution with both
table claims true for each statement the verifier took. `CoversAll` says
exactly that. `Ideal` is not closed under unions, so a family for each
statement would not do.

`pr_not_coversAll` bounds the probability that no such family exists, for
any programs read with the bytecode truth predicate. The roots and the log
can be any functions of the outcome: in use, the Node executions that the
terminal extractor returns and the prover's record of its calls to fixed
Poseidon, newest first. The bound has five terms.

* The terminal error: an accepted statement has no root.
* `ReaderFault`, `ReductionFault` and `CollisionFault`: the named assumptions
  on fixed Poseidon. Each is a test of the log alone.
* `CallsLogged` fails: the log misses calls of an execution it reaches. This
  is an assumption about the prover, which can compute outside its log.

The family is `Protocol.seenFrom`: the roots and the executions decoded from
committed words of the log. With extracted roots (`Results.Extracted`), collisions
among what the family reads are found from the prover's output. With every Node
execution that matches a statement as a root, such collisions always exist, as cells
that an execution never reads can hold any values. An application that assumes there
are none then says nothing.
-/

namespace Results

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs LeanVM.Chain

/-- The terminal facts about a Node execution for a statement. -/
def NodeFacts {Claim : Type} (C : Programs Claim) (e : Execution) (s : List F) : Prop :=
  Execution.Valid Poseidon.permute C.node s e ∧ C.TrueOf C.lift (C.nodeLift e) ∧
    C.TrueOf C.pair (C.nodePair e)

/-- One ideal family containing a Node execution for every accepted
statement. An application that hashes what the executions read needs a
single family for all of them, since `Ideal` is not closed under unions. -/
def CoversAll {Claim : Type} (C : Programs Claim) (acc : List F → Prop) : Prop :=
  ∃ (E : Execution → Prop) (rank : Execution → ℕ), C.Ideal E rank ∧
    ∀ s, acc s → ∃ e, E e ∧ NodeFacts C e s

theorem coversAll_of_safe {D : Protocol} {C : Programs BClaim} {E : Edges}
    {roots : Execution → Prop} (hT : C.TrueOf = trueOf) (safe : ¬ D.LocalFault C E)
    (log : D.CallsLogged C E roots) {acc : List F → Prop}
    (hroots : ∀ s, acc s → ∃ e, roots e ∧ NodeFacts C e s) : CoversAll C acc :=
  ⟨_, _, Protocol.ideal_of_safe hT safe log, fun s hs =>
    let ⟨e, hr, h⟩ := hroots s hs
    ⟨e, Protocol.seenFrom_root hr, h⟩⟩

/-- **Recursion with named assumptions on fixed Poseidon.** The roots and
the log can be any functions of the outcome. The first term is the
terminal error. The next three are the local faults of the log, and the
last asks that the log hold the calls of the executions it reaches. -/
theorem pr_not_coversAll (D : Protocol) (C : Programs BClaim) {α : Type}
    (hT : C.TrueOf = trueOf) (coins : Coins α)
    (log : α → Edges) (roots : α → Execution → Prop) (acc : α → List F → Prop) :
    Pr coins (fun o => ¬ CoversAll C (acc o)) ≤
      Pr coins (fun o => ¬ ∀ s, acc o s → ∃ e, roots o e ∧ NodeFacts C e s) +
        Pr coins (fun o => D.ReaderFault C (log o)) + Pr coins (fun o => D.ReductionFault (log o)) +
        Pr coins (fun o => Protocol.CollisionFault (log o)) +
        Pr coins (fun o => ¬ D.CallsLogged C (log o) (roots o)) := by
  refine le_trans (Protocol.pr_cover _ (q := fun o =>
      (((¬ ∀ s, acc o s → ∃ e, roots o e ∧ NodeFacts C e s) ∨ D.ReaderFault C (log o)) ∨
        D.ReductionFault (log o)) ∨ Protocol.CollisionFault (log o)) ?_)
    (add_le_add (le_trans (Protocol.pr_cover _ fun _ h => h) (add_le_add
      (le_trans (Protocol.pr_cover _ fun _ h => h) (add_le_add
        (Protocol.pr_cover _ fun _ h => h) le_rfl)) le_rfl)) le_rfl)
  intro o bad
  by_cases hr : ∀ s, acc o s → ∃ e, roots o e ∧ NodeFacts C e s
  · by_cases hl : D.CallsLogged C (log o) (roots o)
    · by_cases hf : D.LocalFault C (log o)
      · rcases hf with h | h | h
        · exact .inl (.inl (.inl (.inr h)))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
      · exact absurd (coversAll_of_safe hT hf hl hr) bad
    · exact .inr hl
  · exact .inl (.inl (.inl (.inl hr)))

end Results
