module

public import LeanVMStatement.Encoding
public import LeanVMStatement.Poseidon
public import LeanVMStatement.Probability
public import LeanVMStatement.Verifier.Execution

@[expose] public section

/-!
# Knowledge soundness in the random-permutation model

The prover chooses the program, public input and proof after adaptive forward
and inverse queries. The verifier uses the same random permutation for the
sponge and Merkle trees. VM execution uses the fixed `Poseidon.permute`.

The experiment follows leanEthereum/leanVM's `formal/Statement/LeanVm.lean`.
It leaves the WHIR table, profile, extractor and error bound as parameters.
-/

namespace LeanVMStatement

open Rpm Verifier

/-- The model's permutation as the verifier calls it, on a list of 16 elements. -/
def oraclePermutation (state : List F) : Comp (List F) :=
  (·.toList) <$> queryPermutation (Vector.ofFn fun i => state.getD i.val 0)

/-- The WHIR parameters a verifier is run with, by rate and number of variables. -/
abbrev WhirConfigs : Type := (logInvRate numVariables : Nat) → Option WhirConfig

/-- The application selects the profile and WHIR table. The verifier reads
the encoded bytecode, while the execution relation uses the program itself. -/
def verifier {m : Type → Type} [Monad m] (π : List F → m (List F)) (whirConfigs : WhirConfigs)
    (profile : Option Profile) (program : Program) (publicInput : List F) (proof : Proof) : m Bool :=
  verifyExecution π whirConfigs profile program.bytecode publicInput proof

/-- The prover may use coins and both directions of the permutation before submitting. -/
abbrev RandomPermutationAdversary : Type := Comp ((Program × List F) × Proof)

structure ExperimentOutcome where
  program : Program
  publicInput : List F
  proof : Proof
  /-- The verifier accepted the proof. -/
  accepted : Bool
  /-- The adversary's queries and their answers, in order. -/
  transcript : Log

/-- Freeze the prover's log at submission so verifier calls cannot aid extraction. -/
def knowledgeSoundnessExperiment (whirConfigs : WhirConfigs) (profile : Option Profile)
    (adversary : RandomPermutationAdversary) : Comp ExperimentOutcome := do
  let (((program, publicInput), proof), transcript) ← (adversary.interp recordQuery).run []
  let accepted ← verifier oraclePermutation whirConfigs profile program publicInput proof
  return ⟨program, publicInput, proof, accepted, transcript⟩

/-- The extractor has the submission and the prover's query log. Its type
gives it no oracle access and no way to restart the prover. -/
abbrev StraightLineExtractor : Type := Program → List F → Log → Proof → Option Execution

/-- Count acceptance of a well-formed program together with either a missing
witness or an invalid execution on the submitted input. -/
def BreaksKnowledgeSoundness (extractor : StraightLineExtractor) (outcome : ExperimentOutcome) :
    Prop :=
  outcome.program.WellFormed ∧ outcome.accepted ∧ ¬ ∃ execution : Execution,
    extractor outcome.program outcome.publicInput outcome.transcript outcome.proof = some execution ∧
      execution.Valid Poseidon.permute outcome.program outcome.publicInput

/-- The bound applies to the joint failure event. Each path pays for all
forward and inverse queries, including repeats. Coin draws are free. -/
def KnowledgeSoundness (whirConfigs : WhirConfigs) (profile : Option Profile) (bound : Nat → Rat)
    (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : RandomPermutationAdversary) (Q : Nat),
    adversary.QueryCostAtMost permutationCallCost Q →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment whirConfigs profile adversary))
        (BreaksKnowledgeSoundness extractor) ≤ bound Q

end LeanVMStatement
