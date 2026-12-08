module

public import ZkStatement.Encoding
public import ZkStatement.Poseidon
public import ZkStatement.Probability
public import ZkStatement.Verifier.Execution

@[expose] public section

/-!
# Knowledge soundness, as a statement

The experiment and the property, in the random-permutation model (`Probability.lean`): an
adversary querying `π` and `π⁻¹` outputs a program, a public input and a proof; the verifier runs
on them over `π`; the adversary wins if the verifier accepts and yet the extractor, from the
adversary's queries and the proof alone, does not output a valid execution.

The verifier's sponge and Merkle trees are over the model's `π`. The VM's own Poseidon precompile
is the real permutation (`Poseidon.permute`): a valid execution is about the real one.

Nothing here is proved. The shape is leanEthereum/leanVM's (`formal/Statement/LeanVm.lean`). The
bound is a parameter: it depends on the WHIR parameter table and the mode the verifier is run
with.
-/

namespace ZkStatement

open Rpm Verifier

/-- The model's permutation as the verifier calls it, on a list of 16 elements. -/
def oraclePermutation (state : List F) : Comp (List F) :=
  (·.toList) <$> queryPermutation (Vector.ofFn fun i => state.getD i.val 0)

/-- The WHIR parameters a verifier is run with, by rate and number of variables. -/
abbrev WhirConfigs : Type := (logInvRate numVariables : Nat) → Option WhirConfig

/-- **The verifier** over a permutation `π` in any monad: does `proof` show that `program` has a
valid execution on `publicInput`? `profile` is the mode the application selects, if any: its WHIR
parameters, a hiding opening, a masked proof. -/
def verifier {m : Type → Type} [Monad m] (π : List F → m (List F)) (whirConfigs : WhirConfigs)
    (profile : Option Profile) (program : Program) (publicInput : List F) (proof : Proof) : m Bool :=
  verifyExecution π whirConfigs profile program.bytecode publicInput proof

/-- An adversary in the random-permutation model: a computation of the model (coins, `π` and
`π⁻¹`) that outputs a statement and a proof. -/
abbrev RandomPermutationAdversary : Type := Comp ((Program × List F) × Proof)

structure ExperimentOutcome where
  program : Program
  publicInput : List F
  proof : Proof
  /-- The verifier accepted the proof. -/
  accepted : Bool
  /-- The adversary's queries and their answers, in order. -/
  transcript : Log

/-- **The experiment**: the adversary, each of its queries recorded from an empty transcript, then
the verifier over `π` on its statement and proof. -/
def knowledgeSoundnessExperiment (whirConfigs : WhirConfigs) (profile : Option Profile)
    (adversary : RandomPermutationAdversary) : Comp ExperimentOutcome := do
  let (((program, publicInput), proof), transcript) ← (adversary.interp recordQuery).run []
  let accepted ← verifier oraclePermutation whirConfigs profile program publicInput proof
  return ⟨program, publicInput, proof, accepted, transcript⟩

/-- **A straight-line extractor**: from the statement, the adversary's transcript and the proof,
an execution, or none. It reads nothing else: it neither queries `π` nor runs the adversary
again. -/
abbrev StraightLineExtractor : Type := Program → List F → Log → Proof → Option Execution

/-- **The adversary breaks soundness** for `extractor`: its program is well formed
(`Program.WellFormed`: one the encoder accepts), the verifier accepts, and what `extractor`
extracts is not a valid execution of the program on the public input (nothing extracted is a
break). -/
def BreaksKnowledgeSoundness (extractor : StraightLineExtractor) (outcome : ExperimentOutcome) :
    Prop :=
  outcome.program.WellFormed ∧ outcome.accepted ∧ ¬ ∃ execution : Execution,
    extractor outcome.program outcome.publicInput outcome.transcript outcome.proof = some execution ∧
      execution.Valid Poseidon.permute outcome.program outcome.publicInput

/-- **Knowledge soundness in the random-permutation model**, for the parameters `whirConfigs`, the
mode `profile`, the bound `bound` and the extractor `extractor`: an adversary of at most `Q` queries to `π` and `π⁻¹`
on every path (its coins free) breaks soundness, against the lazily sampled permutation, with
probability at most `bound Q`. -/
def KnowledgeSoundness (whirConfigs : WhirConfigs) (profile : Option Profile) (bound : Nat → Rat)
    (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : RandomPermutationAdversary) (Q : Nat),
    adversary.QueryCostAtMost permutationCallCost Q →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment whirConfigs profile adversary))
        (BreaksKnowledgeSoundness extractor) ≤ bound Q

end ZkStatement
