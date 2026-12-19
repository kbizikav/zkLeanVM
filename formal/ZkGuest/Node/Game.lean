module

public import ZkGuest.Node.Main
public import ZkGuest.Node.Inputs
public import ZkGuest.Lift.Code
public import ZkGuest.Step0.Code
public import ZkGuest.Step1.Code
public import ZkLeanVM.Chain.Bounds

@[expose] public section

/-!
# Terminal experiment for the compiled node
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal
open ZkLeanVM.Whir ZkLeanVM.Chain

def setup (cfg : WhirConfig) (n : ℕ) : HComp (List UInt8) :=
  let table := fixedTable (pairProgram Step0.program Step1.program) Lift.program program n
  treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0) table (lh cfg 0)) (lh cfg 0) 0

abbrev Submission := {b : TInput // b.Small}
abbrev Outcome := Submission × HLog × Bool

def accepted (N : ℕ) (o : Outcome) : Prop :=
  o.2.2 = true ∧ ∃ spark lift, NodeInput N 17 liftCap o.1.1 spark lift

deriving instance DecidableEq for Statement, Region

/-- At n = 23 the two selector prefixes have lengths 1 and 2.
Recheck the full node layout, including both values and the public region. -/
def readClaims (b : TInput) : Option (BClaim × BClaim) :=
  let points := match b.fixed.statements with
    | [a, c] => some ((a.point.drop 1, (a.values.headD (0, 0)).2),
        (c.point.drop 2, (c.values.headD (0, 0)).2))
    | _ => none
  points.filter fun p =>
    @decide (NodeInput 23 17 liftCap b p.1 p.2) (by unfold NodeInput; infer_instance)

theorem readClaims_iff (b : TInput) (spark lift : BClaim) :
    readClaims b = some (spark, lift) ↔ NodeInput 23 17 liftCap b spark lift := by
  simp only [readClaims, Option.filter_eq_some_iff, decide_eq_true_iff]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨_, a, c, stm, _⟩ := h
  rw [stm]
  simp only [nodeStatements, denseStatement, a, c]
  rfl

theorem accepted_iff (o : Outcome) :
    accepted 23 o ↔ (o.2.2 && (readClaims o.1.1).isSome) = true := by
  simp only [accepted, Bool.and_eq_true, Option.isSome_iff_exists, Prod.exists, readClaims_iff]

theorem public_region {b : TInput} (len : b.publicInput.length = publicInputLen)
    (ok : (readClaims b).isSome = true) :
    b.region.start = 4096 ∧ b.region.values.length = 256 := by
  obtain ⟨⟨a, c⟩, hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_, la, lc, _, _, r⟩ := (readClaims_iff _ _ _).mp hit
  rw [r]
  refine ⟨rfl, ?_⟩
  simp only [nodeRegion, List.length_append, flatClaim_length lc, flatClaim_length la, len]
  rfl

def input (o : Outcome) : TInput := o.1.1

/-- The two conditions on the terminal adversary in `terminal_chain_programs`. -/
structure Prover (cfg : WhirConfig) (N Q : ℕ) where
  propose : List F → HComp Submission
  root : ∀ r E₀ b E₁, HRuns (propose r) E₀ b E₁ → b.1.fixed.root = r
  budget : (setup cfg N
    >>= fun d => propose (encode240 d)).QueryCostAtMost hashCost Q

variable {cfg : WhirConfig} {N Q : ℕ} (profile : Profile)

def experiment (A : Prover cfg N Q) : Coins Outcome :=
  hrun (kexperiment (setup cfg N
    >>= fun d => A.propose (encode240 d)) (tVerify nodeTable profile 17))

end ZkGuest.Node
