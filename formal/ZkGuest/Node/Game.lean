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
