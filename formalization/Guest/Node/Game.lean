module

public import Guest.Node.Main
public import Guest.Node.Inputs
public import Guest.Lift.Code
public import Guest.Step0.Code
public import Guest.Step1.Code
public import LeanVM.Chain.Bounds

@[expose] public section

/-!
# Terminal experiment for the compiled node
-/

namespace Guest.Node

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM LeanVM.Terminal
open LeanVM.Whir LeanVM.Chain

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

end Guest.Node
