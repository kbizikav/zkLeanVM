module

public import Guest.Node.Main
public import Guest.Node.Inputs
public import LeanVM.Chain.Bounds

@[expose] public section

/-!
# Terminal experiment for the compiled node
-/

namespace Guest.Node

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM LeanVM.Terminal
open LeanVM.Whir LeanVM.Chain

/-- The commitment to the fixed programs of the chain `C`: the pair, the lift and the node. -/
def setup (C : Programs BClaim) (cfg : WhirConfig) (n : ℕ) : HComp (List UInt8) :=
  let table := fixedTable C.pair C.lift C.node n
  treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0) table (lh cfg 0)) (lh cfg 0) 0

abbrev Submission := {b : TInput // b.Small}
abbrev Outcome := Submission × HLog × Bool

def accepted (N : ℕ) (o : Outcome) : Prop :=
  o.2.2 = true ∧ ∃ spark lift, NodeInput N 17 liftCap o.1.1 spark lift

def input (o : Outcome) : TInput := o.1.1

/-- The two conditions on the terminal adversary in `terminal_chain_programs`. -/
structure Prover (C : Programs BClaim) (cfg : WhirConfig) (N Q : ℕ) where
  propose : List F → HComp Submission
  root : ∀ r E₀ b E₁, HRuns (propose r) E₀ b E₁ → b.1.fixed.root = r
  budget : (setup C cfg N
    >>= fun d => propose (encode240 d)).QueryCostAtMost hashCost Q

variable {C : Programs BClaim} {cfg : WhirConfig} {N Q : ℕ} (profile : Profile)

def experiment (A : Prover C cfg N Q) : Coins Outcome :=
  hrun (kexperiment (setup C cfg N
    >>= fun d => A.propose (encode240 d)) (tVerify nodeTable profile 17))

end Guest.Node
