module

public import Guest.NodeChain
public import Guest.Node.Game

@[expose] public section

/-!
# Terminal knowledge soundness of the compiled Node

The terminal verifier `tVerify` hashes with a random oracle, which the
deployment instantiates with Keccak-256. A terminal prover submits one Node
input. Its hash queries cost at most `Q` units, including the setup that
commits to the fixed programs. Acceptance without an extracted Node execution
costs at most `nodeError 23 17 8 Q`. At `Q = 2^40` that is below `2^-61`.

An extracted execution (`Extracted`) is valid, matches the submitted public
region, has both table claims true, and decodes from the commitment in the
submitted proof as the prover's hash queries open it. The last part is what
makes this knowledge soundness. Executions that match the public region but come
from no proof also exist, with any values in the cells that they never read, so
an assumption about all of them, such as that their hashes do not collide, is
false.

The Node and Lift programs are those compiled by the Rust, with the checked
configuration `vectorConfig` (23 variables, bytecode log 17, log inverse rate
6). The Step programs are any two for which the node was compiled
(`programsOf k S`, `Guest/NodeChain.lean`): the node with their capacities
`k`, and what `S` says of their `main`. `Guest/Programs.lean` gives the two
sample Step programs (`Node.compiled`, `samples`).
-/

namespace Results

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM LeanVM.Whir LeanVM.Chain
open LeanVM.Terminal Guest Guest.Node

variable (profile : Profile) {N Q : ℕ} {cfg : WhirConfig}

/-- The Node execution `e` matches the submitted input, and decodes from the commitment in the
submitted proof (`TraceFrom`). -/
def Extracted (k : Node.Caps) (S : StepPrograms) (N : ℕ) (o : Outcome) (e : Execution) : Prop :=
  Node.WitnessOf k S N (input o) e ∧
    TraceFrom nodeTable profile 17 nodeParams (input o) o.2.1 e

/-- For any Node row with at least 23 variables, and the node of any two step programs
(`programsOf k S`). -/
theorem terminal_error (k : Node.Caps) (S : StepPrograms) (hN : 23 ≤ N)
    (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N) (A : Prover (programsOf k S) cfg N Q) :
    Pr (experiment profile A)
        (fun o => accepted N o ∧ ¬ ∃ e, Extracted profile k S N o e) ≤
      nodeError N 17 8 Q := by
  refine le_trans (Terminal.pr_mono _ ?_)
    (terminal_chain_of k S profile hN hcfg hnv A.propose A.root Q A.budget)
  exact fun _ ⟨⟨ok, claims⟩, bad⟩ => ⟨ok, claims, bad⟩

/-- The checked row. -/
theorem terminal_knowledge_soundness (k : Node.Caps) (S : StepPrograms)
    (A : Prover (programsOf k S) vectorConfig 23 Q) :
    Pr (experiment vectorProfile A)
        (fun o => accepted 23 o ∧ ¬ ∃ e, Extracted vectorProfile k S 23 o e) ≤
      nodeError 23 17 8 Q :=
  terminal_error vectorProfile k S le_rfl vectorConfig_spec.1 vectorConfig_spec.2 A

theorem terminal_knowledge_soundness_40 (k : Node.Caps) (S : StepPrograms)
    (A : Prover (programsOf k S) vectorConfig 23 (2 ^ 40)) :
    Pr (experiment vectorProfile A)
        (fun o => accepted 23 o ∧ ¬ ∃ e, Extracted vectorProfile k S 23 o e) < 1 / 2 ^ 61 :=
  lt_of_le_of_lt (terminal_knowledge_soundness k S A) nodeError_40.2

end Results
