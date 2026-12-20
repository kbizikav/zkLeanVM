module

public import ZkGuest.Programs
public import ZkGuest.Node.Game

@[expose] public section

/-!
# Terminal knowledge soundness of the compiled Node

The terminal verifier `tVerify` hashes with a random oracle, which the
deployment instantiates with Keccak-256. A terminal prover submits one Node
input. Its hash queries cost at most `Q` units, including the setup that
commits to the fixed programs. Acceptance without a valid Node execution that
matches the submitted public region and has both table claims true costs at
most `nodeError 23 17 8 Q`. At `Q = 2^40` that is below `2^-61`.

The Node, Lift and Step programs are those compiled by the Rust, with the
checked configuration `vectorConfig` (23 variables, bytecode log 17, log
inverse rate 6).
-/

namespace Results

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM ZkLeanVM.Whir ZkLeanVM.Chain
open ZkLeanVM.Terminal ZkGuest ZkGuest.Node

variable (profile : Profile) {N Q : ℕ} {cfg : WhirConfig}

/-- For any Node row with at least 23 variables. -/
theorem terminal_error (hN : 23 ≤ N) (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N) (A : Prover cfg N Q) :
    Pr (experiment profile A) (fun o => accepted N o ∧ ¬ ∃ e, Witness N (input o) e) ≤
      nodeError N 17 8 Q := by
  refine le_trans (Terminal.pr_mono _ ?_)
    (terminal_chain_programs profile hN hcfg hnv A.propose A.root Q A.budget)
  exact fun _ ⟨⟨ok, claims⟩, bad⟩ => ⟨ok, claims, fun ⟨e, w, _⟩ => bad ⟨e, w⟩⟩

/-- The checked row. -/
theorem terminal_knowledge_soundness (A : Prover vectorConfig 23 Q) :
    Pr (experiment vectorProfile A) (fun o => accepted 23 o ∧ ¬ ∃ e, Witness 23 (input o) e) ≤
      nodeError 23 17 8 Q :=
  terminal_error vectorProfile le_rfl vectorConfig_spec.1 vectorConfig_spec.2 A

theorem terminal_knowledge_soundness_40 (A : Prover vectorConfig 23 (2 ^ 40)) :
    Pr (experiment vectorProfile A) (fun o => accepted 23 o ∧ ¬ ∃ e, Witness 23 (input o) e) <
      1 / 2 ^ 61 :=
  lt_of_le_of_lt (terminal_knowledge_soundness A) nodeError_40.2

end Results
