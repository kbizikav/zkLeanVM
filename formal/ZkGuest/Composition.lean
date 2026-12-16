module

public import ZkGuest.Obstruction
public import ZkLeanVM.Chain.Bounds

@[expose] public section

/-!
# From the terminal theorem to execution trees

`fixed_bound` uses just the terminal experiment. In the separate permutation
experiment the prover can use the whole outcome of the permutation game.
Both terminal budgets include building the fixed tree.
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Whir
open ZkLeanVM.Terminal ZkLeanVM.Fs ZkLeanVM.Chain

namespace Recursion

noncomputable def protocol (lift step : Layer) : Protocol := ⟨lift, step, keys⟩

def Linked (D : Protocol) (E : Edges) (st : List F) : Prop :=
  ∃ e, NodeEvidence programs e st ∧ LoggedCalls D E e

def Missing (D : Protocol) (E : Edges) (st : List F) : Prop :=
  D.Gap programs E st (Linked D E st)

theorem Linked.match_leaf {D E st} (h : Linked D E st) :
    ∃ tag a, InfoHash E tag a (programs.hashLeaf a) := by
  obtain ⟨_, he, log⟩ := h
  exact log.match_leaf he

end Recursion

namespace Node

abbrev Outcome := {b : TInput // b.Small} × HLog × Bool

def accepted (N : ℕ) (o : Outcome) : Prop :=
  o.2.2 = true ∧ ∃ spark lift, NodeInput N 17 liftCap o.1.1 spark lift

def statement (o : Outcome) : List F := o.1.1.publicInput

/-- The two conditions on the terminal adversary in `terminal_chain_programs`. -/
structure Prover (cfg : WhirConfig) (N Q : ℕ) where
  propose : List F → HComp {b : TInput // b.Small}
  root : ∀ r E₀ b E₁, HRuns (propose r) E₀ b E₁ → b.1.fixed.root = r
  budget : (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
      (fixedTable programs.pair programs.lift programs.node N) (lh cfg 0)) (lh cfg 0) 0
    >>= fun d => propose (encode240 d)).QueryCostAtMost hashCost Q

variable {α : Type} {cfg : WhirConfig} {N Q : ℕ} (profile : Profile)

noncomputable def experiment (A : Prover cfg N Q) : Coins Outcome :=
  hrun (kexperiment (treeDigest (baseLeaf (nv cfg 1) (cfg.factorAt 0)
    (fixedTable programs.pair programs.lift programs.node N) (lh cfg 0)) (lh cfg 0) 0
    >>= fun d => A.propose (encode240 d)) (tVerify nodeTable profile 17))

theorem terminal_error (hN : 23 ≤ N) (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N) (A : Prover cfg N Q) :
    Pr (experiment profile A)
        (fun o => accepted N o ∧ ¬ ∃ e, NodeEvidence programs e (statement o)) ≤
      nodeError N 17 8 Q := by
  refine le_trans (Terminal.pr_mono _ ?_)
    (terminal_chain_programs profile hN hcfg hnv A.propose A.root Q A.budget)
  exact fun _ h => ⟨h.1.1, h.1.2, h.2⟩

/-- A bound directly on the original terminal experiment. The remaining
event concerns the fixed guest and charges no hypothetical permutation. -/
theorem fixed_bound (hN : 23 ≤ N) (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N) (A : Prover cfg N Q) :
    let coins := experiment profile A
    Pr coins (fun o => accepted N o ∧ ¬ ExecutionTree (statement o)) ≤
      nodeError N 17 8 Q +
        Pr coins (fun o => accepted N o ∧ Recursion.Obstructed (statement o)) := by
  refine le_trans (Protocol.pr_cover _ ?_) (add_le_add (terminal_error profile hN hcfg hnv A) le_rfl)
  rintro o ⟨ha, hn⟩
  by_cases he : ∃ e, NodeEvidence programs e (statement o)
  · exact .inr ⟨ha, he, fun _ v => (Recursion.tree_or_obstruction v).resolve_left hn⟩
  · exact .inl ⟨ha, he⟩

noncomputable def finish (A : α × Edges → Prover cfg N Q) (a : α × Edges) : Coins Outcome :=
  experiment profile (A a)

/-- The second inequality explains why the first one alone does not
establish a small recursion error for the guest's fixed hash functions. -/
theorem recursion_bounds (hN : 23 ≤ N) (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N) (A : α × Edges → Prover cfg N Q)
    (lift step : Layer) (game : Comp α) {q : ℕ} (hq : q < stateCount)
    (hc : game.QueryCostAtMost permutationCallCost q) :
    let D := Recursion.protocol lift step
    let coins := Protocol.joint game (finish profile A)
    let missing := Pr coins (fun o => accepted N o.2 ∧ Recursion.Missing D o.1 (statement o.2))
    let err := nodeError N 17 8 Q + D.logError q
    Pr coins (fun o => accepted N o.2 ∧ ¬ ExecutionTree (statement o.2)) ≤ err + missing ∧
      Pr coins (fun o => accepted N o.2) - (err + q * fsDelta InfoHash.matchError q) ≤ missing := by
  intro D coins missing err
  have ht := fun a => terminal_error profile hN hcfg hnv (A a)
  refine ⟨le_trans (Terminal.pr_mono _ ?_) (D.pr_unlinked game (finish profile A)
    (fun _ => programs) hq hc (accepted N) statement ht (Recursion.Linked D)),
    D.pr_gap_lower game (finish profile A) programs hq hc (accepted N) statement ht
      (Recursion.Linked D) (fun h => h.match_leaf)⟩
  rintro ⟨E, o⟩ ⟨ha, hn⟩
  exact ⟨ha, fun ⟨good, _, he, log⟩ => hn (log.tree good rfl he)⟩

/-- The two layer bounds are the only numerical hypotheses beyond the
two query budgets. The key count follows from the compiled programs. -/
theorem replay_40 (hcfg : nodeTable profile.logInvRate 23 = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = 23) (A : α × Edges → Prover cfg 23 (2 ^ 40))
    (lift step : Layer) (hl : lift.ε ≤ 1 / 2 ^ 100) (hs : step.ε ≤ 1 / 2 ^ 99)
    (game : Comp α) (hc : game.QueryCostAtMost permutationCallCost (2 ^ 40)) :
    let D := Recursion.protocol lift step
    let coins := Protocol.joint game (finish profile A)
    Pr coins (fun o => Recursion.Linked D o.1 (statement o.2)) < 1 / 2 ^ 163 ∧
      Pr coins (fun o => accepted 23 o.2) - 1 / 2 ^ 58 <
        Pr coins (fun o => accepted 23 o.2 ∧ Recursion.Missing D o.1 (statement o.2)) := by
  intro D coins
  have hq : 2 ^ 40 < stateCount := by decide +kernel
  refine ⟨lt_of_le_of_lt (Protocol.pr_link game (finish profile A) programs hq hc statement
      (Recursion.Linked D) (fun h => h.match_leaf)) ?_,
    lt_of_lt_of_le (sub_lt_sub_left (D.error_40 hl hs (show 4 ≤ (16 : ℕ) by decide)) _)
      (recursion_bounds profile le_rfl hcfg hnv A lift step game hq hc).2⟩
  push_cast
  exact Protocol.leaf_match_40

end Node

end ZkGuest
