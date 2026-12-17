module

public import ZkGuest.Obstruction
public import ZkGuest.Fixture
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

def Linked (D : Protocol) (N : ℕ) (E : Edges) (b : TInput) : Prop :=
  ∃ e, Node.Witness N b e ∧ LoggedCalls D E e

def Missing (D : Protocol) (N : ℕ) (E : Edges) (b : TInput) : Prop :=
  D.Gap E (∃ e, Node.Witness N b e) (Linked D N E b)

theorem Linked.match_leaf {D N E b} (h : Linked D N E b) :
    ∃ tag a, InfoHash E tag a (programs.hashLeaf a) := by
  obtain ⟨_, he, log⟩ := h
  exact log.match_leaf he.toNodeEvidence

end Recursion

namespace Node

abbrev Outcome := {b : TInput // b.Small} × HLog × Bool

def accepted (N : ℕ) (o : Outcome) : Prop :=
  o.2.2 = true ∧ ∃ spark lift, NodeInput N 17 liftCap o.1.1 spark lift

def input (o : Outcome) : TInput := o.1.1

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
        (fun o => accepted N o ∧ ¬ ∃ e, Witness N (input o) e) ≤
      nodeError N 17 8 Q := by
  refine le_trans (Terminal.pr_mono _ ?_)
    (terminal_chain_programs profile hN hcfg hnv A.propose A.root Q A.budget)
  exact fun _ h => ⟨h.1.1, h.1.2, h.2⟩

/-- A bound directly on the original terminal experiment. The remaining
event concerns the fixed guest and charges no hypothetical permutation. -/
theorem fixed_bound (hN : 23 ≤ N) (hcfg : nodeTable profile.logInvRate N = some cfg)
    (hnv : cfg.factorAt 0 + nv cfg 1 = N) (A : Prover cfg N Q) :
    let coins := experiment profile A
    Pr coins (fun o => accepted N o ∧ ¬ ExecutionTree N (input o)) ≤
      nodeError N 17 8 Q +
        Pr coins (fun o => accepted N o ∧ Recursion.Obstructed N (input o)) := by
  refine le_trans (Protocol.pr_cover _ ?_) (add_le_add (terminal_error profile hN hcfg hnv A) le_rfl)
  rintro o ⟨ha, hn⟩
  by_cases he : ∃ e, Witness N (input o) e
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
    let missing := Pr coins (fun o => accepted N o.2 ∧ Recursion.Missing D N o.1 (input o.2))
    let err := nodeError N 17 8 Q + D.logError q
    Pr coins (fun o => accepted N o.2 ∧ ¬ ExecutionTree N (input o.2)) ≤ err + missing ∧
      Pr coins (fun o => accepted N o.2) - (err + q * fsDelta InfoHash.matchError q) ≤ missing := by
  intro D coins missing err
  have ht := fun a => terminal_error profile hN hcfg hnv (A a)
  let evidence := fun (_ : Edges) o => ∃ e, Witness N (input o) e
  let linked := fun E o => Recursion.Linked D N E (input o)
  refine ⟨le_trans (Terminal.pr_mono _ ?_) (D.pr_unlinked game (finish profile A) hq hc
    (accepted N) evidence ht linked), D.pr_gap_lower game (finish profile A) programs hq hc
      (accepted N) evidence ht linked (fun h => Recursion.Linked.match_leaf h)⟩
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
    Pr coins (fun o => Recursion.Linked D 23 o.1 (input o.2)) < 1 / 2 ^ 163 ∧
      Pr coins (fun o => accepted 23 o.2) - 1 / 2 ^ 58 <
        Pr coins (fun o => accepted 23 o.2 ∧ Recursion.Missing D 23 o.1 (input o.2)) := by
  intro D coins
  have hq : 2 ^ 40 < stateCount := by decide +kernel
  refine ⟨lt_of_le_of_lt (Protocol.pr_link game (finish profile A) programs hq hc
      (fun E o => Recursion.Linked D 23 E (input o)) (fun h => h.match_leaf)) ?_,
    lt_of_lt_of_le (sub_lt_sub_left (D.error_40 hl hs (show 6 ≤ Protocol.keyBudget by decide)) _)
      (recursion_bounds profile le_rfl hcfg hnv A lift step game hq hc).2⟩
  push_cast
  exact Protocol.leaf_match_40

/-- The terminal configuration selected by the compiled vectors. -/
noncomputable def vectorConfig : WhirConfig := Classical.choose node_config

def vectorProfile : Profile := ⟨100, 28, 5, 4, 1, 6, 6, false, false⟩

theorem fixed_40 (A : Prover vectorConfig 23 (2 ^ 40)) :
    let coins := experiment vectorProfile A
    Pr coins (fun o => accepted 23 o ∧ ¬ ExecutionTree 23 (input o)) <
      1 / 2 ^ 61 + Pr coins (fun o => accepted 23 o ∧ Recursion.Obstructed 23 (input o)) := by
  have h := Classical.choose_spec node_config
  exact lt_of_le_of_lt (fixed_bound vectorProfile le_rfl h.1 h.2 A)
    (add_lt_add_left nodeError_40.2 _)

/-- With the checked rows, even the event that both sample statements
are derivable still leaves a large missing-replay term whenever acceptance
is likely. No layer error or list bound is assumed. -/
theorem checked_replay_40 (game : Comp α) (hc : game.QueryCostAtMost permutationCallCost (2 ^ 40))
    (A : α × Edges → Prover vectorConfig 23 (2 ^ 40)) :
    let D := Recursion.protocol Reader.liftLayer Reader.stepLayer
    let coins := Protocol.joint game (finish vectorProfile A)
    Pr coins (fun o => Recursion.Linked D 23 o.1 (input o.2)) < 1 / 2 ^ 163 ∧
      Pr coins (fun o => accepted 23 o.2) - 5 / 2 ^ 61 <
        Pr coins (fun o => accepted 23 o.2 ∧
          (∀ i, Derivable (programs.rule i) (programs.maxChildren i) (input o.2).publicInput) ∧
          Recursion.Missing D 23 o.1 (input o.2)) := by
  intro D coins
  have h := Classical.choose_spec node_config
  have hq : 2 ^ 40 < stateCount := by decide +kernel
  have err : nodeError 23 17 8 (2 ^ 40) + D.logError (2 ^ 40) +
      ((2 ^ 40 : ℕ) : ℚ) * fsDelta InfoHash.matchError (2 ^ 40) < 5 / 2 ^ 61 := by
    rw [Protocol.logError, show D.lift.ε = 1 / 2 ^ 100 from rfl,
      show D.step.ε = 1 / 2 ^ 100 from rfl, show D.keys.length = 6 from rfl,
      Reduction.error, card_EF, InfoHash.matchError, show Fintype.card Rate = P ^ 8 from card_half]
    decide +kernel
  refine ⟨(replay_40 vectorProfile h.1 h.2 A Reader.liftLayer Reader.stepLayer
      le_rfl (by change (1 : ℚ) / 2 ^ 100 ≤ _; decide +kernel) game hc).1,
    lt_of_lt_of_le (sub_lt_sub_left err _) (le_trans (recursion_bounds vectorProfile
      le_rfl h.1 h.2 A Reader.liftLayer Reader.stepLayer game hq hc).2 (Terminal.pr_mono _ ?_))⟩
  rintro o ⟨ha, hm⟩
  obtain ⟨e, he⟩ := hm.2.1
  exact ⟨ha, fun i => (Fixture.derivable_iff i _).mpr he.valid.2.1, hm⟩

end Node

end ZkGuest
