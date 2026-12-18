module

public import ZkLeanVM.Chain.Selection
public import ZkLeanVM.Chain.Bounds
public import ZkLeanVM.Chain.Window
public import ZkLeanVM.Chain.Average

@[expose] public section

/-!
# The error of a selected family of executions

This result is parametric in both application rules. Everything is
measured on the terminal coins, including the effect of choosing the
executions and their permutation calls after seeing the input.
-/

namespace ZkLeanVM.Chain.Protocol

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs ZkLeanVM.Terminal

variable {α : Type} (D : Protocol) (coins : Coins α) (log : α → Edges) {q : ℕ}

/-- The keys and the timing test are shared by the two readers. -/
noncomputable def drift (n : ℕ) : ℚ :=
  D.lift.drift D.keys coins log n + Trace.excess coins log (Ψ D.step.family) n +
    Trace.excess coins log Reduction.loss n

theorem pr_breach_concrete (hq : q < stateCount) (budget : ∀ a, (log a).length ≤ q) :
    Pr coins (fun a => D.Breach (log a)) ≤ D.recursionError q + D.drift coins log q := by
  have lift := D.lift.pr_checks_concrete D.keys coins log hq budget
  have step := Trace.pr_unreliable coins log D.step.family hq budget
  rw [Layer.family_error] at step
  have both := pr_not_and coins (fun a => D.lift.Checks D.keys (log a))
    (fun a => Reliable D.step.family (log a))
  have all := pr_not_and coins
    (fun a => D.lift.Checks D.keys (log a) ∧ Reliable D.step.family (log a))
    (fun a => Reduction.Timely (log a))
  refine (Terminal.pr_mono coins ?_).trans ((all.trans (add_le_add
    (both.trans (add_le_add lift step)) (Trace.pr_not_timely coins log hq budget))).trans ?_)
  · rintro a bad ⟨⟨⟨l, k⟩, s⟩, t⟩
    exact no_breach ⟨l, s, k⟩ t bad
  · unfold recursionError logError Layer.checkError drift
    exact le_of_eq (by ring)

variable (C : Programs BClaim) (N : ℕ) (cap : List F)

/-- One node matching the exact terminal data suffices. The selected
executions need only be closed under their own true calls. -/
def Unselected (E : Edges) (b : TInput) : Prop :=
  (∃ e, NodeWitness C N 17 cap b e) ∧
    ¬ ∃ e, NodeWitness C N 17 cap b e ∧ ∃ U, U e ∧ D.Selection C E U

variable (input : α → TInput) (accepted : α → Prop)

noncomputable def selectionResidual (n : ℕ) : ℚ :=
  D.drift coins log n +
    Pr coins (fun a => accepted a ∧ D.Unselected C N cap (log a) (input a))

variable (spec : C.Spec) (table : C.TrueOf = trueOf)
    (width : ∀ i, (C.step i).bytecode.length = 2 ^ 21)

include spec table width in
theorem pr_selection {ε : ℚ}
    (terminal : Pr coins (fun a => accepted a ∧ ¬ ∃ e, NodeWitness C N 17 cap (input a) e) ≤ ε)
    (hq : q < stateCount) (budget : ∀ a, (log a).length ≤ q) :
    Pr coins (fun a => accepted a ∧
      ¬ ∀ i, Derivable (C.rule i) (C.maxChildren i) (input a).publicInput) ≤
        ε + D.recursionError q + D.selectionResidual coins log C N cap input accepted q := by
  unfold selectionResidual
  rw [add_assoc ε, ← add_assoc (D.recursionError q)]
  refine (pr_cover _ (r := fun a => accepted a ∧
    (∃ e, NodeWitness C N 17 cap (input a) e) ∧
    ¬ ∀ i, Derivable (C.rule i) (C.maxChildren i) (input a).publicInput) ?_).trans
      (add_le_add terminal ((pr_cover _ ?_).trans
        (add_le_add (D.pr_breach_concrete coins log hq budget) le_rfl)))
  · rintro a ⟨ha, bad⟩
    by_cases w : ∃ e, NodeWitness C N 17 cap (input a) e
    · exact .inr ⟨ha, w, bad⟩
    · exact .inl ⟨ha, w⟩
  rintro a ⟨ha, w, bad⟩
  refine Classical.or_iff_not_imp_left.mpr fun safe => ⟨ha, w, ?_⟩
  rintro ⟨e, h, U, he, sel⟩
  exact bad (sel.derived safe spec table width he h.toNodeEvidence)

/-- The numerical budget for two readers, up to 24 table/IV pairs
and the global ordering test. It does not include the residual. -/
theorem cost_36 (lift : D.lift.ε ≤ 1 / 2 ^ 100) (step : D.step.ε ≤ 1 / 2 ^ 100)
    (keys : D.keys.length ≤ keyBudget) :
    nodeError 23 17 8 (2 ^ 40) + D.recursionError (2 ^ 36) + 1 / 2 ^ 64 < 1 / 2 ^ 61 := by
  have h := D.logError_le (q := 2 ^ 36) (by decide +kernel) lift step keys
  refine lt_of_le_of_lt (add_le_add_left (add_le_add_right (add_le_add_left h _) _) _) ?_
  rw [Reduction.error, card_EF]
  decide +kernel

/-- The comparison uses the complete trace. The short display may be
selected afterwards. Missing calls and changes of order are charged. -/
theorem pr_recorded_36 (display : α → Edges) {p gap : α → Prop}
    (expose : ∀ a, p a → ¬ gap a → D.Breach (display a))
    (budget : ∀ a, (log a).length ≤ 2 ^ 36)
    (lift : D.lift.ε ≤ 1 / 2 ^ 100) (step : D.step.ε ≤ 1 / 2 ^ 100)
    (keys : D.keys.length ≤ keyBudget)
    (mean : Trace.average coins log D.score (2 ^ 36) ≤ 1 / 2 ^ 101)
    (loss : Pr coins (fun a => gap a ∨ ¬ (display a).Sublist (log a)) ≤ 1 / 2 ^ 65) :
    Pr coins p < 1 / 2 ^ 61 - nodeError 23 17 8 (2 ^ 40) := by
  have full := D.pr_breach_average coins log (by decide +kernel) budget
  have cost := D.cost_36 lift step keys
  have prod := mul_le_mul_of_nonneg_left mean (show 0 ≤ ((2 ^ 36 : ℕ) : ℚ) by positivity)
  refine lt_of_le_of_lt ((pr_cover coins ?_).trans (add_le_add full loss)) ?_
  · intro a bad
    refine Classical.or_iff_not_imp_right.mpr fun h => ?_
    exact (expose a bad (not_or.mp h).1).of_sublist (not_not.mp (not_or.mp h).2)
  · push_cast at prod ⊢
    linarith only [prod, cost]

include spec table width in
theorem pr_selection_36
    (terminal : Pr coins (fun a => accepted a ∧ ¬ ∃ e, NodeWitness C 23 17 cap (input a) e) ≤
      nodeError 23 17 8 (2 ^ 40))
    (budget : ∀ a, (log a).length ≤ 2 ^ 36)
    (lift : D.lift.ε ≤ 1 / 2 ^ 100) (step : D.step.ε ≤ 1 / 2 ^ 100)
    (keys : D.keys.length ≤ keyBudget)
    (rem : D.selectionResidual coins log C 23 cap input accepted (2 ^ 36) ≤ 1 / 2 ^ 64) :
    Pr coins (fun a => accepted a ∧
      ¬ ∀ i, Derivable (C.rule i) (C.maxChildren i) (input a).publicInput) < 1 / 2 ^ 61 :=
  lt_of_le_of_lt (D.pr_selection coins log C 23 cap input accepted spec table width terminal
    (by decide +kernel) budget)
    (lt_of_le_of_lt (add_le_add le_rfl rem) (D.cost_36 lift step keys))

end ZkLeanVM.Chain.Protocol
