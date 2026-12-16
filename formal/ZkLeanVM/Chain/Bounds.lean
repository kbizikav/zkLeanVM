module

public import ZkLeanVM.Chain.Probability
public import ZkLeanVM.Chain.Table

@[expose] public section

/-!
# Quantifying the fixed-hash obstruction

The two budgets below count different queries. The terminal budget
includes the computation of the fixed tree. These are upper bounds for
the error terms in the preceding theorems, not measurements of a prover.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs ZkLeanVM.Terminal

noncomputable def nodeError (N bytecodeLog capLength Q : ℕ) : ℚ :=
  let n := Q + nodeQV N bytecodeLog capLength nodeCW
  (n : ℚ) * (kfsDelta (1 / 2 ^ nodeBits) n + nodeT N bytecodeLog capLength nodeCW / 256 ^ 30)

namespace Protocol

theorem fixed_replay_40 {α β : Type} (D : Protocol) (game : Comp α)
    (finish : α × Edges → Coins β) (C : Programs BClaim)
    (hc : game.QueryCostAtMost permutationCallCost (2 ^ 40)) (st : β → List F) :
    Pr (joint game finish) (fun o => D.Replayed C o.1 (st o.2)) < 1 / 2 ^ 163 := by
  refine lt_of_le_of_lt (D.pr_fixed_replay game finish C (by decide +kernel) hc st) ?_
  rw [InfoHash.matchError, show Fintype.card Rate = P ^ 8 from card_half]
  decide +kernel

private theorem fsDelta_mono_error {ε ε' : ℚ} (h : ε ≤ ε') (N : ℕ) :
    fsDelta ε N ≤ fsDelta ε' N := by unfold fsDelta; gcongr

/-- With these example parameters the missing-replay probability is at
least the acceptance probability minus less than 2⁻⁵⁸. The two layer
errors and the number of keys are explicit hypotheses. -/
theorem missing_40 {α β : Type} (D : Protocol) (game : Comp α)
    (finish : α × Edges → Coins β) (C : Programs BClaim)
    (hc : game.QueryCostAtMost permutationCallCost (2 ^ 40))
    (accepted : β → Prop) (st : β → List F)
    (ht : ∀ a, Pr (finish a) (fun b => accepted b ∧ ¬ ∃ e, NodeEvidence C e (st b)) ≤
      nodeError 23 17 8 (2 ^ 40))
    (hl : D.lift.ε ≤ 1 / 2 ^ 100) (hs : D.step.ε ≤ 1 / 2 ^ 99) (hk : D.keys.length ≤ 16) :
    Pr (joint game finish) (fun o => accepted o.2) - 1 / 2 ^ 58 <
      Pr (joint game finish) (fun o => accepted o.2 ∧ D.Missing C o.1 (st o.2)) := by
  have hN : 2 ^ 40 < stateCount := by decide +kernel
  refine lt_of_lt_of_le (sub_lt_sub_left ?_ _)
    (D.pr_missing_lower game finish C hN hc accepted st ht)
  have hn := fsDelta_nonneg (ε := Reduction.error) (by unfold Reduction.error; positivity) hN
  have bound : D.logError (2 ^ 40) ≤
      (2 ^ 40 : ℚ) * fsDelta (1 / 2 ^ 100) (2 ^ 40) +
      (2 ^ 40 : ℚ) * fsDelta (1 / 2 ^ 99) (2 ^ 40) +
      16 * ((2 ^ 40 : ℚ) * fsDelta Reduction.error (2 ^ 40)) := by
    unfold logError
    push_cast
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (fsDelta_mono_error hl _) (by positivity))
      (mul_le_mul_of_nonneg_left (fsDelta_mono_error hs _) (by positivity)))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mul_nonneg (by positivity) hn))
  refine lt_of_le_of_lt (add_le_add_left (add_le_add_right bound _) _) ?_
  rw [Reduction.error, card_EF, InfoHash.matchError, show Fintype.card Rate = P ^ 8 from card_half]
  decide +kernel

end Protocol

end ZkLeanVM.Chain
