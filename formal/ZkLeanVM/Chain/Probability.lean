module

public import ZkLeanVM.Chain.Composition

@[expose] public section

/-!
# The ideal permutation's log is good, but with a small probability

A game that queries a lazily sampled permutation leaves a log on which both
verifier families and every reduction key are reliable (`Protocol.Good`),
except with probability `logError` (`pr_bad_log`). `FixedLog` uses this only
to show that its named assumptions hold for an ideal permutation.
-/

namespace ZkLeanVM.Chain.Protocol

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

variable {α : Type}

theorem pr_cover (coins : Coins α) {p q r : α → Prop}
    (h : ∀ a, p a → q a ∨ r a) : Pr coins p ≤ Pr coins q + Pr coins r := by
  classical
  rw [pr_eq_ex, pr_eq_ex, pr_eq_ex, ← ex_add]
  refine ex_mono _ fun a => ?_
  by_cases hp : p a
  · rcases h a hp with hq | hr <;> simp [*] <;> split <;> norm_num
  · rw [ite_eq_right hp]
    split_ifs <;> norm_num

variable (D : Protocol) (game : Comp α) {N : ℕ}

/-- A query is counted once for each of the two layer families and each
fixed reduction key, regardless of the number of sessions in the log. -/
noncomputable def logError (N : ℕ) : ℚ :=
  N * fsDelta D.lift.ε N + N * fsDelta D.step.ε N +
    D.keys.length * (N * fsDelta Reduction.error N)

theorem pr_bad_keys (hN : N < stateCount) (hc : game.QueryCostAtMost permutationCallCost N)
    (keys : List Reduction.Key) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ ∀ k ∈ keys, k.Good a.2) ≤
      keys.length * (N * fsDelta Reduction.error N) := by
  induction keys with
  | nil => simp [pr_eq_ex, ex_const]
  | cons k keys ih =>
    have hk : Pr ((game.interp lazyPermutation).run []) (fun a => ¬ k.Good a.2) ≤
        N * fsDelta Reduction.error N :=
      pr_not_reliable (Reduction.family (progTable k.table) k.n) (Reduction.rename k.iv) game hN hc
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine le_trans (pr_cover _ ?_) (add_le_add hk ih)
    intro a h
    rw [List.forall_mem_cons] at h
    exact Classical.or_iff_not_imp_left.mpr fun h' h'' => h ⟨not_not.mp h', h''⟩

theorem pr_bad_log (hN : N < stateCount) (hc : game.QueryCostAtMost permutationCallCost N) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ D.Good a.2) ≤ D.logError N := by
  have hl := pr_not_reliable D.lift.family (Equiv.refl _) game hN hc
  have hs := pr_not_reliable D.step.family (Equiv.refl _) game hN hc
  simp only [relabel_refl, Layer.family_error] at hl hs
  unfold logError
  refine le_trans (pr_cover _ (q := fun a => ¬ (Reliable D.lift.family a.2 ∧
    Reliable D.step.family a.2)) ?_) (add_le_add ?_ (pr_bad_keys game hN hc D.keys))
  · intro a h
    by_cases hr : Reliable D.lift.family a.2 ∧ Reliable D.step.family a.2
    · exact .inr fun hk => h ⟨hr.1, hr.2, hk⟩
    · exact .inl hr
  · refine le_trans (pr_cover _ ?_) (add_le_add hl hs)
    intro a h
    by_cases hr : Reliable D.lift.family a.2
    · exact .inr fun h' => h ⟨hr, h'⟩
    · exact .inl hr

end ZkLeanVM.Chain.Protocol
