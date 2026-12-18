module

public import ZkLeanVM.Chain.Order
public import ZkLeanVM.Chain.Probability

@[expose] public section

/-!
# Four ways for a log to fail the recursion checks

The test is local to one permutation log. It never compares a digest in
a randomly sampled log with the digest of a fixed hash function.
-/

namespace ZkLeanVM.Chain.Protocol

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

variable (D : Protocol) (E : Edges)

/-- One directed dependency, from a reduction output to an input.
The same log may contain many different reductions of the same claim. -/
def Depends (out c : BClaim) : Prop :=
  ∃ k ∈ D.keys, k.n = 21 ∧ ∃ cs, k.Checked E cs out ∧ c ∈ cs

/-- Local conditions sufficient for every dependency to decrease in rank. -/
def Ordered : Prop :=
  Reduction.Timely E ∧ ∀ k ∈ D.keys, NoFail (relabel (Reduction.rename k.iv) E)

/-- The session, table, pair of records or order violation can be chosen
after all answers are known. None of the tests uses a terminal proof. -/
inductive Breach : Prop
  | reader {layer p x} :
      (layer = D.lift ∨ layer = D.step) → layer.Checked E p x →
      ¬ ValidExecution Poseidon.permute p x → Breach
  | reduction {k cs out} : k ∈ D.keys → k.Checked E cs out → trueOf k.table out →
      (¬ ∀ c ∈ cs, trueOf k.table c) → Breach
  | collision {a b t u d} : InfoHash E t a d → InfoHash E u b d → a ≠ b → Breach
  | order : ¬ D.Ordered E → Breach

/-- The timing estimate charges one new failure event, shared by all keys. -/
noncomputable def recursionError (q : ℕ) : ℚ := D.logError q + q * Reduction.predictionCost q

variable {D E}

theorem Depends.decreases {out c} (d : D.Depends E out c)
    (h : D.Ordered E) :
    Reduction.rank E c < Reduction.rank E out := by
  obtain ⟨k, hk, hn, cs, hc, hm⟩ := d
  exact hc.rank_lt hn h.1 (h.2 k hk) hm

theorem acyclic (h : D.Ordered E) {c} :
    ¬ Relation.TransGen (D.Depends E) c c := by
  have path {a b} (p : Relation.TransGen (D.Depends E) a b) :
      Reduction.rank E b < Reduction.rank E a := by
    induction p with
    | single d => exact d.decreases h
    | tail _ d ih => exact (d.decreases h).trans ih
  exact fun p => (lt_irrefl _) (path p)

theorem no_breach (good : D.Good E) (t : Reduction.Timely E) : ¬ D.Breach E := by
  intro b
  cases b with
  | @reader layer p x hl check bad =>
    have r : Reliable layer.family E := by
      rcases hl with rfl | rfl
      · exact good.1
      · exact good.2.1
    obtain ⟨_, e, _, hv⟩ := layer.extract_before r.1 r.2 check
    exact bad ⟨e, hv⟩
  | reduction hk hc ht hw => exact hw (Reduction.Key.sound (good.2.2 _ hk) hc ht)
  | collision ha hb ne => exact ne (InfoHash.inj good.1.1 ha hb).2
  | order bad => exact bad ⟨t, fun k hk => (good.2.2 k hk).1⟩

variable (D) {α : Type} (game : Comp α) {q : ℕ}

/-- The reduction proof already charges all its sessions, including
their intermediate states. Only the ordering of claims is extra. -/
theorem pr_not_ordered (hq : q < stateCount) (hc : game.QueryCostAtMost permutationCallCost q) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ D.Ordered a.2) ≤
      D.keys.length * (q * fsDelta Reduction.error q) + q * Reduction.predictionCost q := by
  refine le_trans (pr_cover _ ?_) (add_le_add (pr_bad_keys game hq hc D.keys)
    (Reduction.pr_not_timely game hq hc))
  intro a bad
  by_cases h : ∀ k ∈ D.keys, k.Good a.2
  · exact .inr (fun t => bad ⟨t, fun k hk => (h k hk).1⟩)
  · exact .inl h

theorem pr_cycle (hq : q < stateCount) (hc : game.QueryCostAtMost permutationCallCost q) :
    Pr ((game.interp lazyPermutation).run [])
      (fun a => ∃ c, Relation.TransGen (D.Depends a.2) c c) ≤
      D.keys.length * (q * fsDelta Reduction.error q) + q * Reduction.predictionCost q := by
  refine le_trans (Terminal.pr_mono _ ?_) (D.pr_not_ordered game hq hc)
  rintro a ⟨_, cycle⟩ h
  exact acyclic h cycle

theorem pr_breach (hq : q < stateCount) (hc : game.QueryCostAtMost permutationCallCost q) :
    Pr ((game.interp lazyPermutation).run []) (fun a => D.Breach a.2) ≤ D.recursionError q := by
  refine le_trans (pr_cover _ ?_) (add_le_add (D.pr_bad_log game hq hc)
    (Reduction.pr_not_timely game hq hc))
  intro a hb
  by_cases h : D.Good a.2
  · exact .inr (fun t => no_breach h t hb)
  · exact .inl h

end ZkLeanVM.Chain.Protocol
