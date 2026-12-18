module

public import ZkLeanVM.Chain.Breach

@[expose] public section

/-!
# A one-call comparison for concrete traces

Keep the actual prefix and next input. Replace just its answer by a fresh
one and evaluate the same soundness potential. The expectations are over
the original experiment, so the comparison includes any selection of the
trace after the fact. No independence of the selected calls is presumed.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

namespace Trace

variable {α : Type} (coins : Coins α) (log : α → Edges) (Φ : Edges → ℚ)

/-- Logs are stored newest first. After the last call this stays constant. -/
def first (E : Edges) (i : ℕ) := E.drop (E.length - i)

noncomputable def resample (E : Edges) (i : ℕ) : ℚ :=
  let H := first E i
  if h : i < E.length then
    let x := E[E.length - (i + 1)]' (by omega) |>.1
    if H.lookup x = none then Ex (freshState (H.map Prod.snd)) (fun y => Φ ((x, y) :: H))
    else Φ H
  else Φ H

noncomputable def difference (i : ℕ) : ℚ :=
  Ex coins (fun a => Φ (first (log a) (i + 1))) - Ex coins (fun a => resample Φ (log a) i)

/-- The index is uniform and independent of the outcome. Positions past
the last call use the same prefix on both sides. -/
noncomputable def average (q : ℕ) : ℚ :=
  (∑ i ∈ Finset.range q, difference coins log Φ i) / q

theorem average_coin (n : ℕ) :
    average coins log Φ (n + 1) =
      Ex (coin n) (fun i => difference coins log Φ i.val) := by
  rw [average, ex_coin, Fin.sum_univ_eq_sum_range (difference coins log Φ) (n + 1), Nat.cast_succ]

/-- Charge only positive differences, after averaging at the same call
index. The unused positions contribute zero. -/
noncomputable def excess (q : ℕ) : ℚ :=
  ∑ i ∈ Finset.range q, max 0 (difference coins log Φ i)

variable {q : ℕ} {d : ℚ}

private theorem ex_charge (active : α → Prop) (r : ℚ) :
    Ex coins (fun a => open Classical in if active a then r else 0) = Pr coins active * r := by
  rw [pr_eq_ex]
  induction coins with
  | pure a =>
    rw [ex_pure, ex_pure]
    split <;> simp
  | query n k ih =>
    rw [ex_query, ex_query]
    simp only [ih, ← Finset.sum_mul]
    ring

/-- An outcome with an empty log incurs no fresh-draw cost. Selection
after seeing the outcome is still reflected in the signed comparison. -/
theorem pr_sum_on (active : α → Prop) (idle : ∀ a, ¬ active a → log a = [])
    (budget : ∀ a, (log a).length ≤ q)
    (nonneg : ∀ E, 0 ≤ Φ E) (nil : Φ [] = 0) (hd : 0 ≤ d)
    (fresh : ∀ E x, E.length < q → List.lookup x E = none →
      Ex (freshState (E.map Prod.snd)) (fun y => Φ ((x, y) :: E)) ≤ Φ E + d)
    {bad : Edges → Prop} (hit : ∀ E, bad E → 1 ≤ Φ E) :
    Pr coins (fun a => bad (log a)) ≤ Pr coins active * (q * d) + ∑ i ∈ Finset.range q, difference coins log Φ i := by
  classical
  have step (i : ℕ) (hi : i < q) (E : Edges) : resample Φ E i ≤ Φ (first E i) + d := by
    have len : (first E i).length < q := by rw [first, List.length_drop]; omega
    unfold resample
    dsimp only
    split
    · split
      · exact fresh _ _ len (by assumption)
      · exact le_add_of_nonneg_right hd
    · exact le_add_of_nonneg_right hd
  have bound (i : ℕ) (hi : i ≤ q) :
      Ex coins (fun a => Φ (first (log a) i)) ≤
        Pr coins active * (i * d) + ∑ j ∈ Finset.range i, difference coins log Φ j := by
    induction i with
    | zero => simp [first, nil, ex_const]
    | succ i ih =>
      have hs : Ex coins (fun a => resample Φ (log a) i) ≤
          Ex coins (fun a => Φ (first (log a) i) + if active a then d else 0) := by
        apply ex_mono
        intro a
        split
        · exact step i hi (log a)
        · next off => simp [idle a off, resample]
      rw [ex_add, ex_charge] at hs
      have prev := ih (Nat.le_of_succ_le hi)
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
      unfold difference at prev ⊢
      linarith only [hs, prev]
  rw [pr_eq_ex]
  refine le_trans (ex_mono coins ?_) (bound q le_rfl)
  intro a
  rw [first, Nat.sub_eq_zero_of_le (budget a), List.drop_zero]
  split
  · exact hit _ (by assumption)
  · exact nonneg _

theorem pr_sum (budget : ∀ a, (log a).length ≤ q)
    (nonneg : ∀ E, 0 ≤ Φ E) (nil : Φ [] = 0) (hd : 0 ≤ d)
    (fresh : ∀ E x, E.length < q → List.lookup x E = none →
      Ex (freshState (E.map Prod.snd)) (fun y => Φ ((x, y) :: E)) ≤ Φ E + d)
    {bad : Edges → Prop} (hit : ∀ E, bad E → 1 ≤ Φ E) :
    Pr coins (fun a => bad (log a)) ≤ q * d + ∑ i ∈ Finset.range q, difference coins log Φ i := by
  simpa only [pr_eq_ex, ↓reduceIte, ex_const, one_mul] using
    pr_sum_on coins log Φ (fun _ => True) (by simp) budget nonneg nil hd fresh hit

/-- A one-sided comparison suffices. It need not hold separately
conditional on each possible prefix. -/
theorem pr_le (budget : ∀ a, (log a).length ≤ q)
    (nonneg : ∀ E, 0 ≤ Φ E) (nil : Φ [] = 0) (hd : 0 ≤ d)
    (fresh : ∀ E x, E.length < q → List.lookup x E = none →
      Ex (freshState (E.map Prod.snd)) (fun y => Φ ((x, y) :: E)) ≤ Φ E + d)
    {bad : Edges → Prop} (hit : ∀ E, bad E → 1 ≤ Φ E) :
    Pr coins (fun a => bad (log a)) ≤ q * d + excess coins log Φ q := by
  refine (pr_sum coins log Φ budget nonneg nil hd fresh hit).trans (add_le_add le_rfl ?_)
  exact Finset.sum_le_sum fun _ _ => le_max_right _ _

theorem pr_unreliable {S : Type} (fam : Family S) (hq : q < stateCount)
    (budget : ∀ a, (log a).length ≤ q) :
    Pr coins (fun a => ¬ Reliable fam (log a)) ≤
      q * fsDelta fam.ε q + excess coins log (Ψ fam) q := by
  exact pr_le (bad := fun E => ¬ Reliable fam E) coins log (Ψ fam) budget (Ψ_nonneg fam) (Ψ_nil fam)
    (fsDelta_nonneg fam.ε_nonneg hq) (Ψ_fwd fam hq)
    (fun _ hb => one_le_Ψ (fun hf => Classical.byContradiction fun hn => hb ⟨hf, hn⟩))

end Trace
namespace Protocol

variable {α : Type} (coins : Coins α) (log : α → Edges) {q : ℕ}

noncomputable def keyExcess (q : ℕ) (k : Reduction.Key) : ℚ :=
  Trace.excess coins (fun a => relabel (Reduction.rename k.iv) (log a))
    (Ψ (Reduction.family (progTable k.table) k.n)) q

theorem pr_not_and (p r : α → Prop) :
    Pr coins (fun a => ¬ (p a ∧ r a)) ≤
      Pr coins (fun a => ¬ p a) + Pr coins (fun a => ¬ r a) := by
  refine pr_cover _ ?_
  intro a h
  exact Classical.or_iff_not_imp_left.mpr fun hp hr => h ⟨not_not.mp hp, hr⟩

theorem concrete_keys (hq : q < stateCount) (budget : ∀ a, (log a).length ≤ q)
    (keys : List Reduction.Key) :
    Pr coins (fun a => ¬ ∀ k ∈ keys, k.Good (log a)) ≤
      keys.length * (q * fsDelta Reduction.error q) + (keys.map (keyExcess coins log q)).sum := by
  induction keys with
  | nil => simp [pr_eq_ex, ex_const]
  | cons k keys ih =>
    have hk : Pr coins (fun a => ¬ k.Good (log a)) ≤
        q * fsDelta Reduction.error q + keyExcess coins log q k :=
      Trace.pr_unreliable coins (fun a => relabel (Reduction.rename k.iv) (log a))
        (Reduction.family (progTable k.table) k.n) hq (fun a => by simpa [relabel] using budget a)
    simp only [List.forall_mem_cons, List.length_cons, List.map_cons, List.sum_cons,
      Nat.cast_succ, add_mul, one_mul]
    refine (pr_not_and coins (fun a => k.Good (log a))
      (fun a => ∀ j ∈ keys, j.Good (log a))).trans ?_
    linarith only [hk, ih]

end Protocol

namespace Layer

variable {α : Type} (L : Layer) (ks : List Reduction.Key) {q : ℕ}

/-- One verifier family, including record binding, and a fixed list of
table/IV pairs. A layer requiring no proof read need not be charged. -/
def Checks (E : Edges) : Prop := Reliable L.family E ∧ ∀ k ∈ ks, k.Good E

noncomputable def checkError (n : ℕ) : ℚ :=
  n * fsDelta L.ε n + ks.length * (n * fsDelta Reduction.error n)

theorem pr_checks (game : Comp α) (hi : q < stateCount)
    (budget : game.QueryCostAtMost permutationCallCost q) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ L.Checks ks a.2) ≤ L.checkError ks q := by
  have h := pr_not_reliable L.family (Equiv.refl _) game hi budget
  simp only [relabel_refl, family_error] at h
  exact (Protocol.pr_not_and ((game.interp lazyPermutation).run [])
    (fun a => Reliable L.family a.2) (fun a => ∀ k ∈ ks, k.Good a.2)).trans
      (add_le_add h (Protocol.pr_bad_keys game hi budget ks))

variable (coins : Coins α) (log : α → Edges)

noncomputable def drift (n : ℕ) : ℚ :=
  Trace.excess coins log (Ψ L.family) n + (ks.map (Protocol.keyExcess coins log n)).sum

/-- Arbitrary log-valued observations, including postselection.
The penalty is computed from actual one-step expectations. -/
theorem pr_checks_concrete (hi : q < stateCount) (budget : ∀ a, (log a).length ≤ q) :
    Pr coins (fun a => ¬ L.Checks ks (log a)) ≤ L.checkError ks q + L.drift ks coins log q := by
  have lift := Trace.pr_unreliable coins log L.family hi budget
  rw [family_error] at lift
  have both := Protocol.pr_not_and coins (fun a => Reliable L.family (log a))
    (fun a => ∀ k ∈ ks, k.Good (log a))
  refine (both.trans (add_le_add lift (Protocol.concrete_keys coins log hi budget ks))).trans ?_
  unfold drift checkError
  exact le_of_eq (by ring)

end Layer

theorem Trace.pr_not_timely {α : Type} (coins : Coins α) (log : α → Edges)
    {q : ℕ} (hq : q < stateCount) (budget : ∀ a, (log a).length ≤ q) :
    Pr coins (fun a => ¬ Reduction.Timely (log a)) ≤
      q * Reduction.predictionCost q + Trace.excess coins log Reduction.loss q :=
  Trace.pr_le (bad := fun E => ¬ Reduction.Timely E) coins log Reduction.loss
    budget (fun _ => by unfold Reduction.loss; split <;> norm_num)
    (by simp [Reduction.loss, Reduction.Timely]) (Reduction.cost_nonneg hq)
    (fun E x h _ => Reduction.loss_fwd hq E x h) (fun _ h => by simp [Reduction.loss, h])

end ZkLeanVM.Chain
