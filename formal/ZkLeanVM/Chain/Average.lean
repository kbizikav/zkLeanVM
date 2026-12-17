module

public import ZkLeanVM.Chain.Drift

@[expose] public section

/-!
# A single bounded comparison over the terminal coins

All tests use the same next edge. Clip their combined potential before
taking expectations. The two sides at an index can cancel, as can the
signed differences at different indices. The score need not be computable.
-/

namespace ZkLeanVM.Chain.Protocol

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

noncomputable def keysScore (ks : List Reduction.Key) (E : Edges) : ℚ :=
  (ks.map fun k => Ψ (Reduction.family (progTable k.table) k.n)
    (relabel (Reduction.rename k.iv) E)).sum

private theorem keys_nonneg (ks : List Reduction.Key) (E : Edges) : 0 ≤ keysScore ks E :=
  List.sum_nonneg fun _ h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact Ψ_nonneg _ _

private theorem safe {S : Type} {fam : Family S} {E : Edges} (h : Ψ fam E < 1) : Reliable fam E :=
  by_contra fun no => h.not_ge (one_le_Ψ (fun hf => Classical.byContradiction fun hn => no ⟨hf, hn⟩))

private theorem keys_safe (ks : List Reduction.Key) (E : Edges) (h : keysScore ks E < 1) :
    ∀ k ∈ ks, k.Good E := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [keysScore, List.map_cons, List.sum_cons] at h
    rw [List.forall_mem_cons]
    exact ⟨safe (lt_of_le_of_lt (le_add_of_nonneg_right (keys_nonneg ks E)) h),
      ih (lt_of_le_of_lt (le_add_of_nonneg_left (Ψ_nonneg _ _)) h)⟩

variable (D : Protocol) {q : ℕ}

/-- The same score is evaluated on the actual and freshly extended prefix. -/
noncomputable def score (E : Edges) : ℚ :=
  min 1 (Ψ D.lift.family E + Ψ D.step.family E + keysScore D.keys E + Reduction.loss E)

private theorem loss_nonneg (E : Edges) : 0 ≤ Reduction.loss E := by
  unfold Reduction.loss
  split <;> norm_num

theorem score_range (E : Edges) : 0 ≤ D.score E ∧ D.score E ≤ 1 :=
  ⟨le_min zero_le_one (add_nonneg (add_nonneg (add_nonneg (Ψ_nonneg _ _) (Ψ_nonneg _ _))
    (keys_nonneg _ _)) (loss_nonneg _)), min_le_left _ _⟩

theorem score_hit (E : Edges) (h : D.Breach E) : 1 ≤ D.score E := by
  refine le_min le_rfl (le_of_not_gt fun small => ?_)
  have hl := Ψ_nonneg D.lift.family E
  have hs := Ψ_nonneg D.step.family E
  have hk := keys_nonneg D.keys E
  have ht := loss_nonneg E
  refine no_breach (D := D) (E := E) ⟨safe ?_, safe ?_, keys_safe _ _ ?_⟩ ?_ h
  · linarith only [small, hs, hk, ht]
  · linarith only [small, hl, hk, ht]
  · linarith only [small, hl, hs, ht]
  · by_contra late
    rw [Reduction.loss, ite_eq_right late] at small
    linarith only [small, hl, hs, hk]

private theorem keys_fresh (ks : List Reduction.Key) (hq : q < stateCount)
    (E : Edges) (x : PoseidonState) (len : E.length < q) (new : List.lookup x E = none) :
    Ex (freshState (E.map Prod.snd)) (fun y => keysScore ks ((x, y) :: E)) ≤
      keysScore ks E + ks.length * fsDelta Reduction.error q := by
  induction ks with
  | nil => simp [keysScore, ex_const]
  | cons k ks ih =>
    have hf := Ψ_relabel_fwd (Reduction.family (progTable k.table) k.n)
      (Reduction.rename k.iv) hq E x len new
    simp only [keysScore, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ,
      ex_add, add_mul, one_mul] at ih ⊢
    exact (add_le_add hf ih).trans (le_of_eq (by
      change _ + fsDelta Reduction.error q + _ = _
      ring))

private noncomputable def rate (q : ℕ) : ℚ :=
  fsDelta D.lift.ε q + fsDelta D.step.ε q + D.keys.length * fsDelta Reduction.error q +
    Reduction.predictionCost q

private theorem rate_nonneg (hq : q < stateCount) : 0 ≤ D.rate q :=
  add_nonneg (add_nonneg (add_nonneg (fsDelta_nonneg D.lift.nonneg hq)
    (fsDelta_nonneg D.step.nonneg hq)) (mul_nonneg (Nat.cast_nonneg _)
    (fsDelta_nonneg (by unfold Reduction.error; positivity) hq))) (Reduction.cost_nonneg hq)

private theorem score_fresh (hq : q < stateCount) (E : Edges) (x : PoseidonState)
    (len : E.length < q) (new : List.lookup x E = none) :
    Ex (freshState (E.map Prod.snd)) (fun y => D.score ((x, y) :: E)) ≤
      D.score E + D.rate q := by
  rw [score, ← min_add_add_right]
  refine le_min ((ex_le_const _ (fun _ => (score_range D _).2)).trans
    (le_add_of_nonneg_right (rate_nonneg D hq))) ?_
  have a := Ψ_fwd D.lift.family hq E x len new
  have b := Ψ_fwd D.step.family hq E x len new
  rw [Layer.family_error] at a b
  unfold score
  refine (ex_mono _ (fun _ => min_le_right _ _)).trans ?_
  rw [ex_add, ex_add, ex_add]
  unfold rate
  linarith only [a, b, keys_fresh D.keys hq E x len new, Reduction.loss_fwd hq E x len]

/-- Outside the displayed cases the log must be empty. The mean gap
still averages over all outcomes including the empty ones. -/
theorem pr_breach_on {α : Type} (coins : Coins α) (log : α → Edges)
    (active : α → Prop) (idle : ∀ a, ¬ active a → log a = [])
    (hq : q < stateCount) (budget : ∀ a, (log a).length ≤ q) :
    Pr coins (fun a => D.Breach (log a)) ≤
      Pr coins active * D.recursionError q + q * Trace.average coins log D.score q := by
  have nil : D.score [] = 0 := by
    have keys : keysScore D.keys [] = 0 := by
      simp [keysScore, relabel, Ψ_nil]
    simp [score, Ψ_nil, keys, Reduction.loss, Reduction.Timely]
  refine (Trace.pr_sum_on coins log D.score active idle budget (fun E => (D.score_range E).1) nil
    (rate_nonneg D hq) (score_fresh D hq) D.score_hit).trans ?_
  refine le_of_eq (congrArg₂ (· + ·) ?_ ?_)
  · unfold rate recursionError logError
    ring
  · unfold Trace.average
    by_cases zero : q = 0
    · simp [zero]
    · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr zero)).symm

theorem pr_breach_average {α : Type} (coins : Coins α) (log : α → Edges)
    (hq : q < stateCount) (budget : ∀ a, (log a).length ≤ q) :
    Pr coins (fun a => D.Breach (log a)) ≤
      D.recursionError q + q * Trace.average coins log D.score q := by
  simpa only [pr_eq_ex, ↓reduceIte, ex_const, one_mul] using
    D.pr_breach_on coins log (fun _ => True) (by simp) hq budget

end ZkLeanVM.Chain.Protocol
