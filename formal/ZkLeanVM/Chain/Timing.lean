module

public import ZkLeanVM.Chain.Transcript

@[expose] public section

/-!
# Predicting a reduction challenge

A child claim starts on an eight-cell boundary. Its first coordinate takes
the first five cells of the block. When a later permutation call continues
a sponge, the same five cells of its output must be fresh. In the inverse
direction the output is chosen, but continuing an earlier sponge requires
guessing a capacity.
-/

namespace ZkLeanVM.Chain.Reduction

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

def inputEF (e : Edge) : EF := efOf (rateH e.1)

/-- Edges are stored newest first. A repeated query adds no edge. -/
def Timely : Edges → Prop
  | [] => True
  | e :: E => Timely E ∧
      ((∃ a ∈ E, capX e = capY a) → ∀ b ∈ E, challenge e ≠ inputEF b)

private theorem cnt_challenge (v : EF) :
    cnt (fun y => efOf (rateH y) = v) = (P : ℚ) ^ 11 := by
  classical
  have h : (∑ r : Half, if efOf r = v then (1 : ℚ) else 0) = (P : ℚ) ^ 3 := by
    rw [← Equiv.sum_comp rateEquiv.symm, Fintype.sum_prod_type]
    have h₁ (p : EF × (Fin 3 → F)) : efOf (rateEquiv.symm p) = p.1 := rfl
    simp [h₁]
  rw [cnt_split]
  simp only [rateH_symm, h, Finset.sum_const, Finset.card_univ, card_half, nsmul_eq_mul,
    Nat.cast_pow, ← pow_add]

/-- There are at most `N` earlier inputs to predict. After excluding used
answers a fresh permutation call has at least `stateCount - N` choices. -/
noncomputable def predictionCost (N : ℕ) : ℚ :=
  N * (P : ℚ) ^ 11 / ((stateCount : ℚ) - N)

theorem cost_nonneg {N : ℕ} (hN : N < stateCount) : 0 ≤ predictionCost N :=
  div_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hN.le))

open Classical in
noncomputable def loss (E : Edges) : ℚ := if Timely E then 0 else 1

private theorem fresh {N : ℕ} (hN : N < stateCount) (E : Edges) (hlen : E.length < N)
    (used : List PoseidonState) (hu : used.length = E.length) (pair : PoseidonState → Edge)
    (hit : Edge → PoseidonState → Prop)
    (count : ∀ a ∈ E, cnt (hit a) ≤ (P : ℚ) ^ 11)
    (safe : ∀ z, (¬ ∃ a ∈ E, hit a z) → Timely E → Timely (pair z :: E)) :
    Ex (freshState used) (fun z => loss (pair z :: E)) ≤ loss E + predictionCost N := by
  classical
  by_cases h : Timely E
  · rw [loss, ite_eq_left h, zero_add]
    have he := ex_fresh_ind_le used (by rw [hu]; exact hlen.trans hN)
      (fun z => ∃ a ∈ E, hit a z)
    rw [hu] at he
    refine le_trans (le_trans (ex_mono _ ?_) he) ?_
    · intro z
      by_cases bad : ∃ a ∈ E, hit a z
      · rw [ite_eq_left bad, loss]
        split <;> norm_num
      · rw [ite_eq_right bad, loss, ite_eq_left (safe z bad h)]
    have hp : (N : ℚ) < stateCount := Nat.cast_lt.mpr hN
    have hl : (E.length : ℚ) ≤ N := Nat.cast_le.mpr hlen.le
    exact div_mono ((cnt_exists_mem_le E hit _ count).trans
      (mul_le_mul_of_nonneg_right hl (by positivity))) (by positivity)
      (sub_pos.mpr hp) (sub_le_sub_left hl _)
  · rw [loss, ite_eq_right h]
    refine le_trans (ex_le_const _ ?_) (le_add_of_nonneg_right (cost_nonneg hN))
    intro z
    unfold loss
    split <;> norm_num

theorem loss_fwd {N : ℕ} (hN : N < stateCount) (E : Edges) (x : PoseidonState)
    (hl : E.length < N) :
    Ex (freshState (E.map Prod.snd)) (fun y => loss ((x, y) :: E)) ≤ loss E + predictionCost N :=
  fresh hN E hl _ (List.length_map _) (fun y => (x, y))
    (fun b y => efOf (rateH y) = inputEF b) (fun b _ => (cnt_challenge (inputEF b)).le)
    (fun _ h t => ⟨t, fun _ b hb eq => h ⟨b, hb, eq⟩⟩)

/-- A single estimate covers all reductions, including adaptively chosen
inputs, any number of keys, and both directions of the permutation. -/
theorem pr_not_timely {α : Type} (game : Comp α) {N : ℕ}
    (hN : N < stateCount) (hc : game.QueryCostAtMost permutationCallCost N) :
    Pr ((game.interp lazyPermutation).run []) (fun a => ¬ Timely a.2) ≤
      N * predictionCost N := by
  have h := ex_run_le_potential loss (fun _ => by unfold loss; split <;> norm_num)
    N _ (cost_nonneg hN)
    (fun E x hl _ => loss_fwd hN E x hl)
    (fun E y hl _ => fresh hN E hl _ (List.length_map _) (fun x => (x, y))
      (fun a x => capH x = capH a.2)
      (fun a _ => (cnt_cap_le id Function.injective_id (capH a.2)).trans
        (by decide +kernel))
      (fun _ h t => ⟨t, fun ⟨a, ha, eq⟩ => by
        rw [capX, capY, capOf_eq, capOf_eq] at eq
        exact (h ⟨a, ha, List.ofFn_injective eq⟩).elim⟩)) game []
  have h₀ : loss [] = 0 := by simp [loss, Timely]
  simp only [capped, budget, List.length_nil, Nat.zero_le, ↓reduceIte, h₀, zero_add,
    Nat.sub_zero] at h
  rw [pr_eq_ex]
  refine le_trans (ex_mono_may _ ?_) h
  intro a ha
  have hl : a.2.length ≤ N := by simpa using runs_length game hc (a := a.1) (E₁ := a.2) ha
  by_cases ht : Timely a.2 <;> simp [hl, loss, ht]

theorem prediction_40 :
    (2 ^ 40 : ℚ) * predictionCost (2 ^ 40) < 1 / 2 ^ 74 := by decide +kernel

end ZkLeanVM.Chain.Reduction
