module

public import LeanVM.Fs.States

@[expose] public section

/-!
# Means over coins

The mean over a tree of coins (`Ex`) is linear, and two independent trees of coins can be
averaged in either order (`ex_comm`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α β ι : Type}

theorem ex_sub (c : Coins α) (f g : α → ℚ) : Ex c (fun a => f a - g a) = Ex c f - Ex c g := by
  have h := ex_add c (fun a => f a - g a) g
  simp only [sub_add_cancel] at h
  linarith

theorem abs_ex_sub_le (c : Coins α) {f g b : α → ℚ} (h : ∀ a, |f a - g a| ≤ b a) :
    |Ex c f - Ex c g| ≤ Ex c b := by
  rw [← ex_sub, abs_le]
  have hneg : Ex c (fun a => 0 - b a) = 0 - Ex c b := by rw [ex_sub, ex_const]
  refine ⟨?_, ex_mono c fun a => (abs_le.mp (h a)).2⟩
  have := ex_mono c (f := fun a => 0 - b a) (g := fun a => f a - g a)
    fun a => by linarith [(abs_le.mp (h a)).1]
  linarith

theorem ex_unit (c : Coins α) {f : α → ℚ} (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ Ex c f ∧ Ex c f ≤ 1 :=
  ⟨ex_nonneg c fun a => (h a).1, ex_le_const c fun a => (h a).2⟩

theorem ex_div_const (c : Coins α) (f : α → ℚ) (r : ℚ) : Ex c (fun a => f a / r) = Ex c f / r := by
  induction c with
  | pure a => rw [ex_pure, ex_pure]
  | query n k ih =>
    rw [ex_query, ex_query, Finset.sum_congr rfl fun i _ => ih i]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    ring

theorem ex_sum (c : Coins α) (s : Finset ι) (f : ι → α → ℚ) :
    Ex c (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, Ex c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ex_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [ex_add, ih]

/-- **Independent coins average in either order.** -/
theorem ex_comm (c : Coins α) (d : Coins β) (g : α → β → ℚ) :
    Ex c (fun a => Ex d (g a)) = Ex d (fun b => Ex c (fun a => g a b)) := by
  induction c with
  | pure a => simp only [ex_pure]
  | query n k ih =>
    simp only [ex_query]
    rw [ex_div_const, ex_sum]
    simp only [ih]

theorem ex_indicator_unit (c : Coins α) (p : α → Prop) [DecidablePred p] :
    0 ≤ Ex c (fun a => if p a then (1 : ℚ) else 0) ∧ Ex c (fun a => if p a then (1 : ℚ) else 0) ≤ 1 :=
  ex_unit c fun a => by split <;> norm_num

open Classical in
/-- One where `p` holds, zero elsewhere. -/
noncomputable def ind (p : Prop) : ℚ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num

theorem ind_of {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [ite_eq_left h]

theorem ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [ite_eq_right h]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_of hp, ind_of (h hp)]
  · rw [ind_of_not hp]; exact ind_nonneg q

theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p
  · rw [ind_of (Or.inl hp), ind_of hp]; linarith [ind_nonneg q]
  · by_cases hq : q
    · rw [ind_of (Or.inr hq), ind_of hq]; linarith [ind_nonneg p]
    · rw [ind_of_not (by tauto), ind_of_not hp, ind_of_not hq]; norm_num

theorem ind_mem_cons {β : Type} (z a : β) (l : List β) : ind (z ∈ a :: l) ≤ ind (z = a) + ind (z ∈ l) := by
  rw [show (z ∈ a :: l) = (z = a ∨ z ∈ l) from propext List.mem_cons]
  exact ind_or_le _ _

end LeanVM.Hiding
