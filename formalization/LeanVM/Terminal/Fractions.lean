module

public import LeanVM.Terminal.Grouped
public import LeanVM.Logup.Cells

@[expose] public section

/-!
# Fractions by groups

The terminal proof sums its fractions by groups of at most 8, with no division: a group's
fractions are added as one fraction `N / D` (`combineFractions`), the proof commits to a helper
`H`, checks `H D = 1` on every row and sums `H N`. If `H D = 1` then no denominator of the group
is zero and `H N` is the sum of the group's fractions (`group_sound`).
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Verifier

theorem combineFractions_foldl (fractions : List (EF × EF)) : ∀ acc : EF × EF,
    (fractions.foldl (fun acc f => (acc.1 * f.2 + f.1 * acc.2, acc.2 * f.2)) acc).2
        = acc.2 * (fractions.map (·.2)).prod
      ∧ ((∀ f ∈ fractions, f.2 ≠ 0) → acc.2 ≠ 0 →
        (fractions.foldl (fun acc f => (acc.1 * f.2 + f.1 * acc.2, acc.2 * f.2)) acc).1
          = (acc.1 * acc.2⁻¹ + (fractions.map fun f => f.1 * f.2⁻¹).sum)
            * (acc.2 * (fractions.map (·.2)).prod)) := by
  induction fractions with
  | nil => intro acc; exact ⟨by simp, fun _ h => by simp [h]⟩
  | cons f rest ih =>
    intro acc
    obtain ⟨hden, hnum⟩ := ih (acc.1 * f.2 + f.1 * acc.2, acc.2 * f.2)
    refine ⟨by rw [List.foldl_cons, hden]; simp [mul_assoc], fun hne hacc => ?_⟩
    have hf : f.2 ≠ 0 := hne f List.mem_cons_self
    rw [List.foldl_cons, hnum (fun g hg => hne g (List.mem_cons_of_mem _ hg)) (mul_ne_zero hacc hf)]
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    field_simp
    ring

/-- The denominator of a group is the product of its denominators. -/
theorem combineFractions_den (fractions : List (EF × EF)) :
    (combineFractions fractions).2 = (fractions.map (·.2)).prod := by
  rw [combineFractions, (combineFractions_foldl fractions (0, 1)).1, one_mul]

/-- **A group's helper.** If the helper times the group's denominator is one, no denominator of
the group is zero, and the helper times the group's numerator is the sum of its fractions. -/
theorem group_sound {fractions : List (EF × EF)} {helper : EF}
    (h : helper * (combineFractions fractions).2 - 1 = 0) :
    (∀ f ∈ fractions, f.2 ≠ 0)
      ∧ helper * (combineFractions fractions).1 = (fractions.map fun f => f.1 * f.2⁻¹).sum := by
  have hone : helper * (fractions.map (·.2)).prod = 1 := by
    rw [← combineFractions_den]
    exact sub_eq_zero.mp h
  have hprod : (fractions.map (·.2)).prod ≠ 0 := fun h0 => by simp [h0] at hone
  have hne : ∀ f ∈ fractions, f.2 ≠ 0 := fun f hf h0 =>
    hprod (List.prod_eq_zero (List.mem_map.mpr ⟨f, hf, h0⟩))
  refine ⟨hne, ?_⟩
  rw [combineFractions, (combineFractions_foldl fractions (0, 1)).2 hne one_ne_zero]
  simp only [zero_mul, zero_add, one_mul]
  rw [mul_comm, mul_assoc, mul_comm _ helper, hone, mul_one]

end LeanVM.Terminal
