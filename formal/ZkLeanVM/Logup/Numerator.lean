module

public import Mathlib

@[expose] public section

/-!
# LogUp's numerator

A bus is a family of fractions `num i / (c - a i)`: `a i` the fingerprint of tuple `i`, `num i`
its multiplicity (positive for a push, negative for a pull), `c` the verifier's challenge. It is
balanced when, for every value `v`, the multiplicities of the tuples with fingerprint `v` add up
to zero.

The plain verifier checks that the fractions add up to zero, and that no denominator is zero. The
zero-knowledge verifier cannot see the denominators: it checks the numerator over the common
denominator instead (`top_numerator`, `leanvm/crates/sub_protocols/src/quotient_gkr/mod.rs`),

  `Σ_i num i · Π_{j ≠ i} (c - a j) = 0`,

with no condition on the denominators. This file shows that this is enough: as a polynomial in
`c`, the numerator is zero exactly when the bus is balanced (`numerator_eq_zero_iff`), and it has
degree below the number of fractions, so an unbalanced bus passes the check for fewer challenges
than there are fractions (`card_passing_challenges_le`), whether or not a denominator vanishes.
-/

open Polynomial Finset

namespace ZkLeanVM.Logup

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The numerator of `Σ_i num i / (X - a i)` over the common denominator `Π_j (X - a j)`. -/
noncomputable def numerator (num a : ι → F) : F[X] :=
  ∑ i, C (num i) * ∏ j ∈ univ.erase i, (X - C (a j))

/-- At a challenge `c`, the numerator is what the verifier computes from the fractions. -/
theorem eval_numerator (num a : ι → F) (c : F) :
    (numerator num a).eval c = ∑ i, num i * ∏ j ∈ univ.erase i, (c - a j) := by
  simp [numerator, eval_finsetSum, eval_prod]

/-- The numerator's degree is below the number of fractions. -/
theorem natDegree_numerator_le (num a : ι → F) :
    (numerator num a).natDegree ≤ Fintype.card ι - 1 := by
  unfold numerator
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine le_of_eq ?_
  simp [card_erase_of_mem, Finset.card_univ]

/-- The numerator times the product over the distinct fingerprints is the common denominator
times the numerator of the fractions grouped by fingerprint. -/
theorem numerator_mul [DecidableEq F] (num a : ι → F) :
    numerator num a * ∏ v ∈ univ.image a, (X - C v)
      = (∏ j, (X - C (a j)))
        * ∑ v ∈ univ.image a, C (∑ i with a i = v, num i)
            * ∏ w ∈ (univ.image a).erase v, (X - C w) := by
  have hterm : ∀ i, (∏ j ∈ univ.erase i, (X - C (a j))) * ∏ v ∈ univ.image a, (X - C v)
      = (∏ j, (X - C (a j))) * ∏ w ∈ (univ.image a).erase (a i), (X - C w) := by
    intro i
    have h1 : (X - C (a i)) * ∏ w ∈ (univ.image a).erase (a i), (X - C w)
        = ∏ v ∈ univ.image a, (X - C v) :=
      Finset.mul_prod_erase (univ.image a) (fun v => X - C v)
        (Finset.mem_image_of_mem a (Finset.mem_univ i))
    have h2 : (X - C (a i)) * ∏ j ∈ univ.erase i, (X - C (a j)) = ∏ j, (X - C (a j)) :=
      Finset.mul_prod_erase univ (fun j => X - C (a j)) (Finset.mem_univ i)
    rw [← h1, ← h2]
    ring
  calc numerator num a * ∏ v ∈ univ.image a, (X - C v)
      = ∑ i, C (num i)
          * ((∏ j, (X - C (a j))) * ∏ w ∈ (univ.image a).erase (a i), (X - C w)) := by
        rw [numerator, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, hterm]
    _ = ∑ v ∈ univ.image a, ∑ i with a i = v, C (num i)
          * ((∏ j, (X - C (a j))) * ∏ w ∈ (univ.image a).erase (a i), (X - C w)) := by
        rw [Finset.sum_fiberwise_of_maps_to
          (fun i _ => Finset.mem_image_of_mem a (Finset.mem_univ i))]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
        ring

/-- **The numerator is the zero polynomial exactly when the bus is balanced.** -/
theorem numerator_eq_zero_iff [DecidableEq F] (num a : ι → F) :
    numerator num a = 0 ↔ ∀ v, ∑ i with a i = v, num i = 0 := by
  have hV : (∏ v ∈ univ.image a, (X - C v) : F[X]) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => X_sub_C_ne_zero v
  have hD : (∏ j, (X - C (a j)) : F[X]) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _
  have key := numerator_mul num a
  constructor
  · intro h v
    by_cases hv : v ∈ univ.image a
    · rw [h, zero_mul] at key
      have hQ := (mul_eq_zero.mp key.symm).resolve_left hD
      have hEval := congrArg (eval v) hQ
      rw [eval_finsetSum, eval_zero, Finset.sum_eq_single_of_mem v hv] at hEval
      · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at hEval
        rcases mul_eq_zero.mp hEval with h0 | h0
        · exact h0
        · exact absurd h0 (Finset.prod_ne_zero_iff.mpr fun w hw =>
            sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm)
      · intro w _ hwv
        simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        exact mul_eq_zero_of_right _
          (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwv.symm, hv⟩) (sub_self v))
    · exact Finset.sum_eq_zero fun i hi =>
        absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩) hv
  · intro h
    have hQ : (∑ v ∈ univ.image a, C (∑ i with a i = v, num i)
        * ∏ w ∈ (univ.image a).erase v, (X - C w) : F[X]) = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [h v, C_0, zero_mul]
    rw [hQ, mul_zero] at key
    exact (mul_eq_zero.mp key).resolve_right hV

/-- **An unbalanced bus passes the numerator check for fewer challenges than it has fractions**,
with no condition on the denominators `c - a i`. -/
theorem card_passing_challenges_le [DecidableEq F] [Fintype F] (num a : ι → F)
    (unbalanced : ¬ ∀ v, ∑ i with a i = v, num i = 0) :
    #{c : F | ∑ i, num i * ∏ j ∈ univ.erase i, (c - a j) = 0} ≤ Fintype.card ι - 1 := by
  have hne : numerator num a ≠ 0 := fun h0 => unbalanced ((numerator_eq_zero_iff num a).mp h0)
  calc #{c : F | ∑ i, num i * ∏ j ∈ univ.erase i, (c - a j) = 0}
      ≤ #(numerator num a).roots.toFinset := Finset.card_le_card fun c hc => by
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_numerator]
        exact (Finset.mem_filter.mp hc).2
    _ ≤ Multiset.card (numerator num a).roots := Multiset.toFinset_card_le _
    _ ≤ (numerator num a).natDegree := card_roots' _
    _ ≤ Fintype.card ι - 1 := natDegree_numerator_le num a

end ZkLeanVM.Logup
