module

public import ZkGuest.ReaderMaskedRevealDots

@[expose] public section

/-! The guest weights each group once with the product of all later mask scales. Relate this suffix product to scaling the accumulated covectors after every round. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches RevealSums

variable {m : Memory} {fp : F} {i : ℕ}

def multiplier (m : Memory) (fp : F) (i : ℕ) :=
  EF.ofBase (normalizer i) * suffix m fp i

theorem multiplier_prev (post : Suffix.Post m fp) (hi : i < 4) :
    multiplier m fp i = maskScale m fp (i + 1) * multiplier m fp (i + 1) := by
  have four : SaltedBatches.width (i + 1) = 4 := by interval_cases i <;> rfl
  have inv : ((EF.ofBase 2) ^ 4)⁻¹ = EF.ofBase 1997537281 := by
    apply inv_eq_of_mul_eq_one_right
    change ofBaseHom 2 ^ 4 * ofBaseHom 1997537281 = 1
    rw [← map_pow, ← map_mul, show (2 : F) ^ 4 * 1997537281 = 1 by decide +kernel, map_one]
  have norm : normalizer i = 1997537281 * normalizer (i + 1) := by
    interval_cases i <;> decide +kernel
  have base : EF.ofBase (normalizer i) = EF.ofBase 1997537281 * EF.ofBase (normalizer (i + 1)) :=
    (congrArg ofBaseHom norm).trans (map_mul ofBaseHom _ _)
  rw [multiplier, multiplier, post.2.2 _ hi, maskScale, four, EF_inv_eq, EF_pow_eq, inv, base,
    show ef m (slot m fp (147 + i)) = epsilon m fp (i + 1) by
      rw [epsilon, show 146 + (i + 1) = 147 + i by omega]]
  ac_rfl

theorem group_value (post : RevealSums.Post m fp) (hi : i < 5) :
    running m fp (i + 1) = running m fp i + multiplier m fp i * group m fp i := by
  obtain ⟨suffix, a, b, c, d, e, _⟩ := post
  interval_cases i
  exacts [a suffix.1, b suffix.1, c suffix.1, d suffix.1, e suffix.1]

theorem accumulated (post : RevealSums.Post m fp) (hi : i < 5) :
    running m fp (i + 1) = maskedTotal m fp (i + 1) * multiplier m fp i := by
  induction i with
  | zero =>
    rw [group_value post hi, maskedTotal, maskedTotal, running, zero_mul, zero_add, zero_add, mul_comm]
  | succ i ih =>
    rw [group_value post hi, ih (by omega), maskedTotal.eq_2 _ _ (i + 1), multiplier_prev post.1 (by omega : i < 4)]
    ring

def residual (m : Memory) (fp : F) := ef m (slot m fp 1313)

theorem Saved.residual_eq (p : Saved m fp) {r : Relation} (dir : Reveals.Directory m fp)
    (post : RevealSums.Post m fp) (empty : r.masks = []) :
    ((members m fp Reveals.plan).zip (p.finalState r).2.1.masks).foldl
      (fun q x => q - Verifier.dotProduct x.1 x.2)
      (blindClaim m fp + blindScalar m fp * (p.finalState r).2.1.target) = residual m fp := by
  have last := accumulated post (by decide : 4 < 5)
  rw [multiplier, post.1.2.1, show normalizer 4 = 1 from rfl, ofBase_one, one_mul, mul_one] at last
  have h : blindClaim m fp + blindScalar m fp * (p.finalState r).2.1.target =
      running m fp 5 + residual m fp := post.2.2.2.2.2.2
  rw [subtract_dots, h, p.dots dir empty, ← last, add_sub_cancel_left]

end ZkGuest.Reader.Masked
