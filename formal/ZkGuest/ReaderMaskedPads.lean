module

public import ZkGuest.ReaderMaskedPost
public import ZkGuest.MaskedLayer
public import ZkLeanVM.Pads

@[expose] public section

/-! The mask polynomial uses consecutive rows of degree plus one pads. Its cube sum uses the two endpoints of each row. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def pad (m : Memory) (a : F) (i : ℕ) := ef m (a + natToF (5 * i))

open MaskedLayer (atPad)

variable {m : Memory} {a p : F}

theorem mask_term (d first j : ℕ) (x : EF) :
    maskTerm (pad m a) first d j x =
      evalUnivariate (efs m (padRow (atPad a first) d j) (d + 1)) x := by
  rw [maskTerm_eq, ← dotProduct_powers x _ (d + 1) (by simp [efs]), Verifier.dotProduct,
    powers, efs, sum_eq, List.zipWith_map, List.zipWith_self]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  simp only [pad, padRow, atPad, Nat.mul_add, natToF_add, EF_pow_eq, add_assoc]
  rw [mul_comm]

theorem cube_sum (d first n : ℕ) (pos : 0 < n) :
    padEval (pad m a) (maskSum first n d) =
      2 ^ (n - 1) * cubeTotal m (atPad a first) d n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have cube := cubeSum_mask (pad m a) first d k 0 0
  simp only [zero_add, mul_zero] at cube
  rw [padEval_maskSum _ _ _ pos]
  change cubeSum (k + 1) (fun xs => ((xs.zipIdx 0).map fun t =>
    maskTerm (pad m a) first d t.2 t.1).sum) = _
  rw [cube, Nat.add_sub_cancel, cubeTotal]
  simp only [mask_term, evalUnivariate_zero, evalUnivariate_one, MaskedRounds.maskSumAt]

theorem reverse_point (m : Memory) (p : F) (n : ℕ) :
    (efs m p n).reverse = (List.range n).map (fun i => ef m (checkAt p n i)) := by
  unfold efs
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range, checkAt]

theorem point_sum (d first n : ℕ) :
    maskFn (pad m a) first d (efs m p n).reverse =
      atTotal m (atPad a first) p d n := by
  rw [maskFn, reverse_point, zipIdx_map_range]
  simp only [atTotal, totals, mask_term]

end ZkGuest.Reader.Masked
