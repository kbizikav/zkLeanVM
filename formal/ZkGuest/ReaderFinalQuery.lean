module

public import ZkLeanVM.Whir.Sums
public import ZkGuest.Open
public import ZkLeanVM.Whir.Sound
public import ZkGuest.Stir
public import ZkGuest.Sumloop
public import ZkGuest.ChallengeRun
public import ZkGuest.ReaderWhirStart
public import ZkGuest.Merkle
public import ZkGuest.Replay
public import ZkGuest.ClaimReduction

@[expose] public section

/-! The last nine queried folds agree with the univariate evaluations of the eight transmitted coefficients. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp a base coeffs val : F} {n : ℕ}

theorem base_powers (h : BasePowers m a base n) :
    (cells m base n).map EF.ofBase = powers (EF.ofBase a) n := by
  have value (i : ℕ) (hi : i < n) : cell m (base + natToF i) = a ^ i := by
    induction i with
    | zero => rw [natToF_zero, add_zero, h.1, pow_zero]
    | succ i ih => rw [h.2 i hi, ih (by omega), pow_succ]
  rw [cells, List.map_map, powers]
  refine List.map_congr_left fun i hi => ?_
  rw [Function.comp_apply, value _ (List.mem_range.mp hi), EF_pow_eq]
  exact map_pow ofBaseHom _ _

theorem uni_value (h : UniEval m n coeffs a val) :
    ef m val = evalUnivariate (efs m coeffs (2 ^ n)) (EF.ofBase a) := by
  obtain ⟨base, hp, value⟩ := h
  rw [value, base_dot, base_powers hp, Whir.dotProduct_comm, dotProduct_powers _ _ _ (by simp [efs])]

end ZkGuest.Reader
