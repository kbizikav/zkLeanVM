module

public import LeanVM.Whir.Sums
public import Guest.Open
public import LeanVM.Whir.Sound
public import Guest.Stir
public import Guest.Sumloop
public import Guest.ChallengeRun
public import Guest.ReaderWhirStart
public import Guest.Merkle
public import Guest.Replay
public import Guest.ClaimReduction

@[expose] public section

/-! The last nine queried folds agree with the univariate evaluations of the eight transmitted coefficients. -/

namespace Guest.Reader

open LeanVMStatement LeanVMStatement.Verifier LeanVM LeanVM.Guest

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

end Guest.Reader
