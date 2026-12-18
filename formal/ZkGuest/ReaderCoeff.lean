module

public import ZkGuest.ReaderFinalQuery

@[expose] public section

/-! Monomial block k is the preceding block multiplied by coordinate k. This explains the verifier's reversal. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {point basis coeffs out : F} {n : ℕ}

theorem length_efs (m : Memory) (p : F) (k : ℕ) : (efs m p k).length = k := by simp [efs]

theorem split_dot {xs ys as bs : List EF} (h : xs.length = as.length) :
    Verifier.dotProduct (xs ++ ys) (as ++ bs) =
      Verifier.dotProduct xs as + Verifier.dotProduct ys bs := by
  rw [Air.dotProduct_append, List.take_left' h, List.drop_left' h]

theorem scaled (c : EF) : ∀ xs ys : List EF,
    Verifier.dotProduct (xs.map (· * c)) ys = Verifier.dotProduct xs ys * c
  | [], _ => by rw [List.map_nil, Air.dotProduct_nil_left, zero_mul]
  | _ :: _, [] => by rw [Air.dotProduct_nil_right, Air.dotProduct_nil_right, zero_mul]
  | x :: xs, y :: ys => by
    rw [List.map_cons, Air.dotProduct_cons, Air.dotProduct_cons, scaled c xs ys, add_mul,
      mul_right_comm x c y]

theorem monomial_block (h : Monomials m point basis (n + 1)) :
    efs m basis (2 ^ (n + 1)) = efs m basis (2 ^ n) ++
      (efs m basis (2 ^ n)).map (· * ef m (point + natToF (5 * n))) := by
  rw [pow_succ, mul_two, efs_add]
  refine congrArg (_ ++ ·) ?_
  rw [efs, efs, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  simp only [Function.comp_apply, add_assoc, ← natToF_add, ← Nat.left_distrib,
    Nat.add_comm (2 ^ n) j]
  exact h.2 n (by omega) j (List.mem_range.mp hj)

private theorem monomial_eval (h : Monomials m point basis n) :
    Verifier.dotProduct (efs m basis (2 ^ n)) (efs m coeffs (2 ^ n)) =
      evalMultilinearByCoeffs (efs m coeffs (2 ^ n)) (efs m point n).reverse := by
  induction n generalizing coeffs with
  | zero =>
    simp [efs, Verifier.dotProduct, sum_eq, natToF_zero, h.1, evalMultilinearByCoeffs]
  | succ n ih =>
    have small : Monomials m point basis n :=
      ⟨h.1, fun k hk => h.2 k (by omega)⟩
    rw [monomial_block h, efs_succ m point n, List.reverse_append, List.reverse_singleton,
      List.singleton_append, evalMultilinearByCoeffs, length_efs, pow_succ, mul_two,
      show (2 ^ n + 2 ^ n) / 2 = 2 ^ n by omega, efs_add m coeffs,
      List.take_left' (length_efs _ _ _), List.drop_left' (length_efs _ _ _),
      split_dot (by rw [length_efs, length_efs]), scaled, ih small, ih small]

theorem coeff_value (h : CoeffEval m n coeffs point out) :
    ef m out = evalMultilinearByCoeffs (efs m coeffs (2 ^ n)) (efs m point n).reverse := by
  obtain ⟨basis, monomials, val⟩ := h
  rw [val, dot_ext, monomial_eval monomials]

end ZkGuest.Reader
