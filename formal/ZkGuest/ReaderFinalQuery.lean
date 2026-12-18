module

public import ZkGuest.ReaderStartOpening
public import ZkLeanVM.Whir.Sums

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

private theorem checks (xs : List SparseStatement) (cs : List EF)
    (ok : ∀ s ∈ xs, (s.values.all fun v => v.2 == evalUnivariate cs (s.point.headD 0)) = true) :
    finalChecks cs xs = pure PUnit.unit := by
  unfold finalChecks
  induction xs with
  | nil => rw [List.forIn_nil]
  | cons x xs ih =>
    rw [List.forIn_cons]
    simp only [ok _ List.mem_cons_self, show (require true : VerifierM Id Unit) = pure () from rfl, pure_bind]
    exact ih fun y hy => ok y (List.mem_cons_of_mem _ hy)

theorem final_queries (h : Finals.Spec m 3 4 0 fp) (start : cell m (fp + 2) = 0)
    (count : cell m (fp + 9) = 9) :
    finalChecks (efs m (cell m (fp + 3)) 8)
      (answers m (cell m (fp + 5)) (cell m (fp + 4)) 3 9) = pure PUnit.unit := by
  obtain ⟨k, endAt, facts⟩ := h
  rw [count, start, zero_add] at endAt
  have total : 9 ≤ k := le_of_natToF (by decide) endAt.symm
  apply checks
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  obtain ⟨nf, v, lo, hi, _, eval, copy⟩ :=
    facts j (lt_of_lt_of_le (List.mem_range.mp hj) total)
  obtain rfl : nf = 3 := by omega
  rw [start, zero_add] at eval copy
  have eq := copy.trans (uni_value eval)
  change (ef m (cell m (fp + 4) + natToF (5 * j)) ==
    evalUnivariate (efs m (cell m (fp + 3)) 8) (EF.ofBase (cell m (cell m (fp + 5) + natToF j)))
    && true) = true
  rw [Bool.and_true, beq_iff_eq, natToF_mul]
  exact eq

end ZkGuest.Reader
