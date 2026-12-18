module

public import ZkGuest.ReaderConcat
public import ZkLeanVM.Whir.Uni

@[expose] public section

/-! Weights for the commitment answer and query statements are equality polynomials at the iterated squares. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a p v q : F} {n : ℕ}

def terms (ch : List EF) (ss : List SparseStatement) :=
  ss.flatMap fun s => s.values.map fun x => weightAt s x.1 ch

theorem terms_append (ch : List EF) (xs ys : List SparseStatement) :
    terms ch (xs ++ ys) = terms ch xs ++ terms ch ys := List.flatMap_append

theorem weights_eq (ch ws : List EF) (ss : List SparseStatement) :
    roundWeights ch ws ss = Verifier.dotProduct (terms ch ss) ws := rfl

theorem expanded (x : EF) (k : ℕ) :
    expandFromUnivariate x k = (List.range k).map fun i => x ^ 2 ^ i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Whir.expand_succ, ih, List.range_succ, List.map_append, List.map_singleton]

def factor (x : EF) (n : ℕ) (ch : List EF) := eqPoly (expandFromUnivariate x n) ch

theorem factor_at (n : ℕ) (x y : EF) (ch : List EF) (len : ch.length = n) :
    weightAt ⟨n, expandFromUnivariate x n, [(0, y)], false⟩ 0 ch = factor x n ch := by
  simp only [weightAt, Whir.length_expand, len, Nat.sub_self, Bool.false_eq_true,
    ↓reduceIte, List.drop_zero, show eqAtIndex ch 0 0 = 1 from rfl, one_mul, factor]

theorem extension_factor (small : n < P) (h : Weight m (natToF n) a p v) :
    ef m v = factor (ef m a) n (efs m p n) := by
  obtain ⟨k, sq, eq, limit, powers, out⟩ := h
  obtain rfl : n = k := natToF_inj small (by unfold P; omega) eq
  rw [out, eq_prod, factor, expanded]
  exact congrArg (eqPoly · (efs m p n))
    (List.map_congr_left fun i hi => powers i (List.mem_range.mp hi))

theorem base_factor (small : n < P) (h : WeightB m (natToF n) a p v) :
    ef m v = factor (EF.ofBase a) n (efs m p n) := by
  obtain ⟨k, sq, eq, limit, powers, out⟩ := h
  obtain rfl : n = k := natToF_inj small (by unfold P; omega) eq
  rw [out, eq_prod_mapped, factor, expanded]
  refine congrArg (eqPoly · (efs m p n)) (List.map_congr_left fun i hi => ?_)
  simp only [extA, ↓reduceIte, powers i (List.mem_range.mp hi)]
  exact map_pow ofBaseHom _ _

theorem commitment_terms {r pt ev : F} (small : n < P) (h : Weight m (natToF n) pt p v) :
    terms (efs m p n) (parsedAt m n r pt ev).oodsConstraints = efs m v 1 := by
  have singleton (a : F) : efs m a 1 = [ef m a] := by simp [efs, natToF_zero]
  rw [parsedAt, WhirCommitment.oodsConstraints, singleton, singleton, singleton]
  simp only [terms, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap_singleton,
    List.map_singleton, factor_at _ _ _ _ (length_efs m p n), extension_factor small h]

theorem answer_terms {folds : F} {nq : ℕ} (small : n < P)
    (h : ∀ j < nq, WeightB m (natToF n) (cell m (q + natToF j)) p (v + 5 * natToF j)) :
    terms (efs m p n) (answers m q folds n nq) = efs m v nq := by
  simp only [terms, answers, List.flatMap_map, queryStatement, List.map_singleton, flat_singletons,
    factor_at _ _ _ _ (length_efs m p n)]
  refine List.map_congr_left fun j hj => ?_
  rw [natToF_mul, show natToF 5 = 5 from rfl]
  exact (base_factor small (h j (List.mem_range.mp hj))).symm

end ZkGuest.Reader
