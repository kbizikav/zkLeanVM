module

public import ZkEvm.DotField
public import ZkEvm.Fold
public import ZkLeanVM.Layout
public import ZkLeanVM.Logup.Cells

@[expose] public section

/-!
# Equality weights and the multilinear extension of a base-field leaf

The four-coordinate table follows the verifier's `evalEq` order. The five-coordinate variant
splits on the first coordinate and reuses the same suffix order in each half. This identifies
the field dot product with the verifier's `evalMultilinearByEvals`.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

private theorem pairW_packed (p b : EF) :
    pairW (packed p) (packed b) = [packed (b * (1 - p)), packed (b * p)] := by
  rw [pairW, mulW_packed, subW_packed, mul_sub, mul_one]

theorem dim4W_packed (a b c d : EF) :
    dim4W (packed a) (packed b) (packed c) (packed d) = (evalEq [a, b, c, d]).map packed := by
  have one : (26959946667150639794667015087019630673637144422540572481103610249216#256 : Word) =
      packed 1 := by rfl
  rw [dim4W, one, mulW_packed, subW_packed, subW_packed, subW_packed, subW_packed,
    show 1 - a - (b - a * b) = (1 - a) * (1 - b) by ring,
    show b - a * b = (1 - a) * b by ring,
    show a - a * b = a * (1 - b) by ring]
  simp only [evalEq, List.foldl_cons, List.foldl_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, one_mul, pairW_packed, List.map_cons, List.map_nil]

def eqWeight (q : List EF) (i : ℕ) : EF := (evalEq q).getD i 0

theorem dim4_weight (a b c d : EF) (i : ℕ) :
    (dim4W (packed a) (packed b) (packed c) (packed d)).getD i 0 =
      packed (eqWeight [a, b, c, d] i) := by
  rw [dim4W_packed]
  exact List.getD_map _ (0 : EF) packed

private theorem scalar_dot (v : List EF) (f : ℕ → EF) :
    (∑ i ∈ Finset.range v.length, f i * v.getD i 0) =
      Verifier.dotProduct v ((List.range v.length).map f) := by
  induction v generalizing f with
  | nil => simp [Verifier.dotProduct, sum_eq]
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.range_succ_eq_map, List.map_cons,
      List.map_map, List.getD_cons_zero]
    simp only [List.getD_cons_succ]
    rw [ih (fun i => f (i + 1)), add_comm, mul_comm]
    simp only [Verifier.dotProduct, sum_eq, List.zipWith_cons_cons, List.sum_cons]
    rfl

def rowValues (cd : Array UInt8) (p n : ℕ) : List EF :=
  (List.range n).map fun i => EF.ofBase (u32be cd (p + 4 * i) : F)

theorem baseDot_eq (cd : Array UInt8) (p : ℕ) (q : List EF) :
    baseDot cd p (eqWeight q) (2 ^ q.length) =
      evalMultilinearByEvals (rowValues cd p (2 ^ q.length)) q := by
  rw [rowValues, ← dotProduct_evalEq q _ (by simp), ← Logup.length_evalEq q]
  exact scalar_dot _ (fun i => EF.ofBase (u32be cd (p + 4 * i) : F))

private def expandEq (v : List EF) (p : EF) := v.flatMap fun x => [x * (1 - p), x * p]

private theorem expandEq_scale (v : List EF) (p t : EF) :
    expandEq (v.map (· * t)) p = (expandEq v p).map (· * t) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    simp only [expandEq, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons] at ih ⊢
    rw [ih, mul_right_comm x t, mul_right_comm x t]

private theorem expandEq_fold (q : List EF) (v : List EF) (t : EF) :
    q.foldl expandEq (v.map (· * t)) = (q.foldl expandEq v).map (· * t) := by
  induction q generalizing v with
  | nil => rfl
  | cons p q ih => rw [List.foldl_cons, List.foldl_cons, expandEq_scale, ih]

private theorem expandEq_append (q : List EF) (v w : List EF) :
    q.foldl expandEq (v ++ w) = q.foldl expandEq v ++ q.foldl expandEq w := by
  induction q generalizing v w with
  | nil => rfl
  | cons p q ih =>
    simp only [List.foldl_cons, expandEq, List.flatMap_append]
    exact ih _ _

private theorem evalEq_cons (p : EF) (q : List EF) :
    evalEq (p :: q) = (evalEq q).map (· * (1 - p)) ++ (evalEq q).map (· * p) := by
  change q.foldl expandEq (([1] : List EF).map (· * (1 - p)) ++ [1].map (· * p)) = _
  rw [expandEq_append, expandEq_fold, expandEq_fold]
  rfl

private theorem getD_scale (v : List EF) (a : EF) (i : ℕ) :
    (v.map (· * a)).getD i 0 = v.getD i 0 * a := by
  simpa only [zero_mul] using List.getD_map v 0 (n := i) (· * a)

/-- In the five-coordinate path the first coordinate selects a half, while the suffix
orders weights within that half. -/
theorem eqWeight_cons (p : EF) (q : List EF) (i : ℕ) :
    eqWeight (p :: q) i = if i < 2 ^ q.length then eqWeight q i - eqWeight q i * p
      else eqWeight q (i - 2 ^ q.length) * p := by
  unfold eqWeight
  rw [evalEq_cons]
  split
  · rename_i hi
    rw [List.getD_append _ _ _ _ (by rw [List.length_map, Logup.length_evalEq]; exact hi),
      getD_scale, mul_sub, mul_one]
  · rename_i hi
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, Logup.length_evalEq]; omega),
      List.length_map, Logup.length_evalEq, getD_scale]

variable {m : Machine} {R : Array UInt8 → Prop} {env : Env}

/-- The two optimized base-field branches evaluate the row's multilinear extension at
the point used for the weights. -/
theorem fun_foldLeaf_base_mle {q : List EF} {row len off point ptr : Word}
    {Q : List Word → Machine → Prop} (hq : q.length = 4 ∨ q.length = 5)
    (ht : BaseTable m ptr (fun i => packed (eqWeight q i)) (2 ^ q.length / 8))
    (hs : rowOk env.calldata (row.toNat + off.toNat) (2 ^ q.length))
    (hspan : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat ≤ len.toNat → 4 * 2 ^ q.length ≤ len.toNat - off.toNat →
      Q [packed (evalMultilinearByEvals (rowValues env.calldata (row.toNat + off.toNat)
        (2 ^ q.length)) q)] m) :
    SCall R env fun_foldLeaf_40637
      [row, len, off, BitVec.ofNat 256 (2 ^ q.length), point, ptr] m Q := by
  rw [← baseDot_eq] at h
  rcases hq with hq | hq
  · rw [hq] at ht hs h ⊢
    exact fun_foldLeaf_base16_packed ht hs hspan h
  · rw [hq] at ht hs h ⊢
    exact fun_foldLeaf_base32_packed ht hs hspan h

end ZkEvm
