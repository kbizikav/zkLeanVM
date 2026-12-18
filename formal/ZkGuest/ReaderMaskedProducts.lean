module

public import ZkGuest.ReaderMaskedOrder
public import ZkGuest.ReaderWhirBatch

@[expose] public section

/-! A segment contributes a dot product and advances its power cursor by the length of its values. The two accumulators may be read at any scale. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp p q r : F} {c w u v x y : EF} {ks : List ℕ} {xs ys : List EF}

def Segment (m : Memory) (t : EF) (p q : F) (c w u v : EF) (xs : List EF) :=
  q = p + natToF (5 * xs.length) ∧
  u - t * v = c - t * w + Verifier.dotProduct (efs m p xs.length) xs

theorem Segment.append {t : EF} (h : Segment m t p q c w u v xs) (j : Segment m t q r u v x y ys) :
    Segment m t p r c w x y (xs ++ ys) := by
  obtain ⟨rfl, first⟩ := h
  obtain ⟨rfl, second⟩ := j
  rw [Segment, List.length_append, Nat.mul_add, natToF_add, add_assoc, efs_add,
    Air.dotProduct_append, List.take_left' (length_efs _ _ _), List.drop_left' (length_efs _ _ _),
    second, first, add_assoc]
  exact ⟨rfl, rfl⟩

theorem products_segment {ps : List F} (h : MaskedStart.Products m fp p c w ks ps q u v) (t : EF) :
    Segment m t p q c w u v (ks.map (wired m fp t)) := by
  induction h with
  | nil =>
    simp [Segment, natToF_zero, Air.dotProduct_nil_right]
  | @step p q k a b c w u v ks ps last x y left add right sum next tail ih =>
    have head : Segment m t p q c w u v [wired m fp t k] := by
      refine ⟨next, ?_⟩
      rw [List.length_singleton, first_ef _ _ 0, Air.dotProduct_cons,
        Air.dotProduct_nil_right, wired, add, sum, left, right]
      ring
    exact head.append ih

theorem airs_eq (t : EF) (i : ℕ) (v : F) (n : ℕ) :
    airs m fp t i v n = (List.range n).map (fun j =>
      ef m (v + natToF (5 * j)) - t * lineScale m fp * pad m (cell m (fp + 123)) (i + j)) := by
  simp only [airs, values, efs, zipIdx_map_range, List.map_map, Function.comp_def, sem]
  refine List.map_congr_left fun j _ => ?_
  change padEval (scale m fp t) (value _ _ _) = _
  simp only [padEval, value, scale, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem dot_airs (t : EF) (p v : F) (i n : ℕ) :
    Verifier.dotProduct (efs m p n) (airs m fp t i v n) =
      dotSum m false v p n - t * lineScale m fp *
        dotSum m false (MaskedLayer.atPad (cell m (fp + 123)) i) p n := by
  rw [airs_eq, dot_ext, dot_ext, dot_sub]
  congr 1
  simp only [Verifier.dotProduct, sum_eq, efs, List.zipWith_map, List.zipWith_self,
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun j _ => ?_
  simp only [pad_at]
  ring

end ZkGuest.Reader.Masked
