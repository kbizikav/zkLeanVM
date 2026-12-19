module

public import ZkGuest.Resume
public import ZkGuest.Merkle

@[expose] public section

/-! The verifier visits a leaf's eight-cell chunks from the right, starting from its length. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a digest : F} {n : ℕ}

private theorem chunks_prepend {xs : List F} (hx : xs.length = 8) (ys : List F) :
    chunks8 (xs ++ ys) = xs :: chunks8 ys := by
  cases ys with
  | nil =>
    have hn : xs.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by rintro rfl; contradiction)
    rw [List.append_nil, chunks8, dite_eq_left (show xs.length ≤ rate from hx.le), hn, chunks8]
    rfl
  | cons y ys =>
    rw [chunks8, dite_eq_right (by simp [hx, rate]), rate, List.take_left' hx, List.drop_left' hx]

theorem cells_chunks (m : Memory) (a : F) (n : ℕ) :
    chunks8 (cells m a (8 * n)) = siblings m a n := by
  induction n generalizing a with
  | zero => rw [Nat.mul_zero, show cells m a 0 = [] from rfl, chunks8]; rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (8 * n), cells_add, chunks_prepend (length_cells _ _ _), ih]
    simp only [siblings, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
      natToF_zero, add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.mul_succ, natToF_add]
    rw [add_comm (natToF (8 * i)) (natToF 8), add_assoc]

theorem leaf_chunks (m : Memory) (a : F) (n : ℕ) :
    (siblings m a n).reverse.flatten = chunksRev m a n n := by
  unfold chunksRev
  refine congrArg List.flatten ?_
  apply List.ext_getElem
  · simp [siblings]
  · intro i hi hi'
    simp only [List.getElem_reverse, siblings, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range]

private def absorbChunk (full chunk : List F) := Poseidon.permute (full.take capacity ++ chunk)

private theorem leaf_fold (k : ℕ) (xs : List (List F)) (len : xs.length = k + 1)
    (width : ∀ x ∈ xs, x.length = 8) (s : List F) :
    (xs.foldl absorbChunk s).drop capacity =
      sliceHash Poseidon.permute k (s.take capacity) xs.flatten := by
  induction k generalizing xs s with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
    rw [List.foldl_cons, List.foldl_nil, List.flatten_singleton, sliceHash,
      List.take_of_length_le (Chain.Permutation.length _).le]
    rfl
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have h := width x (by simp)
      rw [List.foldl_cons, ih xs (Nat.succ.inj len) (fun y hy => width y (List.mem_cons_of_mem _ hy)),
        sliceHash, List.flatten_cons, List.take_left' h, List.drop_left' h]
      rfl

theorem leaf_hash (positive : 0 < n)
    (h : Leaf Poseidon.permute m n (natToF (8 * n) :: List.replicate 7 0) a digest) :
    spongeHash (m := Id) Poseidon.permute (chunks8 (cells m a (8 * n))).reverse =
      pure (cells m digest 8) := by
  have total : ((siblings m a n).reverse.map List.length).foldl (· + ·) 0 = 8 * n := by
    rw [← List.sum_eq_foldl, ← List.length_flatten, leaf_chunks, length_chunksRev]
  have ok : ((8 * n) % rate == 0 && 8 * n > 0) = true := by simp [rate, positive]
  rw [cells_chunks, spongeHash, total, h, ← leaf_chunks]
  simp only [require, ok, ↓reduceIte, pure_bind]
  erw [List.foldlM_pure (m := VerifierM Id) (f := absorbChunk)]
  rw [pure_bind, leaf_fold (n - 1) _ (by rw [List.length_reverse, length_siblings]; omega)]
  · rfl
  · simp [siblings, length_cells]

end ZkGuest.Reader
