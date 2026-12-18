module

public import ZkGuest.ReaderFactors
public import ZkGuest.ReaderOrder

@[expose] public section

/-! The verifier sorts sparse columns by index. The ordering of their weights is independent of the evaluations. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def columnIndices (vs : List (ℕ × EF)) :=
  (vs.map Prod.fst).mergeSort fun i j => decide (i ≤ j)

theorem shifted_indices (vs : List (ℕ × EF)) (off : ℕ) :
    (valuesAt vs off).map Prod.fst = (columnIndices vs).map (off + ·) := by
  have mapped := List.map_mergeSort (r := fun a b : ℕ × EF => decide (a.1 ≤ b.1))
    (s := fun i j : ℕ => decide (i ≤ j)) (f := Prod.fst) (l := vs) (fun _ _ _ _ => rfl)
  rw [valuesAt, columnIndices, ← mapped, List.map_map, List.map_map]
  rfl

theorem all_indices (vs : List EF) :
    columnIndices (indexed vs) = List.range vs.length := by
  have keys : (indexed vs).map Prod.fst = List.range' 0 vs.length := by
    rw [indexed, List.map_map]
    exact List.zipIdx_map_snd 0 vs
  rw [columnIndices, keys, List.mergeSort_of_pairwise, List.range_eq_range']
  simp only [decide_eq_true_eq]
  exact List.pairwise_le_range' 1

theorem keyed_indices (m : Memory) (fp : F) (base : ℕ) (ks : List ℕ) :
    columnIndices (keyed m fp base ks) = ks.mergeSort fun i j => decide (i ≤ j) := by
  simp [columnIndices, keyed, List.map_map, Function.comp_def]

def prefixWeights (q : List EF) (base width : ℕ) (ks : List ℕ) :=
  ks.map fun i => eqAtIndex q (base + i) width

def weighted (q : List EF) (base width : ℕ) (ks : List ℕ) (x : EF) :=
  (prefixWeights q base width ks).map (· * x)

theorem column_terms (dim : ℕ) (q point : List EF) (known : List (ℕ × EF)) (off : ℕ) (shift : Bool) :
    terms q [{totalNumVariables := dim, point, values := valuesAt known off, isNext := shift}] =
      weighted q off (dim - point.length) (columnIndices known)
        (if shift then nextMle point (lastN q point.length)
          else eqPoly point (lastN q point.length)) := by
  rw [terms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  let w (i : ℕ) := eqAtIndex q i (dim - point.length) *
    if shift then nextMle point (lastN q point.length) else eqPoly point (lastN q point.length)
  change (valuesAt known off).map (w ∘ Prod.fst) = _
  rw [← List.map_map, shifted_indices, weighted, prefixWeights, List.map_map, List.map_map]
  rfl

end ZkGuest.Reader
