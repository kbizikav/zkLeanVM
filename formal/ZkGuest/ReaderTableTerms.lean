module

public import ZkGuest.ReaderIndices

@[expose] public section

/-! Statement weights are in LogUp, next row, and current row order, with two program counter selectors for execution. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def tableWeights (dim : ℕ) (q z sc : List EF) (base h : ℕ) (ks : List ℕ) (shift cols : ℕ) :=
  let endPoint := lastN q h
  let row := (lastN sc h).reverse
  weighted q base (dim - h) ks (eqPoly (lastN z h) endPoint) ++
    weighted q base (dim - h) (List.range shift) (nextMle row endPoint) ++
    weighted q base (dim - h) (List.range cols) (eqPoly row endPoint)

def endpoints (dim : ℕ) (q : List EF) (off h : ℕ) :=
  [eqAtIndex q off dim, eqAtIndex q (off + 2 ^ h - 1) dim]

private theorem shifted_terms (dim : ℕ) (q y : List EF) (vs : List EF) (off : ℕ) :
    terms q (if (indexed vs).isEmpty then [] else
       [{totalNumVariables := dim, point := y, values := valuesAt (indexed vs) off, isNext := true}]) =
      weighted q off (dim - y.length) (List.range vs.length)
        (nextMle y (lastN q y.length)) := by
  split
  · next empty =>
    have : vs = [] := by simpa [indexed] using List.isEmpty_iff.mp empty
    subst vs
    rfl
  · rw [column_terms, all_indices]; rfl

theorem table_terms (dim : ℕ) (q z sc : List EF) (off : ℕ) (t : Table) (h : ℕ)
    (known : List (ℕ × EF)) (vs : List EF)
    (hz : h ≤ z.length) (hr : h ≤ sc.length) (n : t.nColumns ≤ vs.length) :
    terms q (tableStatements dim 17 z sc off (t, h) known vs) =
      (if t.name == "execution" then endpoints dim q off h else []) ++
        tableWeights dim q z sc (off >>> h) h (columnIndices known)
          (vs.length - t.nColumns) t.nColumns := by
  have lz : (lastN z h).length = h := by rw [lastN, List.length_drop]; omega
  have lr : (lastN sc h).reverse.length = h := by
    rw [List.length_reverse, lastN, List.length_drop]; omega
  rw [tableStatements, terms_append, terms_append, terms_append, shifted_terms,
    column_terms, column_terms, all_indices, lz, lr, List.length_drop, List.length_take,
    Nat.min_eq_left n]
  simp only [tableWeights, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  split
  · simp [terms, weightAt, endpoints, eqPoly, prod]
  · rfl

end ZkGuest.Reader
