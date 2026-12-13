module

public import ZkEvm.Dot
public import ZkLeanVM.Terminal.Whir

@[expose] public section

/-!
# The contracts' folding of a leaf: the dot product is the fold

The Lean verifier folds a leaf of `2^k` values at a point of `k` coordinates by the multilinear
polynomial of that table (`evalMultilinearByEvals`). The contracts take, for sixteen values, the
dot product with sixteen weights. Here: the weights the contracts compute are the point's, in
the extension (`dim4W_packed`); a table of sixteen values at a point is its dot product with
those (`eval16`); so `fold16` returns the row's table at the point, for a row of base-field
elements (`fold16_base_eval`) and for a row of extension elements (`fold16_ext_eval`). A table in
two halves goes by its first coordinate between the halves (`eval_append`), which is how the
contracts fold thirty-two values and more.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

/-- A prefix's two weights by one more coordinate, in the extension. -/
def pairE (p b : EF) : List EF := [b - b * p, b * p]

/-- The sixteen weights of a point of four coordinates, in the extension. -/
def dim4E (p0 p1 p2 p3 : EF) : List EF :=
  ([(1 - p0) - (p1 - p0 * p1), p1 - p0 * p1, p0 - p0 * p1, p0 * p1].flatMap (pairE p2)).flatMap
    (pairE p3)

theorem packed_one : packed 1 =
    26959946667150639794667015087019630673637144422540572481103610249216#256 := by
  decide

/-- The contracts' weights are the extension's, each in its word. -/
theorem dim4W_packed (p0 p1 p2 p3 : EF) :
    dim4W (packed p0) (packed p1) (packed p2) (packed p3) = (dim4E p0 p1 p2 p3).map packed := by
  simp only [dim4W, dim4E, pairW, pairE, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, List.map_cons, List.map_nil, ← packed_one, mulW_packed,
    subW_packed]

theorem foldPairs_append (r : EF) : ∀ (l l' : List EF), l.length % 2 = 0 →
    foldPairs r (l ++ l') = foldPairs r l ++ foldPairs r l'
  | [], _, _ => rfl
  | [_], _, h => absurd h (by simp)
  | a :: b :: rest, l', h => by
    show (a + (b - a) * r) :: foldPairs r (rest ++ l') =
      (a + (b - a) * r) :: (foldPairs r rest ++ foldPairs r l')
    rw [foldPairs_append r rest l' (by simp only [List.length_cons] at h; omega)]

theorem foldPairs_length (r : EF) : ∀ l : List EF, (foldPairs r l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [foldPairs]
  | a :: b :: rest => by
    show (foldPairs r rest).length + 1 = (rest.length + 1 + 1) / 2
    rw [foldPairs_length r rest]
    omega

theorem folds_append : ∀ (qs : List EF) (l l' : List EF), l.length = 2 ^ qs.length →
    l'.length = 2 ^ qs.length →
    qs.foldl (fun cur q => foldPairs q cur) (l ++ l') =
      qs.foldl (fun cur q => foldPairs q cur) l ++ qs.foldl (fun cur q => foldPairs q cur) l'
  | [], _, _, _, _ => rfl
  | q :: qs, l, l', h, h' => by
    rw [List.length_cons, pow_succ] at h h'
    simp only [List.foldl_cons]
    rw [foldPairs_append q l l' (by omega)]
    exact folds_append qs _ _ (by rw [foldPairs_length]; omega) (by rw [foldPairs_length]; omega)

theorem folds_length : ∀ (qs : List EF) (l : List EF), l.length = 2 ^ qs.length →
    (qs.foldl (fun cur q => foldPairs q cur) l).length = 1
  | [], _, h => h
  | q :: qs, l, h => by
    rw [List.length_cons, pow_succ] at h
    simp only [List.foldl_cons]
    exact folds_length qs _ (by rw [foldPairs_length]; omega)

/-- A table in two halves: the first coordinate goes between the halves' values. -/
theorem eval_append (l l' : List EF) (p : EF) (ps : List EF) (h : l.length = 2 ^ ps.length)
    (h' : l'.length = 2 ^ ps.length) :
    evalMultilinearByEvals (l ++ l') (p :: ps) =
      evalMultilinearByEvals l ps +
        (evalMultilinearByEvals l' ps - evalMultilinearByEvals l ps) * p := by
  unfold evalMultilinearByEvals
  rw [List.reverse_cons, List.foldl_append,
    folds_append ps.reverse l l' (by rw [List.length_reverse]; exact h)
      (by rw [List.length_reverse]; exact h')]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp
    (folds_length ps.reverse l (by rw [List.length_reverse]; exact h))
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp
    (folds_length ps.reverse l' (by rw [List.length_reverse]; exact h'))
  rw [ha, hb]
  rfl

/-- A table of sixteen values at a point of four coordinates: its dot product with the point's
weights. -/
theorem eval16 (e : ℕ → EF) (p0 p1 p2 p3 : EF) :
    evalMultilinearByEvals ((List.range 16).map e) [p0, p1, p2, p3] =
      ∑ j ∈ Finset.range 16, e j * (dim4E p0 p1 p2 p3).getD j 0 := by
  have hl : (List.range 16).map e = [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11,
    e 12, e 13, e 14, e 15] := rfl
  rw [hl]
  simp only [evalMultilinearByEvals, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil, foldPairs, List.headD_cons,
    Finset.sum_range_succ, Finset.sum_range_zero, dim4E, pairE, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
  ring

theorem scal16_lt (w0 w1 : Word) (j : ℕ) : (scal16 w0 w1 j).toNat < 2 ^ 32 := by
  have h0 := w0.isLt
  have h1 := w1.isLt
  match j with
  | 0 | 8 =>
    simp only [scal16]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp only [scal16, toNat_and32]
    exact Nat.mod_lt _ (by norm_num)
  | j + 16 => simp only [scal16]; decide

/-- `fold16` of a row of base-field elements, with the memory holding the layout of a point's
weights: the row's table at the point. -/
theorem fold16_base_eval (w0 w1 ptr : Word) (m : Machine) (p0 p1 p2 p3 : EF)
    (hlo : ∀ j, j < 16 → radLoAt m ptr j = radLo (packed ((dim4E p0 p1 p2 p3).getD j 0)))
    (hhi : ∀ j, j < 16 → radHiAt m ptr j = radHi (packed ((dim4E p0 p1 p2 p3).getD j 0))) :
    baseOut (dot16 (scal16 w0 w1) (radLoAt m ptr)) (dot16 (scal16 w0 w1) (radHiAt m ptr)) =
      packed (evalMultilinearByEvals
        ((List.range 16).map fun j => EF.ofBase (((scal16 w0 w1 j).toNat : ℕ) : F))
        [p0, p1, p2, p3]) := by
  rw [eval16]
  exact baseOut_packed (fun j _ => scal16_lt w0 w1 j) hlo hhi

/-- `fold16` of a row of extension elements, with the memory holding the layout of a point's
weights: the row's table at the point. -/
theorem fold16_ext_eval (cd : Array UInt8) (src ptr : Word) (m : Machine) (p0 p1 p2 p3 : EF)
    (hwl : ∀ j, j < 16 → wLoAt m ptr j = rowLo (packed ((dim4E p0 p1 p2 p3).getD j 0)))
    (hwh : ∀ j, j < 16 → wHiAt m ptr j = rowHi (packed ((dim4E p0 p1 p2 p3).getD j 0)))
    (hwm : ∀ j, j < 16 → wMixAt m ptr j = rowLo (packed ((dim4E p0 p1 p2 p3).getD j 0)) +
      rowHi (packed ((dim4E p0 p1 p2 p3).getD j 0))) :
    extOut (addB (accN (xLo cd src) (wLoAt m ptr) 16)) (addB (accN (xHi cd src) (wHiAt m ptr) 16))
        (addB (accN (fun k => xLo cd src k + xHi cd src k) (wMixAt m ptr) 16)) =
      packed (evalMultilinearByEvals ((List.range 16).map fun j => laneEF (cdRow cd src j))
        [p0, p1, p2, p3]) := by
  rw [eval16]
  exact fold16_ext_packed cd src ptr m hwl hwh hwm

end ZkEvm
