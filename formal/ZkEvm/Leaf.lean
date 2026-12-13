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
contracts fold thirty-two values.

Then the code: `foldLeaf` of sixteen and of thirty-two values, read from the call's data as
`baseRow` or `extRow`, returns the Lean verifier's fold of that row at the point
(`fun_foldLeaf_base16`, `fun_foldLeaf_ext16`, `fun_foldLeaf_base32`, `fun_foldLeaf_ext32`, and
the two for the copy the compiler specialized to base-field rows), given that the memory at `ptr`
holds the point's weights (`RadW`, `RowW`).

For any other width `foldLeaf` copies the row into a new array and folds it by one coordinate of
the point after another, each value of the first half going toward its partner in the second
(`foldTop`, `eval_foldTop`); it returns the same fold (`fun_foldLeaf_base`, `fun_foldLeaf_ext`,
`fun_foldLeaf_40869_base`), having checked that the width is two to the number of coordinates.

The weights are in the memory after `computeDim4EqWeights` and `prepareRowWeights` or
`prepareBaseRadix80` (`rowW_of`, `radW_of`), so for rows of extension elements the three cases
are one theorem (`fun_foldLeaf_ext_any`).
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

/-! ## `foldLeaf`, of sixteen and of thirty-two -/

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- What `fold16` returns for a row of base-field elements at `src`, the weights at `ptr`. -/
def base16 (cd : Array UInt8) (m : Machine) (src ptr : Word) : Word :=
  baseOut
    (dot16 (scal16 (wordOfBytes (readBytes cd src.toNat 32))
      (wordOfBytes (readBytes cd (src + 32#256).toNat 32))) (radLoAt m ptr))
    (dot16 (scal16 (wordOfBytes (readBytes cd src.toNat 32))
      (wordOfBytes (readBytes cd (src + 32#256).toNat 32))) (radHiAt m ptr))

/-- What `fold16` returns for a row of extension elements at `src`, the weights at `ptr`. -/
def ext16 (cd : Array UInt8) (m : Machine) (src ptr : Word) : Word :=
  extOut (addB (accN (xLo cd src) (wLoAt m ptr) 16)) (addB (accN (xHi cd src) (wHiAt m ptr) 16))
    (addB (accN (fun k => xLo cd src k + xHi cd src k) (wMixAt m ptr) 16))

set_option maxHeartbeats 1600000 in
/-- `foldLeaf` of sixteen base-field elements is `fold16`. -/
theorem fun_foldLeaf_16_base (henv : env.self.funs = funs) {row len off point leaf ptr : Word}
    {Q : List Word → Machine → Prop} (hleaf : leaf ≠ 0)
    (h : off.toNat ≤ len.toNat → 64 ≤ len.toNat - off.toNat →
      Q [base16 env.calldata m (row + off) ptr] m) :
    SCall R env fun_foldLeaf [row, len, off, 16#256, point, leaf, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  · yul_vars
    refine fun_fold16_base_spec henv hleaf fun h1 h2 => ?_
    rw [one_one]
    intro w hw
    yul_run
    yul_vars
    subst hw
    exact h h1 h2
  · yul_vars
    exact absurd ‹Evm.bool (decide True) = 0› (by decide)
  · yul_vars
    exact absurd ‹Evm.bool (decide True) = 0› (by decide)

set_option maxHeartbeats 1600000 in
/-- `foldLeaf` of sixteen extension elements is `fold16`. -/
theorem fun_foldLeaf_16_ext (henv : env.self.funs = funs) {row len off point ptr : Word}
    {Q : List Word → Machine → Prop}
    (h : off.toNat ≤ len.toNat → 320 ≤ len.toNat - off.toNat →
      Q [ext16 env.calldata m (row + off) ptr] m) :
    SCall R env fun_foldLeaf [row, len, off, 16#256, point, 0#256, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  · yul_vars
    refine fun_fold16_ext_spec henv fun h1 h2 => ?_
    rw [one_one]
    intro w hw
    yul_run
    yul_vars
    subst hw
    exact h h1 h2
  · yul_vars
    exact absurd ‹Evm.bool (decide True) = 0› (by decide)
  · yul_vars
    exact absurd ‹Evm.bool (decide True) = 0› (by decide)

set_option maxHeartbeats 3200000 in
/-- `foldLeaf` of thirty-two base-field elements: two of `fold16`, and the first coordinate
between them. -/
theorem fun_foldLeaf_32_base (henv : env.self.funs = funs) {row len off point leaf ptr : Word}
    {Q : List Word → Machine → Prop} (hleaf : leaf ≠ 0)
    (h : 0 < (m.load point).toNat → off.toNat ≤ len.toNat → 64 ≤ len.toNat - off.toNat →
      (off + 64#256).toNat = off.toNat + 64 → (off + 64#256).toNat ≤ len.toNat →
      64 ≤ len.toNat - (off + 64#256).toNat →
      Q [addW (base16 env.calldata m (row + off) ptr) (mulW (m.load (point + 32#256))
        (subW (base16 env.calldata m (row + (off + 64#256)) ptr)
          (base16 env.calldata m (row + off) ptr)))] m) :
    SCall R env fun_foldLeaf [row, len, off, 32#256, point, leaf, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  · yul_vars
    exact absurd ‹Evm.bool (decide (32#256 = 16#256)) ≠ 0› (by decide)
  · yul_vars
    refine memory_array_index_access_uint256_dyn_47812_spec fun hp => ?_
    rw [one_one]
    intro htf x0 hx0
    yul_run using henv
    refine fun_fold16_base_spec henv hleaf fun h1 h2 => ?_
    rw [one_one]
    intro lo hlo
    yul_run using henv
    · yul_vars
      rename_i _ _ _ _ hl hc
      rw [hl, bool_ne_zero, decide_eq_true_iff] at hc
      exact absurd hc hleaf
    · yul_vars
      rename_i z10 hz10 v11 v10 h10 h11 hc
      subst h10
      rw [show (64#256 &&& 65535#256 : Word) = 64#256 from by decide]
      refine checked_add_spec fun hadd => ?_
      rw [one_one]
      yul_run using henv
      refine fun_fold16_base_spec henv hleaf fun h3 h4 => ?_
      generalize hhi : baseOut _ _ = hi
      rw [one_one]
      refine usr_subLanes_spec ?_
      rw [one_one]
      yul_run using henv
      refine fun_mulPacked_spec ?_
      rw [one_one]
      yul_run using henv
      refine usr_addLanes_spec ?_
      rw [one_one]
      intro w hw
      yul_run
      yul_vars
      subst hw hx0 hlo hhi
      exact h hp h1 h2 hadd h3 h4
  · yul_vars
    exact absurd ‹Evm.bool (decide True) = 0› (by decide)

set_option maxHeartbeats 3200000 in
/-- `foldLeaf` of thirty-two extension elements: two of `fold16`, and the first coordinate
between them. -/
theorem fun_foldLeaf_32_ext (henv : env.self.funs = funs) {row len off point ptr : Word}
    {Q : List Word → Machine → Prop}
    (h : 0 < (m.load point).toNat → off.toNat ≤ len.toNat → 320 ≤ len.toNat - off.toNat →
      (off + 320#256).toNat = off.toNat + 320 → (off + 320#256).toNat ≤ len.toNat →
      320 ≤ len.toNat - (off + 320#256).toNat →
      Q [addW (ext16 env.calldata m (row + off) ptr) (mulW (m.load (point + 32#256))
        (subW (ext16 env.calldata m (row + (off + 320#256)) ptr)
          (ext16 env.calldata m (row + off) ptr)))] m) :
    SCall R env fun_foldLeaf [row, len, off, 32#256, point, 0#256, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  · yul_vars
    exact absurd ‹Evm.bool (decide (32#256 = 16#256)) ≠ 0› (by decide)
  · yul_vars
    refine memory_array_index_access_uint256_dyn_47812_spec fun hp => ?_
    rw [one_one]
    intro htf x0 hx0
    yul_run using henv
    refine fun_fold16_ext_spec henv fun h1 h2 => ?_
    rw [one_one]
    intro lo hlo
    yul_run using henv
    · yul_vars
      rename_i z10 hz10 v11 v10 h10 h11 hc
      subst h10
      rw [show (320#256 &&& 65535#256 : Word) = 320#256 from by decide]
      refine checked_add_spec fun hadd => ?_
      rw [one_one]
      yul_run using henv
      refine fun_fold16_ext_spec henv fun h3 h4 => ?_
      generalize hhi : extOut _ _ _ = hi
      rw [one_one]
      refine usr_subLanes_spec ?_
      rw [one_one]
      yul_run using henv
      refine fun_mulPacked_spec ?_
      rw [one_one]
      yul_run using henv
      refine usr_addLanes_spec ?_
      rw [one_one]
      intro w hw
      yul_run
      yul_vars
      subst hw hx0 hlo hhi
      exact h hp h1 h2 hadd h3 h4
    · yul_vars
      rename_i _ _ _ _ hl hc
      rw [hl, bool_eq_zero, decide_eq_false_iff_not] at hc
      exact absurd rfl hc
  · yul_vars
    exact absurd ‹Evm.bool (decide True) = 0› (by decide)

set_option maxHeartbeats 1600000 in
/-- `foldLeaf`, as the compiler specialized it to base-field rows: of sixteen, `fold16`. -/
theorem fun_foldLeaf_40869_16 (henv : env.self.funs = funs) {row len off point ptr : Word}
    {Q : List Word → Machine → Prop}
    (h : off.toNat ≤ len.toNat → 64 ≤ len.toNat - off.toNat →
      Q [base16 env.calldata m (row + off) ptr] m) :
    SCall R env fun_foldLeaf_40869 [row, len, off, 16#256, point, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf_40869, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  · yul_vars
    refine fun_fold16_base_spec henv (by decide) fun h1 h2 => ?_
    rw [one_one]
    intro w hw
    yul_run
    yul_vars
    subst hw
    exact h h1 h2
  · yul_vars
    exact absurd ‹Evm.bool (decide True) = 0› (by decide)
  · yul_vars
    exact absurd ‹Evm.bool (decide True) = 0› (by decide)

set_option maxHeartbeats 3200000 in
/-- The same, of thirty-two. -/
theorem fun_foldLeaf_40869_32 (henv : env.self.funs = funs) {row len off point ptr : Word}
    {Q : List Word → Machine → Prop}
    (h : 0 < (m.load point).toNat → off.toNat ≤ len.toNat → 64 ≤ len.toNat - off.toNat →
      (off + 64#256).toNat = off.toNat + 64 → (off + 64#256).toNat ≤ len.toNat →
      64 ≤ len.toNat - (off + 64#256).toNat →
      Q [addW (base16 env.calldata m (row + off) ptr) (mulW (m.load (point + 32#256))
        (subW (base16 env.calldata m (row + (off + 64#256)) ptr)
          (base16 env.calldata m (row + off) ptr)))] m) :
    SCall R env fun_foldLeaf_40869 [row, len, off, 32#256, point, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf_40869, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  · yul_vars
    exact absurd ‹Evm.bool (decide (32#256 = 16#256)) ≠ 0› (by decide)
  · yul_vars
    refine memory_array_index_access_uint256_dyn_47812_spec fun hp => ?_
    rw [one_one]
    intro htf x0 hx0
    yul_run using henv
    refine fun_fold16_base_spec henv (by decide) fun h1 h2 => ?_
    rw [one_one]
    intro lo hlo
    yul_run using henv
    yul_vars
    rename_i _ _ _ _ _ _ v10 h10 hc
    subst h10
    have hadd : (off + 64#256).toNat = off.toNat + 64 := by
      have hc' := bool_eq_zero.mp hc
      rw [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_add] at hc'
      have ho := off.isLt
      rw [BitVec.toNat_add]
      show (off.toNat + 64) % 2 ^ 256 = _
      have : ¬(off.toNat + 64) % 2 ^ 256 < off.toNat := hc'
      omega
    refine fun_fold16_base_spec henv (by decide) fun h3 h4 => ?_
    generalize hhi : baseOut _ _ = hi
    rw [one_one]
    refine usr_subLanes_spec ?_
    rw [one_one]
    yul_run using henv
    refine fun_mulPacked_spec ?_
    rw [one_one]
    yul_run using henv
    refine usr_addLanes_spec ?_
    rw [one_one]
    intro w hw
    yul_run
    yul_vars
    subst hw hx0 hlo hhi
    exact h hp h1 h2 hadd h3 h4
  · yul_vars
    exact absurd ‹Evm.bool (decide True) = 0› (by decide)

/-! ## The rows, by their bytes -/

/-- A row of `n` base-field elements at byte `p` of the call's data, as extension elements. -/
def baseRow (cd : Array UInt8) (p n : ℕ) : List EF :=
  (List.range n).map fun j => EF.ofBase ((u32be cd (p + 4 * j) : ℕ) : F)

/-- The extension element whose five coefficients are at byte `q` of the call's data. -/
def extAt (cd : Array UInt8) (q : ℕ) : EF :=
  ⟨(u32be cd (q + 4 * 0) : ℕ), (u32be cd (q + 4 * 1) : ℕ), (u32be cd (q + 4 * 2) : ℕ),
    (u32be cd (q + 4 * 3) : ℕ), (u32be cd (q + 4 * 4) : ℕ)⟩

/-- A row of `n` extension elements at byte `p` of the call's data. -/
def extRow (cd : Array UInt8) (p n : ℕ) : List EF :=
  (List.range n).map fun j => extAt cd (p + 20 * j)

theorem scal16_be (cd : Array UInt8) (src : Word) (hs : (src + 32#256).toNat = src.toNat + 32) :
    ∀ j, j < 16 → (scal16 (wordOfBytes (readBytes cd src.toNat 32))
      (wordOfBytes (readBytes cd (src + 32#256).toNat 32)) j).toNat = u32be cd (src.toNat + 4 * j)
  | 0, _ => by simp only [scal16]; exact top_be cd _
  | 1, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact lane_be cd _ (t := 1) (by decide)
  | 2, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact lane_be cd _ (t := 2) (by decide)
  | 3, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact lane_be cd _ (t := 3) (by decide)
  | 4, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact lane_be cd _ (t := 4) (by decide)
  | 5, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact lane_be cd _ (t := 5) (by decide)
  | 6, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact lane_be cd _ (t := 6) (by decide)
  | 7, _ => by
    simp only [scal16, toNat_and32]
    have h7 := lane_be cd src.toNat (t := 7) (by decide)
    rw [show 32 * (7 - 7) = 0 from rfl, pow_zero, Nat.div_one] at h7
    exact h7
  | 8, _ => by simp only [scal16]; rw [top_be, hs]
  | 9, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine (lane_be cd _ (t := 1) (by decide)).trans ?_
    rw [hs, Nat.add_assoc]
  | 10, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine (lane_be cd _ (t := 2) (by decide)).trans ?_
    rw [hs, Nat.add_assoc]
  | 11, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine (lane_be cd _ (t := 3) (by decide)).trans ?_
    rw [hs, Nat.add_assoc]
  | 12, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine (lane_be cd _ (t := 4) (by decide)).trans ?_
    rw [hs, Nat.add_assoc]
  | 13, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine (lane_be cd _ (t := 5) (by decide)).trans ?_
    rw [hs, Nat.add_assoc]
  | 14, _ => by
    simp only [scal16, toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine (lane_be cd _ (t := 6) (by decide)).trans ?_
    rw [hs, Nat.add_assoc]
  | 15, _ => by
    simp only [scal16, toNat_and32]
    have h7 := lane_be cd (src + 32#256).toNat (t := 7) (by decide)
    rw [show 32 * (7 - 7) = 0 from rfl, pow_zero, Nat.div_one] at h7
    rw [h7, hs, Nat.add_assoc]
  | j + 16, h => absurd h (by omega)

theorem ln_cd (cd : Array UInt8) (q i : ℕ) (hi : i < 5) :
    ln (wordOfBytes (readBytes cd q 32)) i = u32be cd (q + 4 * i) := by
  have h := lane_be cd q (t := i) (by omega)
  unfold ln
  rw [← h, show 224 - 32 * i = 32 * (7 - i) from by omega]

theorem lane_cd (cd : Array UInt8) (q : ℕ) : laneEF (wordOfBytes (readBytes cd q 32)) = extAt cd q := by
  simp only [laneEF, extAt, ln_cd cd q 0 (by norm_num), ln_cd cd q 1 (by norm_num),
    ln_cd cd q 2 (by norm_num), ln_cd cd q 3 (by norm_num), ln_cd cd q 4 (by norm_num)]

theorem cdRow_lane (cd : Array UInt8) (src : Word) (hs : src.toNat + 320 ≤ 2 ^ 256) :
    ∀ j, j < 16 → laneEF (cdRow cd src j) = extAt cd (src.toNat + 20 * j)
  | 0, _ => lane_cd cd _
  | 1, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 2, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 3, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 4, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 5, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 6, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 7, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 8, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 9, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 10, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 11, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 12, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 13, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 14, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 15, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | j + 16, h => absurd h (by omega)

/-- The memory at `ptr` holds a point's sixteen weights laid out for base-field rows. -/
def RadW (m : Machine) (ptr : Word) (p0 p1 p2 p3 : EF) : Prop :=
  ∀ j, j < 16 → radLoAt m ptr j = radLo (packed ((dim4E p0 p1 p2 p3).getD j 0)) ∧
    radHiAt m ptr j = radHi (packed ((dim4E p0 p1 p2 p3).getD j 0))

/-- The memory at `ptr` holds a point's sixteen weights laid out for extension rows. -/
def RowW (m : Machine) (ptr : Word) (p0 p1 p2 p3 : EF) : Prop :=
  ∀ j, j < 16 → wLoAt m ptr j = rowLo (packed ((dim4E p0 p1 p2 p3).getD j 0)) ∧
    wHiAt m ptr j = rowHi (packed ((dim4E p0 p1 p2 p3).getD j 0)) ∧
    wMixAt m ptr j = rowLo (packed ((dim4E p0 p1 p2 p3).getD j 0)) +
      rowHi (packed ((dim4E p0 p1 p2 p3).getD j 0))

/-- `fold16` of base-field elements is the fold of the row at the point. -/
theorem base16_eval {cd : Array UInt8} {m : Machine} {src ptr : Word} {p0 p1 p2 p3 : EF}
    (hw : RadW m ptr p0 p1 p2 p3) (hs : (src + 32#256).toNat = src.toNat + 32) :
    base16 cd m src ptr =
      packed (evalMultilinearByEvals (baseRow cd src.toNat 16) [p0, p1, p2, p3]) := by
  have e : baseRow cd src.toNat 16 = (List.range 16).map fun j => EF.ofBase
      (((scal16 (wordOfBytes (readBytes cd src.toNat 32))
        (wordOfBytes (readBytes cd (src + 32#256).toNat 32)) j).toNat : ℕ) : F) :=
    List.map_congr_left fun j hj => by rw [scal16_be cd src hs j (List.mem_range.mp hj)]
  rw [e]
  exact fold16_base_eval _ _ ptr m p0 p1 p2 p3 (fun j hj => (hw j hj).1) (fun j hj => (hw j hj).2)

/-- `fold16` of extension elements is the fold of the row at the point. -/
theorem ext16_eval {cd : Array UInt8} {m : Machine} {src ptr : Word} {p0 p1 p2 p3 : EF}
    (hw : RowW m ptr p0 p1 p2 p3) (hs : src.toNat + 320 ≤ 2 ^ 256) :
    ext16 cd m src ptr =
      packed (evalMultilinearByEvals (extRow cd src.toNat 16) [p0, p1, p2, p3]) := by
  have e : extRow cd src.toNat 16 = (List.range 16).map fun j => laneEF (cdRow cd src j) :=
    List.map_congr_left fun j hj => (cdRow_lane cd src hs j (List.mem_range.mp hj)).symm
  rw [e]
  exact fold16_ext_eval cd src ptr m p0 p1 p2 p3 (fun j hj => (hw j hj).1)
    (fun j hj => (hw j hj).2.1) (fun j hj => (hw j hj).2.2)

theorem baseRow_add (cd : Array UInt8) (p a b : ℕ) :
    baseRow cd p (a + b) = baseRow cd p a ++ baseRow cd (p + 4 * a) b := by
  unfold baseRow
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  show EF.ofBase ((u32be cd (p + 4 * (a + j)) : ℕ) : F) = _
  rw [Nat.mul_add, Nat.add_assoc]

theorem extRow_add (cd : Array UInt8) (p a b : ℕ) :
    extRow cd p (a + b) = extRow cd p a ++ extRow cd (p + 20 * a) b := by
  unfold extRow
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  show extAt cd (p + 20 * (a + j)) = _
  rw [Nat.mul_add, Nat.add_assoc]

theorem baseRow_length (cd : Array UInt8) (p n : ℕ) : (baseRow cd p n).length = n := by
  unfold baseRow; rw [List.length_map, List.length_range]

theorem extRow_length (cd : Array UInt8) (p n : ℕ) : (extRow cd p n).length = n := by
  unfold extRow; rw [List.length_map, List.length_range]

/-- Two halves' folds and the first coordinate between them. -/
theorem fold32_packed (a b p0 : EF) :
    addW (packed a) (mulW (packed p0) (subW (packed b) (packed a))) =
      packed (a + (b - a) * p0) := by
  rw [subW_packed, mulW_packed, addW_packed, mul_comm]

theorem add_toNat' {a b : Word} (h : a.toNat + b.toNat < 2 ^ 256) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

/-- `foldLeaf` of sixteen base-field elements: the Lean verifier's fold of the row. -/
theorem fun_foldLeaf_base16 (henv : env.self.funs = funs) {row len off point leaf ptr : Word}
    {p0 p1 p2 p3 : EF} {Q : List Word → Machine → Prop} (hleaf : leaf ≠ 0)
    (hw : RadW m ptr p0 p1 p2 p3) (hrow : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat + 64 ≤ len.toNat →
      Q [packed (evalMultilinearByEvals (baseRow env.calldata (row.toNat + off.toNat) 16)
        [p0, p1, p2, p3])] m) :
    SCall R env fun_foldLeaf [row, len, off, 16#256, point, leaf, ptr] m Q := by
  refine fun_foldLeaf_16_base henv hleaf fun h1 h2 => ?_
  have e : (row + off).toNat = row.toNat + off.toNat := add_toNat' (by omega)
  rw [base16_eval hw (toNat_addLit (by omega)), e]
  exact h (by omega)

/-- `foldLeaf` of sixteen extension elements: the Lean verifier's fold of the row. -/
theorem fun_foldLeaf_ext16 (henv : env.self.funs = funs) {row len off point ptr : Word}
    {p0 p1 p2 p3 : EF} {Q : List Word → Machine → Prop}
    (hw : RowW m ptr p0 p1 p2 p3) (hrow : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat + 320 ≤ len.toNat →
      Q [packed (evalMultilinearByEvals (extRow env.calldata (row.toNat + off.toNat) 16)
        [p0, p1, p2, p3])] m) :
    SCall R env fun_foldLeaf [row, len, off, 16#256, point, 0#256, ptr] m Q := by
  refine fun_foldLeaf_16_ext henv fun h1 h2 => ?_
  have e : (row + off).toNat = row.toNat + off.toNat := add_toNat' (by omega)
  rw [ext16_eval hw (by omega), e]
  exact h (by omega)

/-- `foldLeaf` of thirty-two base-field elements: the Lean verifier's fold of the row. -/
theorem fun_foldLeaf_base32 (henv : env.self.funs = funs) {row len off point leaf ptr : Word}
    {p0 p1 p2 p3 p4 : EF} {Q : List Word → Machine → Prop} (hleaf : leaf ≠ 0)
    (hw : RadW m ptr p1 p2 p3 p4) (hx : m.load (point + 32#256) = packed p0)
    (hrow : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat + 128 ≤ len.toNat →
      Q [packed (evalMultilinearByEvals (baseRow env.calldata (row.toNat + off.toNat) 32)
        [p0, p1, p2, p3, p4])] m) :
    SCall R env fun_foldLeaf [row, len, off, 32#256, point, leaf, ptr] m Q := by
  refine fun_foldLeaf_32_base henv hleaf fun _ h1 h2 h3 h4 h5 => ?_
  have e : (row + off).toNat = row.toNat + off.toNat := add_toNat' (by omega)
  have e' : (row + (off + 64#256)).toNat = row.toNat + off.toNat + 4 * 16 := by
    rw [add_toNat' (by omega), h3]; omega
  rw [base16_eval hw (toNat_addLit (by omega)), base16_eval hw (toNat_addLit (by omega)), hx,
    fold32_packed, e, e', ← eval_append (baseRow env.calldata (row.toNat + off.toNat) 16)
      (baseRow env.calldata (row.toNat + off.toNat + 4 * 16) 16) p0 [p1, p2, p3, p4]
      (baseRow_length _ _ _) (baseRow_length _ _ _), ← baseRow_add]
  exact h (by omega)

/-- `foldLeaf` of thirty-two extension elements: the Lean verifier's fold of the row. -/
theorem fun_foldLeaf_ext32 (henv : env.self.funs = funs) {row len off point ptr : Word}
    {p0 p1 p2 p3 p4 : EF} {Q : List Word → Machine → Prop}
    (hw : RowW m ptr p1 p2 p3 p4) (hx : m.load (point + 32#256) = packed p0)
    (hrow : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat + 640 ≤ len.toNat →
      Q [packed (evalMultilinearByEvals (extRow env.calldata (row.toNat + off.toNat) 32)
        [p0, p1, p2, p3, p4])] m) :
    SCall R env fun_foldLeaf [row, len, off, 32#256, point, 0#256, ptr] m Q := by
  refine fun_foldLeaf_32_ext henv fun _ h1 h2 h3 h4 h5 => ?_
  have e : (row + off).toNat = row.toNat + off.toNat := add_toNat' (by omega)
  have e' : (row + (off + 320#256)).toNat = row.toNat + off.toNat + 20 * 16 := by
    rw [add_toNat' (by omega), h3]; omega
  rw [ext16_eval hw (by omega), ext16_eval hw (by omega), hx, fold32_packed, e, e',
    ← eval_append (extRow env.calldata (row.toNat + off.toNat) 16)
      (extRow env.calldata (row.toNat + off.toNat + 20 * 16) 16) p0 [p1, p2, p3, p4]
      (extRow_length _ _ _) (extRow_length _ _ _), ← extRow_add]
  exact h (by omega)

/-- The specialized `foldLeaf`, of sixteen: the Lean verifier's fold of the row. -/
theorem fun_foldLeaf_40869_base16 (henv : env.self.funs = funs) {row len off point ptr : Word}
    {p0 p1 p2 p3 : EF} {Q : List Word → Machine → Prop}
    (hw : RadW m ptr p0 p1 p2 p3) (hrow : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat + 64 ≤ len.toNat →
      Q [packed (evalMultilinearByEvals (baseRow env.calldata (row.toNat + off.toNat) 16)
        [p0, p1, p2, p3])] m) :
    SCall R env fun_foldLeaf_40869 [row, len, off, 16#256, point, ptr] m Q := by
  refine fun_foldLeaf_40869_16 henv fun h1 h2 => ?_
  have e : (row + off).toNat = row.toNat + off.toNat := add_toNat' (by omega)
  rw [base16_eval hw (toNat_addLit (by omega)), e]
  exact h (by omega)

/-- The specialized `foldLeaf`, of thirty-two: the Lean verifier's fold of the row. -/
theorem fun_foldLeaf_40869_base32 (henv : env.self.funs = funs) {row len off point ptr : Word}
    {p0 p1 p2 p3 p4 : EF} {Q : List Word → Machine → Prop}
    (hw : RadW m ptr p1 p2 p3 p4) (hx : m.load (point + 32#256) = packed p0)
    (hrow : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat + 128 ≤ len.toNat →
      Q [packed (evalMultilinearByEvals (baseRow env.calldata (row.toNat + off.toNat) 32)
        [p0, p1, p2, p3, p4])] m) :
    SCall R env fun_foldLeaf_40869 [row, len, off, 32#256, point, ptr] m Q := by
  refine fun_foldLeaf_40869_32 henv fun _ h1 h2 h3 h4 h5 => ?_
  have e : (row + off).toNat = row.toNat + off.toNat := add_toNat' (by omega)
  have e' : (row + (off + 64#256)).toNat = row.toNat + off.toNat + 4 * 16 := by
    rw [add_toNat' (by omega), h3]; omega
  rw [base16_eval hw (toNat_addLit (by omega)), base16_eval hw (toNat_addLit (by omega)), hx,
    fold32_packed, e, e', ← eval_append (baseRow env.calldata (row.toNat + off.toNat) 16)
      (baseRow env.calldata (row.toNat + off.toNat + 4 * 16) 16) p0 [p1, p2, p3, p4]
      (baseRow_length _ _ _) (baseRow_length _ _ _), ← baseRow_add]
  exact h (by omega)

/-! ## `foldLeaf`, of any other width: the row copied, and folded coordinate by coordinate -/

/-- A table folded by its first coordinate: each value of the first half goes toward its partner
in the second. -/
def foldTop (p : EF) (l : List EF) : List EF :=
  List.zipWith (fun x y => x + p * (y - x)) (l.take (l.length / 2)) (l.drop (l.length / 2))

/-- A table that goes from one table toward another evaluates to what goes from the one's value
toward the other's. -/
theorem eval_zip (p : EF) : ∀ (ps : List EF) (a b : List EF), a.length = 2 ^ ps.length →
    b.length = 2 ^ ps.length →
    evalMultilinearByEvals (List.zipWith (fun x y => x + p * (y - x)) a b) ps =
      evalMultilinearByEvals a ps + p * (evalMultilinearByEvals b ps - evalMultilinearByEvals a ps)
  | [], a, b, ha, hb => by
    match a, b, ha, hb with
    | [x], [y], _, _ => rfl
  | q :: qs, a, b, ha, hb => by
    have h2 : 2 ^ (q :: qs).length = 2 ^ qs.length + 2 ^ qs.length := by
      rw [List.length_cons, pow_succ]; omega
    rw [h2] at ha hb
    have ea := List.take_append_drop (2 ^ qs.length) a
    have eb := List.take_append_drop (2 ^ qs.length) b
    have la1 : (a.take (2 ^ qs.length)).length = 2 ^ qs.length := by rw [List.length_take]; omega
    have la2 : (a.drop (2 ^ qs.length)).length = 2 ^ qs.length := by rw [List.length_drop]; omega
    have lb1 : (b.take (2 ^ qs.length)).length = 2 ^ qs.length := by rw [List.length_take]; omega
    have lb2 : (b.drop (2 ^ qs.length)).length = 2 ^ qs.length := by rw [List.length_drop]; omega
    rw [← ea, ← eb, List.zipWith_append (by rw [la1, lb1]),
      eval_append _ _ _ _ (by rw [List.length_zipWith, la1, lb1, Nat.min_self])
        (by rw [List.length_zipWith, la2, lb2, Nat.min_self]),
      eval_append _ _ _ _ la1 la2, eval_append _ _ _ _ lb1 lb2,
      eval_zip p qs _ _ la1 lb1, eval_zip p qs _ _ la2 lb2]
    ring

/-- Folding by the first coordinate, then evaluating at the rest. -/
theorem eval_foldTop (l : List EF) (p : EF) (ps : List EF) (h : l.length = 2 ^ (ps.length + 1)) :
    evalMultilinearByEvals l (p :: ps) = evalMultilinearByEvals (foldTop p l) ps := by
  have h2 : l.length / 2 = 2 ^ ps.length := by rw [h, pow_succ]; omega
  have l1 : (l.take (2 ^ ps.length)).length = 2 ^ ps.length := by
    rw [List.length_take, h, pow_succ]; omega
  have l2 : (l.drop (2 ^ ps.length)).length = 2 ^ ps.length := by
    rw [List.length_drop, h, pow_succ]; omega
  unfold foldTop
  rw [h2, eval_zip p ps _ _ l1 l2]
  conv_lhs => rw [← List.take_append_drop (2 ^ ps.length) l]
  rw [eval_append _ _ _ _ l1 l2]
  ring

theorem foldTop_length (p : EF) (l : List EF) (h : l.length % 2 = 0) :
    (foldTop p l).length = l.length / 2 := by
  unfold foldTop
  rw [List.length_zipWith, List.length_take, List.length_drop]; omega

theorem foldTop_getD (p : EF) (l : List EF) (k : ℕ) (hk : k < l.length / 2)
    (h : l.length % 2 = 0) :
    (foldTop p l).getD k 0 = l.getD k 0 + p * (l.getD (k + l.length / 2) 0 - l.getD k 0) := by
  unfold foldTop
  have h1 : k < (l.take (l.length / 2)).length := by rw [List.length_take]; omega
  have h2 : k < (l.drop (l.length / 2)).length := by rw [List.length_drop]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_zipWith, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    List.getElem?_eq_getElem (show k < l.length by omega),
    List.getElem?_eq_getElem (show k + l.length / 2 < l.length by omega)]
  simp only [Option.getD_some, List.getElem_take, List.getElem_drop]
  congr 4
  exact Nat.add_comm _ _

set_option maxHeartbeats 3200000 in
/-- What `foldLeaf` does once the row is in the memory: it checks the width against the point,
folds the table coordinate by coordinate, and gives the free memory back. -/
theorem foldLeaf_tail (henv : env.self.funs = funs)
    {row len off width point leaf ptr scr arr v14 v15 v16 v17 v18 : Word}
    {ps es : List EF} {Q : Flow → List Word → Machine → Prop}
    (hel : ∀ k, k < es.length → m.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (es.getD k 0))
    (hlen : m.load arr = width) (hes : es.length = width.toNat)
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hpa : point.toNat + 32 + 32 * ps.length ≤ arr.toNat)
    (ha : arr.toNat + 32 + 32 * width.toNat < 2 ^ 64)
    (h : ∀ l' m', l'.getD 7 0 = packed (evalMultilinearByEvals es ps) →
      width.toNat = 2 ^ ps.length → m'.load 64#256 = scr →
      (∀ i, i < arr.toNat → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q .next l' m') :
    SExecs R env (fun_foldLeaf.body.drop 6)
      [row, len, off, width, point, leaf, ptr, 0, 0, 0, 0, 0, scr, arr, v14, v15, v16, v17, v18,
        0, 0, 0, 0, 0, 0, 0, 0] m Q := by
  simp only [fun_foldLeaf, List.drop_succ_cons, List.drop_zero]
  yul_run using henv
  · yul_vars
    rename_i w19 w20 w21 w20b w22 h22 ht1 h19 h20 hnz h21 hgt h20b hz ht2 heq
    subst h22 h19
    have hn : (m.load point).toNat = ps.length := by rw [hpt.1, List.length_map]
    have hw : width = 1#256 <<< ps.length := by
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
        not_not, hlen, hn] at heq
      exact heq
    have hw0 : width ≠ 0 := by
      intro h0
      rw [h20, hlen, h0] at hnz
      exact hnz (by decide)
    have hn256 : ps.length < 256 := by
      by_contra hc
      refine hw0 (BitVec.eq_of_toNat_eq ?_)
      rw [hw, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_zero_of_dvd (by
        rw [show (1#256 : Word).toNat = 1 from rfl, Nat.one_mul]
        exact Nat.pow_dvd_pow 2 (by omega))
    have hwn : width.toNat = 2 ^ ps.length := by
      rw [hw, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
        Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hn256)
    refine SExecs.loop ?_
    refine STurns.inv (fun l m2 => ∃ (j : ℕ) (es' : List EF) (a b c d e f : Word),
        l = [row, len, off, width, point, leaf, ptr, 0, 0, 0, 0, 0, scr, arr, v14, v15, v16, v17,
          v18, BitVec.ofNat 256 (2 ^ (ps.length - j)), a, b, BitVec.ofNat 256 j, c, d, e, f] ∧
        j ≤ ps.length ∧ es'.length = 2 ^ (ps.length - j) ∧
        (∀ k, k < es'.length →
          m2.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (es'.getD k 0)) ∧
        evalMultilinearByEvals es' (ps.drop j) = evalMultilinearByEvals es ps ∧
        m2.load arr = width ∧ (∀ i, i < arr.toNat → m2.byte i = m.byte i)) ?_ ?_
    · refine ⟨0, es, w20b, w21, 0, 0, 0, 0, ?_, Nat.zero_le _, by rw [hes, hwn]; rfl, hel, rfl,
        hlen, fun _ _ => rfl⟩
      rw [hlen, Nat.sub_zero, ← hwn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rintro l m2 ⟨j, es', a, b, c, d, e, f, rfl, hj, hl', hel', hev, hlen', hk⟩
    have hpl : m2.load point = m.load point :=
      load_kept fun i h1 h2 => hk i (by omega)
    have hjn : (BitVec.ofNat 256 j : Word).toNat = j := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    yul_run using henv
    · yul_vars
      exact absurd ‹1#256 = 0› (by decide)
    · yul_vars
      rename_i _ _ hbrk
      rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
        hjn, hpl, hn] at hbrk
      have hjeq : j = ps.length := by omega
      subst hjeq
      rw [Nat.sub_self, pow_zero] at hl'
      refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
      rw [one_one]
      intro _ w hw
      yul_run
      yul_vars
      have e0 := hel' 0 (by omega)
      rw [show (BitVec.ofNat 256 0 <<< 5 : Word) = 0#256 from rfl, BitVec.add_zero] at e0
      refine h _ _ ?_ hwn (Machine.load_store _ _ _) fun i hi hni => ?_
      · show w = _
        rw [hw, e0, ← hev, List.drop_length]
        match es', hl' with
        | [x], _ => rfl
      · rw [Machine.byte_store_ne _ _ (by have := c64; omega)]
        exact hk i hi
    · yul_vars
      rename_i _ w19 w23 h23 _ hlt h19
      subst h23
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
        BitVec.lt_def, hjn, hpl, hn] at hlt
      obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ (ps.length - j - 1) := ⟨_, rfl⟩
      have h2H : 2 ^ (ps.length - j) = 2 * H := by
        rw [hH, ← pow_succ']; congr 1; omega
      have hH255 : H < 2 ^ 255 := by
        rw [hH]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have e19 : w19 = BitVec.ofNat 256 H := by
        refine BitVec.eq_of_toNat_eq ?_
        rw [h19, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow, h2H]
        omega
      subst e19
      have h2Hw : 2 * H ≤ width.toNat := by
        rw [hwn, ← h2H]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h2H] at hl'
      refine SExecs.loop ?_
      refine STurns.inv (fun l m3 => ∃ (i : ℕ) (c' d' e' : Word),
          l = [row, len, off, width, point, leaf, ptr, 0, 0, 0, 0, 0, scr, arr, v14, v15, v16,
            v17, v18, BitVec.ofNat 256 H, a, b, BitVec.ofNat 256 j, BitVec.ofNat 256 i, c', d',
            e'] ∧ i ≤ H ∧
          (∀ k, k < i → m3.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) =
            packed (es'.getD k 0 + ps.getD j 0 * (es'.getD (k + H) 0 - es'.getD k 0))) ∧
          (∀ k, i ≤ k → k < 2 * H →
            m3.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (es'.getD k 0)) ∧
          m3.load arr = width ∧ (∀ i, i < arr.toNat → m3.byte i = m.byte i)) ?_ ?_
      · exact ⟨0, d, e, f, rfl, Nat.zero_le _, fun k hk0 => absurd hk0 (Nat.not_lt_zero _),
          fun k _ hk2 => hel' k (by omega), hlen', hk⟩
      rintro l m3 ⟨i, c', d', e', rfl, hi, hnew, hold, hlen3, hk3⟩
      have hiN : (BitVec.ofNat 256 i : Word).toNat = i := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hHN : (BitVec.ofNat 256 H : Word).toNat = H := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      yul_run using henv
      · yul_vars
        rename_i w22 hc h22
        rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hiN, hHN] at hc
        have hiH : i = H := by omega
        subst hiH
        have hjlt : j < ps.length := hlt
        have hdrop : ps.drop j = ps.getD j 0 :: ps.drop (j + 1) := by
          rw [List.getD_eq_getElem _ _ hjlt]; exact List.drop_eq_getElem_cons hjlt
        have hmod : es'.length % 2 = 0 := by omega
        have hhalf : es'.length / 2 = i := by omega
        refine fun _ => ⟨j + 1, foldTop (ps.getD j 0) es', a, b, BitVec.ofNat 256 i, c', d', e',
          ?_, hjlt, ?_, fun k hk0 => ?_, ?_, hlen3, hk3⟩
        · rw [h22, BitVec.ofNat_add, hH]; rfl
        · rw [foldTop_length _ _ hmod, hhalf, hH]; rfl
        · rw [foldTop_length _ _ hmod, hhalf] at hk0
          rw [foldTop_getD _ _ _ (by omega) hmod, hhalf]
          exact hnew k hk0
        · rw [← hev, hdrop]
          refine (eval_foldTop _ _ _ ?_).symm
          rw [hl', List.length_drop, hH, pow_succ']
          rfl
      · yul_vars
        rename_i hc
        rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hiN, hHN] at hc
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w24 h24
        yul_run using henv
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w25 h25
        yul_run using henv
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w26 h26
        yul_run using henv
        refine usr_subLanes_spec ?_
        rw [one_one]
        yul_run using henv
        refine fun_mulPacked_spec ?_
        rw [one_one]
        yul_run using henv
        refine usr_addLanes_spec ?_
        rw [one_one]
        yul_run using henv
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        yul_run
        yul_vars
        rename_i w23 h23
        have e24 : w24 = packed (es'.getD i 0) := by rw [h24]; exact hold i (Nat.le_refl _) (by omega)
        have e25 : w25 = packed (es'.getD (i + H) 0) := by
          rw [h25, ← BitVec.ofNat_add]; exact hold (i + H) (by omega) (by omega)
        have e26 : w26 = packed (ps.getD j 0) := by
          have hq := elem_toNat (p := point) (j := j) (by omega)
          rw [h26, load_kept fun k h1 h2 => hk3 k (by omega), hpt.2.2 j (by rw [List.length_map]; exact hlt),
            List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map,
            List.getD_eq_getElem _ _ hlt]
        have hqi := elem_toNat (p := arr) (j := i) (by omega)
        refine fun _ => ⟨i + 1, w24, w25, w26, by rw [h23, BitVec.ofNat_add], hc, fun k hk0 => ?_,
          fun k hk1 hk2 => ?_, ?_, fun k hk0 => ?_⟩
        · by_cases hki : k = i
          · rw [hki, Machine.load_store, e24, e25, e26, subW_packed, mulW_packed, addW_packed]
          · have hqk := elem_toNat (p := arr) (j := k) (by omega)
            rw [Machine.load_store_ne _ _ (by omega)]
            exact hnew k (by omega)
        · have hqk := elem_toNat (p := arr) (j := k) (by omega)
          rw [Machine.load_store_ne _ _ (by omega)]
          exact hold k (by omega) hk2
        · rw [Machine.load_store_ne _ _ (by omega)]
          exact hlen3
        · rw [Machine.byte_store_ne _ _ (by omega)]
          exact hk3 k hk0
  · yul_vars
    rename_i _ _ _ _ _ h0 hc _ _
    rw [h0] at hc
    exact absurd hc (by decide)

set_option maxHeartbeats 3200000 in
/-- The same, in the copy the compiler specialized to base-field rows. -/
theorem foldLeaf_40869_tail (henv : env.self.funs = funs)
    {row len off width point ptr scr arr v13 v14 v15 : Word}
    {ps es : List EF} {Q : Flow → List Word → Machine → Prop}
    (hel : ∀ k, k < es.length → m.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (es.getD k 0))
    (hlen : m.load arr = width) (hes : es.length = width.toNat)
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hpa : point.toNat + 32 + 32 * ps.length ≤ arr.toNat)
    (ha : arr.toNat + 32 + 32 * width.toNat < 2 ^ 64)
    (h : ∀ l' m', l'.getD 6 0 = packed (evalMultilinearByEvals es ps) →
      width.toNat = 2 ^ ps.length → m'.load 64#256 = scr →
      (∀ i, i < arr.toNat → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q .next l' m') :
    SExecs R env (fun_foldLeaf_40869.body.drop 7)
      [row, len, off, width, point, ptr, 0, 0, 0, 0, 0, scr, arr, v13, v14, v15,
        0, 0, 0, 0, 0, 0, 0, 0] m Q := by
  simp only [fun_foldLeaf_40869, List.drop_succ_cons, List.drop_zero]
  yul_run using henv
  · yul_vars
    rename_i w19 w20 w21 w20b w22 h22 ht1 h19 h20 hnz h21 hgt h20b hz ht2 heq
    subst h22 h19
    have hn : (m.load point).toNat = ps.length := by rw [hpt.1, List.length_map]
    have hw : width = 1#256 <<< ps.length := by
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
        not_not, hlen, hn] at heq
      exact heq
    have hw0 : width ≠ 0 := by
      intro h0
      rw [h20, hlen, h0] at hnz
      exact hnz (by decide)
    have hn256 : ps.length < 256 := by
      by_contra hc
      refine hw0 (BitVec.eq_of_toNat_eq ?_)
      rw [hw, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_zero_of_dvd (by
        rw [show (1#256 : Word).toNat = 1 from rfl, Nat.one_mul]
        exact Nat.pow_dvd_pow 2 (by omega))
    have hwn : width.toNat = 2 ^ ps.length := by
      rw [hw, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
        Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hn256)
    refine SExecs.loop ?_
    refine STurns.inv (fun l m2 => ∃ (j : ℕ) (es' : List EF) (a b c d e f : Word),
        l = [row, len, off, width, point, ptr, 0, 0, 0, 0, 0, scr, arr, v13, v14, v15,
          BitVec.ofNat 256 (2 ^ (ps.length - j)), a, b, BitVec.ofNat 256 j, c, d, e, f] ∧
        j ≤ ps.length ∧ es'.length = 2 ^ (ps.length - j) ∧
        (∀ k, k < es'.length →
          m2.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (es'.getD k 0)) ∧
        evalMultilinearByEvals es' (ps.drop j) = evalMultilinearByEvals es ps ∧
        m2.load arr = width ∧ (∀ i, i < arr.toNat → m2.byte i = m.byte i)) ?_ ?_
    · refine ⟨0, es, w20b, w21, 0, 0, 0, 0, ?_, Nat.zero_le _, by rw [hes, hwn]; rfl, hel, rfl,
        hlen, fun _ _ => rfl⟩
      rw [hlen, Nat.sub_zero, ← hwn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rintro l m2 ⟨j, es', a, b, c, d, e, f, rfl, hj, hl', hel', hev, hlen', hk⟩
    have hpl : m2.load point = m.load point :=
      load_kept fun i h1 h2 => hk i (by omega)
    have hjn : (BitVec.ofNat 256 j : Word).toNat = j := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    yul_run using henv
    · yul_vars
      exact absurd ‹1#256 = 0› (by decide)
    · yul_vars
      rename_i _ _ hbrk
      rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
        hjn, hpl, hn] at hbrk
      have hjeq : j = ps.length := by omega
      subst hjeq
      rw [Nat.sub_self, pow_zero] at hl'
      refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
      rw [one_one]
      intro _ w hw
      yul_run
      yul_vars
      have e0 := hel' 0 (by omega)
      rw [show (BitVec.ofNat 256 0 <<< 5 : Word) = 0#256 from rfl, BitVec.add_zero] at e0
      refine h _ _ ?_ hwn (Machine.load_store _ _ _) fun i hi hni => ?_
      · show w = _
        rw [hw, e0, ← hev, List.drop_length]
        match es', hl' with
        | [x], _ => rfl
      · rw [Machine.byte_store_ne _ _ (by have := c64; omega)]
        exact hk i hi
    · yul_vars
      rename_i _ w19 w23 h23 _ hlt h19
      subst h23
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
        BitVec.lt_def, hjn, hpl, hn] at hlt
      obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ (ps.length - j - 1) := ⟨_, rfl⟩
      have h2H : 2 ^ (ps.length - j) = 2 * H := by
        rw [hH, ← pow_succ']; congr 1; omega
      have hH255 : H < 2 ^ 255 := by
        rw [hH]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have e19 : w19 = BitVec.ofNat 256 H := by
        refine BitVec.eq_of_toNat_eq ?_
        rw [h19, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow, h2H]
        omega
      subst e19
      have h2Hw : 2 * H ≤ width.toNat := by
        rw [hwn, ← h2H]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h2H] at hl'
      refine SExecs.loop ?_
      refine STurns.inv (fun l m3 => ∃ (i : ℕ) (c' d' e' : Word),
          l = [row, len, off, width, point, ptr, 0, 0, 0, 0, 0, scr, arr, v13, v14, v15,
            BitVec.ofNat 256 H, a, b, BitVec.ofNat 256 j, BitVec.ofNat 256 i, c', d', e'] ∧
          i ≤ H ∧
          (∀ k, k < i → m3.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) =
            packed (es'.getD k 0 + ps.getD j 0 * (es'.getD (k + H) 0 - es'.getD k 0))) ∧
          (∀ k, i ≤ k → k < 2 * H →
            m3.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (es'.getD k 0)) ∧
          m3.load arr = width ∧ (∀ i, i < arr.toNat → m3.byte i = m.byte i)) ?_ ?_
      · exact ⟨0, d, e, f, rfl, Nat.zero_le _, fun k hk0 => absurd hk0 (Nat.not_lt_zero _),
          fun k _ hk2 => hel' k (by omega), hlen', hk⟩
      rintro l m3 ⟨i, c', d', e', rfl, hi, hnew, hold, hlen3, hk3⟩
      have hiN : (BitVec.ofNat 256 i : Word).toNat = i := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hHN : (BitVec.ofNat 256 H : Word).toNat = H := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      yul_run using henv
      · yul_vars
        rename_i w22 hc h22
        rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hiN, hHN] at hc
        have hiH : i = H := by omega
        subst hiH
        have hjlt : j < ps.length := hlt
        have hdrop : ps.drop j = ps.getD j 0 :: ps.drop (j + 1) := by
          rw [List.getD_eq_getElem _ _ hjlt]; exact List.drop_eq_getElem_cons hjlt
        have hmod : es'.length % 2 = 0 := by omega
        have hhalf : es'.length / 2 = i := by omega
        refine fun _ => ⟨j + 1, foldTop (ps.getD j 0) es', a, b, BitVec.ofNat 256 i, c', d', e',
          ?_, hjlt, ?_, fun k hk0 => ?_, ?_, hlen3, hk3⟩
        · rw [h22, BitVec.ofNat_add, hH]; rfl
        · rw [foldTop_length _ _ hmod, hhalf, hH]; rfl
        · rw [foldTop_length _ _ hmod, hhalf] at hk0
          rw [foldTop_getD _ _ _ (by omega) hmod, hhalf]
          exact hnew k hk0
        · rw [← hev, hdrop]
          refine (eval_foldTop _ _ _ ?_).symm
          rw [hl', List.length_drop, hH, pow_succ']
          rfl
      · yul_vars
        rename_i hc
        rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hiN, hHN] at hc
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w24 h24
        yul_run using henv
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w25 h25
        yul_run using henv
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w26 h26
        yul_run using henv
        refine usr_subLanes_spec ?_
        rw [one_one]
        yul_run using henv
        refine fun_mulPacked_spec ?_
        rw [one_one]
        yul_run using henv
        refine usr_addLanes_spec ?_
        rw [one_one]
        yul_run using henv
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        yul_run
        yul_vars
        rename_i w23 h23
        have e24 : w24 = packed (es'.getD i 0) := by rw [h24]; exact hold i (Nat.le_refl _) (by omega)
        have e25 : w25 = packed (es'.getD (i + H) 0) := by
          rw [h25, ← BitVec.ofNat_add]; exact hold (i + H) (by omega) (by omega)
        have e26 : w26 = packed (ps.getD j 0) := by
          have hq := elem_toNat (p := point) (j := j) (by omega)
          rw [h26, load_kept fun k h1 h2 => hk3 k (by omega), hpt.2.2 j (by rw [List.length_map]; exact hlt),
            List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map,
            List.getD_eq_getElem _ _ hlt]
        have hqi := elem_toNat (p := arr) (j := i) (by omega)
        refine fun _ => ⟨i + 1, w24, w25, w26, by rw [h23, BitVec.ofNat_add], hc, fun k hk0 => ?_,
          fun k hk1 hk2 => ?_, ?_, fun k hk0 => ?_⟩
        · by_cases hki : k = i
          · rw [hki, Machine.load_store, e24, e25, e26, subW_packed, mulW_packed, addW_packed]
          · have hqk := elem_toNat (p := arr) (j := k) (by omega)
            rw [Machine.load_store_ne _ _ (by omega)]
            exact hnew k (by omega)
        · have hqk := elem_toNat (p := arr) (j := k) (by omega)
          rw [Machine.load_store_ne _ _ (by omega)]
          exact hold k (by omega) hk2
        · rw [Machine.load_store_ne _ _ (by omega)]
          exact hlen3
        · rw [Machine.byte_store_ne _ _ (by omega)]
          exact hk3 k hk0
  · yul_vars
    rename_i _ _ _ _ _ h0 hc _ _
    rw [h0] at hc
    exact absurd hc (by decide)

/-- An array stays where the bytes below a bound stay. -/
theorem arr_kept {m m' : Machine} {p : Word} {ws : List Word} {B : ℕ} (h : Arr m p ws)
    (hp : 96 ≤ p.toNat) (hB : p.toNat + 32 + 32 * ws.length ≤ B)
    (hk : ∀ i, i < B → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) : Arr m' p ws := by
  refine ⟨?_, h.2.1, fun j hj => ?_⟩
  · rw [load_kept fun i h1 h2 => hk i (by omega) (by omega)]; exact h.1
  · have hq := elem_toNat (p := p) (j := j) (by have := h.2.1; omega)
    rw [load_kept fun i h1 h2 => hk i (by omega) (by omega)]
    exact h.2.2 j hj

theorem baseRow_getD (cd : Array UInt8) (p n k : ℕ) (hk : k < n) :
    (baseRow cd p n).getD k 0 = EF.ofBase ((u32be cd (p + 4 * k) : ℕ) : F) := by
  unfold baseRow
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hk),
    List.getElem_map, List.getElem_range]

theorem extRow_getD (cd : Array UInt8) (p n k : ℕ) (hk : k < n) :
    (extRow cd p n).getD k 0 = extAt cd (p + 20 * k) := by
  unfold extRow
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hk),
    List.getElem_map, List.getElem_range]

/-- The word `foldLeaf` keeps of a base-field element read from the call's data. -/
theorem base_word (cd : Array UInt8) (q : ℕ) (h : u32be cd q < 2130706433) :
    wordOfBytes (readBytes cd q 32) &&& 115792089210356248756420345214020892766250353992003419616917011526809519390720#256 = packed (EF.ofBase ((u32be cd q : ℕ) : F)) := by
  have e := fromBase_packed ((u32be cd q : ℕ) : F)
  rw [← val_of_cast rfl, Nat.mod_eq_of_lt h] at e
  rw [← e]
  have ht := top_be cd q
  have hv := (wordOfBytes (readBytes cd q 32)).isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (115792089210356248756420345214020892766250353992003419616917011526809519390720#256 : Word).toNat = (2 ^ 32 - 1) * 2 ^ 224 from by decide, and_field,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, ht]
  omega

/-- A word's five lanes are the word, less its low 96 bits. -/
theorem top_lanes (v : Word) :
    (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256).toNat = lanes5 (ln v 0) (ln v 1) (ln v 2) (ln v 3) (ln v 4) := by
  have hv := v.isLt
  rw [BitVec.toNat_and, show (115792089237316195423570985008687907853269984665561335876943319670319585689600#256 : Word).toNat = (2 ^ 160 - 1) * 2 ^ 96 from by decide, and_field]
  unfold ln lanes5
  have e0 : v.toNat / 2 ^ (224 - 32 * 0) = v.toNat / 2 ^ 96 / 2 ^ 128 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have e1 : v.toNat / 2 ^ (224 - 32 * 1) = v.toNat / 2 ^ 96 / 2 ^ 96 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have e2 : v.toNat / 2 ^ (224 - 32 * 2) = v.toNat / 2 ^ 96 / 2 ^ 64 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have e3 : v.toNat / 2 ^ (224 - 32 * 3) = v.toNat / 2 ^ 96 / 2 ^ 32 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have e4 : v.toNat / 2 ^ (224 - 32 * 4) = v.toNat / 2 ^ 96 := rfl
  rw [e0, e1, e2, e3, e4]
  have ht : v.toNat / 2 ^ 96 < 2 ^ 160 := by omega
  generalize v.toNat / 2 ^ 96 = t at ht
  omega

/-- The word `foldLeaf` keeps of an extension element read from the call's data. -/
theorem ext_word (cd : Array UInt8) (q : ℕ) (h : ∀ i, i < 5 → u32be cd (q + 4 * i) < 2130706433) :
    wordOfBytes (readBytes cd q 32) &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256 = packed (extAt cd q) := by
  have hc : ∀ i, i < 5 → (((u32be cd (q + 4 * i) : ℕ) : F)).val = u32be cd (q + 4 * i) :=
    fun i hi => (val_of_cast rfl).symm.trans (Nat.mod_eq_of_lt (h i hi))
  apply BitVec.eq_of_toNat_eq
  rw [top_lanes, packed_lanes, ln_cd cd q 0 (by norm_num), ln_cd cd q 1 (by norm_num),
    ln_cd cd q 2 (by norm_num), ln_cd cd q 3 (by norm_num), ln_cd cd q 4 (by norm_num)]
  simp only [extAt]
  rw [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num),
    hc 4 (by norm_num)]

set_option maxHeartbeats 3200000 in
/-- `foldLeaf` of a row of base-field elements of any other width: the Lean verifier's fold of the
row at the point, in memory that is as it was below the free pointer. A row that holds a number
that is not an element makes it revert. -/
theorem fun_foldLeaf_base (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {row len off width point leaf ptr : Word} {ps : List EF}
    {Q : List Word → Machine → Prop} (hleaf : leaf ≠ 0)
    (h16 : width ≠ 16#256) (h32 : width ≠ 32#256)
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hpf : point.toNat + 32 + 32 * ps.length ≤ free m)
    (hrow : row.toNat + off.toNat + 4 * width.toNat ≤ 2 ^ 256)
    (h : ∀ m', width.toNat = 2 ^ ps.length → m'.load 64#256 = m.load 64#256 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [packed (evalMultilinearByEvals
        (baseRow env.calldata (row.toNat + off.toNat) width.toNat) ps)] m') :
    SCall R env fun_foldLeaf [row, len, off, width, point, leaf, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  · yul_vars
    rename_i hc
    rw [bool_ne_zero, decide_eq_true_iff] at hc
    exact absurd hc h16
  · yul_vars
    rename_i _ hc
    rw [bool_ne_zero, decide_eq_true_iff] at hc
    exact absurd hc h32
  · yul_vars
    rename_i _ scr hscr _ _
    subst hscr
    refine allocate_zero_spec henv hcd hf fun m0 hF hF64 => ?_
    rw [one_one]
    intro arr harr
    subst harr
    yul_run using henv
    · yul_vars
      rename_i w14 _ _ _ _ h14 hc
      rw [h14, bool_ne_zero, decide_eq_true_iff] at hc
      exact absurd hc hleaf
    · yul_vars
      rename_i w14 w16a h16a w16 h16 h14 hc
      subst h16
      have h14' := h14.symm
      subst h14'
      have hfm : free m = (m.load 64#256).toNat := rfl
      have hFf := hF.free
      refine SExecs.loop ?_
      refine STurns.inv (fun l m1 => ∃ (i : ℕ) (a b : Word),
          l = [row, len, off, width, point, leaf, ptr, 0, 0, 0, 0, 0, m.load 64#256,
            m.load 64#256, leaf, 0, BitVec.ofNat 256 i, a, b, 0, 0, 0, 0, 0, 0, 0, 0] ∧
          i ≤ width.toNat ∧
          (∀ k, k < i → m1.load (m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256) =
            packed (EF.ofBase ((u32be env.calldata (row.toNat + off.toNat + 4 * k) : ℕ) : F))) ∧
          m1.load (m.load 64#256) = width ∧
          (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m1.byte i = m.byte i)) ?_ ?_
      · exact ⟨0, 0, 0, rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _), hF.len,
          hF.kept⟩
      rintro l m1 ⟨i, a, b, rfl, hi, hel, hlen1, hk1⟩
      have hiN : (BitVec.ofNat 256 i : Word).toNat = i := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := width.isLt; omega)
      iterate 4 yul_step
      · rename_i hc
        yul_vars
        rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hiN] at hc
        have hiw : i = width.toNat := by omega
        subst hiw
        rw [andThen_next]
        refine SExecs.nil ?_
        rw [andThen_next]
        refine foldLeaf_tail henv (ps := ps)
          (es := baseRow env.calldata (row.toNat + off.toNat) width.toNat) (fun k hk => ?_) hlen1
          (baseRow_length _ _ _)
          (arr_kept hpt hp96 (by rw [List.length_map]; exact hpf) hk1) hp96
          (by rw [← hfm]; exact hpf) (by omega) fun l' m' h7 hw h64 hkept => ?_
        · rw [baseRow_length] at hk
          rw [baseRow_getD _ _ _ _ hk]
          exact hel k hk
        · show Q [l'.getD 7 0] m'
          rw [h7]
          exact h m' hw h64 fun k hk hn => (hkept k (by omega) hn).trans (hk1 k hk hn)
      · yul_run using henv
        yul_vars
        rename_i w17 w18 hc h17 h18 hlt
        rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hiN] at hc
        have haddr : (row + off + BitVec.ofNat 256 i <<< 2).toNat =
            row.toNat + off.toNat + 4 * i := by
          have e2 : (BitVec.ofNat 256 i <<< 2 : Word).toNat = 4 * i := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hiN]; omega
          rw [BitVec.toNat_add, BitVec.toNat_add, e2]; omega
        rw [haddr] at h17
        have hu : u32be env.calldata (row.toNat + off.toNat + 4 * i) < 2130706433 := by
          rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
            not_not, BitVec.lt_def, h18, h17, top_be] at hlt
          exact hlt
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        yul_run
        yul_vars
        rename_i w16 h16
        have hqi := elem_toNat (p := m.load 64#256) (j := i) (by omega)
        refine fun _ => ⟨i + 1, w17, w18, by rw [h16, BitVec.ofNat_add], hc, fun k hk0 => ?_, ?_,
          fun k hk0 hn => ?_⟩
        · by_cases hki : k = i
          · rw [hki, Machine.load_store, h17, base_word _ _ hu]
          · have hqk := elem_toNat (p := m.load 64#256) (j := k) (by omega)
            rw [Machine.load_store_ne _ _ (by omega)]
            exact hel k (by omega)
        · rw [Machine.load_store_ne _ _ (by omega)]
          exact hlen1
        · rw [Machine.byte_store_ne _ _ (by omega)]
          exact hk1 k hk0 hn

set_option maxHeartbeats 3200000 in
/-- `foldLeaf` of a row of extension elements of any other width, where the row's numbers are
elements (the Merkle decoder checks them): the Lean verifier's fold of the row at the point. -/
theorem fun_foldLeaf_ext (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {row len off width point ptr : Word} {ps : List EF}
    {Q : List Word → Machine → Prop}
    (h16 : width ≠ 16#256) (h32 : width ≠ 32#256)
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hpf : point.toNat + 32 + 32 * ps.length ≤ free m)
    (hrow : row.toNat + off.toNat + 20 * width.toNat ≤ 2 ^ 256)
    (hok : rowOk env.calldata (row.toNat + off.toNat) (5 * width.toNat))
    (h : ∀ m', width.toNat = 2 ^ ps.length → m'.load 64#256 = m.load 64#256 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [packed (evalMultilinearByEvals
        (extRow env.calldata (row.toNat + off.toNat) width.toNat) ps)] m') :
    SCall R env fun_foldLeaf [row, len, off, width, point, 0#256, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  · yul_vars
    rename_i hc
    rw [bool_ne_zero, decide_eq_true_iff] at hc
    exact absurd hc h16
  · yul_vars
    rename_i _ hc
    rw [bool_ne_zero, decide_eq_true_iff] at hc
    exact absurd hc h32
  · yul_vars
    rename_i _ scr hscr _ _
    subst hscr
    refine allocate_zero_spec henv hcd hf fun m0 hF hF64 => ?_
    rw [one_one]
    intro arr harr
    subst harr
    yul_run using henv
    · yul_vars
      rename_i w14 w15a h15a w15 h15 h14 hc
      subst h15 h14
      have hfm : free m = (m.load 64#256).toNat := rfl
      have hFf := hF.free
      refine SExecs.loop ?_
      refine STurns.inv (fun l m1 => ∃ (i : ℕ),
          l = [row, len, off, width, point, 0#256, ptr, 0, 0, 0, 0, 0, m.load 64#256,
            m.load 64#256, 0#256, BitVec.ofNat 256 i, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
          i ≤ width.toNat ∧
          (∀ k, k < i → m1.load (m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256) =
            packed (extAt env.calldata (row.toNat + off.toNat + 20 * k))) ∧
          m1.load (m.load 64#256) = width ∧
          (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m1.byte i = m.byte i)) ?_ ?_
      · exact ⟨0, rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _), hF.len, hF.kept⟩
      rintro l m1 ⟨i, rfl, hi, hel, hlen1, hk1⟩
      have hiN : (BitVec.ofNat 256 i : Word).toNat = i := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := width.isLt; omega)
      iterate 4 yul_step
      · rename_i hc
        yul_vars
        rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hiN] at hc
        have hiw : i = width.toNat := by omega
        subst hiw
        rw [andThen_next]
        refine SExecs.nil ?_
        rw [andThen_next]
        refine foldLeaf_tail henv (ps := ps)
          (es := extRow env.calldata (row.toNat + off.toNat) width.toNat) (fun k hk => ?_) hlen1
          (extRow_length _ _ _)
          (arr_kept hpt hp96 (by rw [List.length_map]; exact hpf) hk1) hp96
          (by rw [← hfm]; exact hpf) (by omega) fun l' m' h7 hw h64 hkept => ?_
        · rw [extRow_length] at hk
          rw [extRow_getD _ _ _ _ hk]
          exact hel k hk
        · show Q [l'.getD 7 0] m'
          rw [h7]
          exact h m' hw h64 fun k hk hn => (hkept k (by omega) hn).trans (hk1 k hk hn)
      · yul_run using henv
        yul_vars
        rename_i hlt
        rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hiN] at hlt
        have haddr : (row + off + BitVec.ofNat 256 i * 20#256).toNat =
            row.toNat + off.toNat + 20 * i := by
          have e2 : (BitVec.ofNat 256 i * 20#256 : Word).toNat = 20 * i := by
            rw [BitVec.toNat_mul, hiN]
            show i * 20 % 2 ^ 256 = _
            omega
          rw [BitVec.toNat_add, BitVec.toNat_add, e2]; omega
        rw [haddr]
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        yul_run
        yul_vars
        rename_i w15 h15
        have hqi := elem_toNat (p := m.load 64#256) (j := i) (by omega)
        refine fun _ => ⟨i + 1, by rw [h15, BitVec.ofNat_add], hlt, fun k hk0 => ?_, ?_,
          fun k hk0 hn => ?_⟩
        · by_cases hki : k = i
          · rw [hki, Machine.load_store]
            refine ext_word _ _ fun t ht => ?_
            have hu := hok (5 * i + t) (by omega)
            rw [show row.toNat + off.toNat + 4 * (5 * i + t) =
              row.toNat + off.toNat + 20 * i + 4 * t from by omega] at hu
            exact hu
          · have hqk := elem_toNat (p := m.load 64#256) (j := k) (by omega)
            rw [Machine.load_store_ne _ _ (by omega)]
            exact hel k (by omega)
        · rw [Machine.load_store_ne _ _ (by omega)]
          exact hlen1
        · rw [Machine.byte_store_ne _ _ (by omega)]
          exact hk1 k hk0 hn
    · yul_vars
      rename_i w14 _ _ _ _ h14 hc
      rw [h14] at hc
      exact absurd hc (by decide)

set_option maxHeartbeats 3200000 in
/-- The specialized `foldLeaf`, of any other width. -/
theorem fun_foldLeaf_40869_base (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {row len off width point ptr : Word} {ps : List EF}
    {Q : List Word → Machine → Prop}
    (h16 : width ≠ 16#256) (h32 : width ≠ 32#256)
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hpf : point.toNat + 32 + 32 * ps.length ≤ free m)
    (hrow : row.toNat + off.toNat + 4 * width.toNat ≤ 2 ^ 256)
    (h : ∀ m', width.toNat = 2 ^ ps.length → m'.load 64#256 = m.load 64#256 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [packed (evalMultilinearByEvals
        (baseRow env.calldata (row.toNat + off.toNat) width.toNat) ps)] m') :
    SCall R env fun_foldLeaf_40869 [row, len, off, width, point, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf_40869, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  · yul_vars
    rename_i hc
    rw [bool_ne_zero, decide_eq_true_iff] at hc
    exact absurd hc h16
  · yul_vars
    rename_i _ hc
    rw [bool_ne_zero, decide_eq_true_iff] at hc
    exact absurd hc h32
  · yul_vars
    rename_i _ scr hscr _ _
    subst hscr
    refine allocate_zero_spec henv hcd hf fun m0 hF hF64 => ?_
    rw [one_one]
    intro arr harr
    subst harr
    yul_run using henv
    · yul_vars
      rename_i w13a h13a w13 h13
      subst h13
      have hfm : free m = (m.load 64#256).toNat := rfl
      have hFf := hF.free
      refine SExecs.loop ?_
      refine STurns.inv (fun l m1 => ∃ (i : ℕ) (a b : Word),
          l = [row, len, off, width, point, ptr, 0, 0, 0, 0, 0, m.load 64#256,
            m.load 64#256, BitVec.ofNat 256 i, a, b, 0, 0, 0, 0, 0, 0, 0, 0] ∧
          i ≤ width.toNat ∧
          (∀ k, k < i → m1.load (m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256) =
            packed (EF.ofBase ((u32be env.calldata (row.toNat + off.toNat + 4 * k) : ℕ) : F))) ∧
          m1.load (m.load 64#256) = width ∧
          (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m1.byte i = m.byte i)) ?_ ?_
      · exact ⟨0, 0, 0, rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _), hF.len,
          hF.kept⟩
      rintro l m1 ⟨i, a, b, rfl, hi, hel, hlen1, hk1⟩
      have hiN : (BitVec.ofNat 256 i : Word).toNat = i := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := width.isLt; omega)
      iterate 4 yul_step
      · rename_i hc
        yul_vars
        rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hiN] at hc
        have hiw : i = width.toNat := by omega
        subst hiw
        rw [andThen_next]
        refine foldLeaf_40869_tail henv (ps := ps)
          (es := baseRow env.calldata (row.toNat + off.toNat) width.toNat) (fun k hk => ?_) hlen1
          (baseRow_length _ _ _)
          (arr_kept hpt hp96 (by rw [List.length_map]; exact hpf) hk1) hp96
          (by rw [← hfm]; exact hpf) (by omega) fun l' m' h7 hw h64 hkept => ?_
        · rw [baseRow_length] at hk
          rw [baseRow_getD _ _ _ _ hk]
          exact hel k hk
        · show Q [l'.getD 6 0] m'
          rw [h7]
          exact h m' hw h64 fun k hk hn => (hkept k (by omega) hn).trans (hk1 k hk hn)
      · yul_run using henv
        yul_vars
        rename_i w17 w18 hc h17 h18 hlt
        rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hiN] at hc
        have haddr : (row + off + BitVec.ofNat 256 i <<< 2).toNat =
            row.toNat + off.toNat + 4 * i := by
          have e2 : (BitVec.ofNat 256 i <<< 2 : Word).toNat = 4 * i := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hiN]; omega
          rw [BitVec.toNat_add, BitVec.toNat_add, e2]; omega
        rw [haddr] at h17
        have hu : u32be env.calldata (row.toNat + off.toNat + 4 * i) < 2130706433 := by
          rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
            not_not, BitVec.lt_def, h18, h17, top_be] at hlt
          exact hlt
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        yul_run
        yul_vars
        rename_i w13 h13
        have hqi := elem_toNat (p := m.load 64#256) (j := i) (by omega)
        refine fun _ => ⟨i + 1, w17, w18, by rw [h13, BitVec.ofNat_add], hc, fun k hk0 => ?_, ?_,
          fun k hk0 hn => ?_⟩
        · by_cases hki : k = i
          · rw [hki, Machine.load_store, h17, base_word _ _ hu]
          · have hqk := elem_toNat (p := m.load 64#256) (j := k) (by omega)
            rw [Machine.load_store_ne _ _ (by omega)]
            exact hel k (by omega)
        · rw [Machine.load_store_ne _ _ (by omega)]
          exact hlen1
        · rw [Machine.byte_store_ne _ _ (by omega)]
          exact hk1 k hk0 hn

/-! ## The weights in the memory, and `foldLeaf` whatever the width -/

theorem shl5 (i : ℕ) : (BitVec.ofNat 256 i <<< 5 : Word) = BitVec.ofNat 256 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem dim4E_length (p0 p1 p2 p3 : EF) : (dim4E p0 p1 p2 p3).length = 16 := rfl

/-- The words `computeDim4EqWeights` leaves are the point's weights. -/
theorem dim4_src {m : Machine} {src : Word} {p0 p1 p2 p3 : EF}
    (hsrc : ∀ i, i < 16 → m.load (src + BitVec.ofNat 256 (32 * i)) =
      (dim4W (packed p0) (packed p1) (packed p2) (packed p3)).getD i 0) (i : ℕ) (hi : i < 16) :
    m.load (src + BitVec.ofNat 256 i <<< 5) = packed ((dim4E p0 p1 p2 p3).getD i 0) := by
  rw [shl5 i, hsrc i hi, dim4W_packed,
    List.getD_eq_getElem _ _ (by rw [List.length_map, dim4E_length]; exact hi), List.getElem_map,
    List.getD_eq_getElem _ _ (by rw [dim4E_length]; exact hi)]

/-- `prepareRowWeights` after `computeDim4EqWeights`: the point's weights, laid out for rows of
extension elements. -/
theorem rowW_of {m1 m2 : Machine} {src ptr : Word} {p0 p1 p2 p3 : EF}
    (hsrc : ∀ i, i < 16 → m1.load (src + BitVec.ofNat 256 (32 * i)) =
      (dim4W (packed p0) (packed p1) (packed p2) (packed p3)).getD i 0)
    (hrow : ∀ i, i < 16 →
      m2.load (ptr + BitVec.ofNat 256 (96 * i)) = rowLo (m1.load (src + BitVec.ofNat 256 i <<< 5)) ∧
      m2.load (ptr + BitVec.ofNat 256 (96 * i) + 32#256) =
        rowHi (m1.load (src + BitVec.ofNat 256 i <<< 5)) ∧
      m2.load (ptr + BitVec.ofNat 256 (96 * i) + 64#256) =
        rowLo (m1.load (src + BitVec.ofNat 256 i <<< 5)) +
          rowHi (m1.load (src + BitVec.ofNat 256 i <<< 5))) :
    RowW m2 ptr p0 p1 p2 p3 := by
  intro j hj
  have h := hrow j hj
  rw [dim4_src hsrc j hj] at h
  match j, hj, h with
  | 0, _, h => simp only [Nat.reduceMul, BitVec.add_zero] at h; exact h
  | 1, _, h => simp only [Nat.reduceMul] at h; exact h
  | 2, _, h => simp only [Nat.reduceMul] at h; exact h
  | 3, _, h => simp only [Nat.reduceMul] at h; exact h
  | 4, _, h => simp only [Nat.reduceMul] at h; exact h
  | 5, _, h => simp only [Nat.reduceMul] at h; exact h
  | 6, _, h => simp only [Nat.reduceMul] at h; exact h
  | 7, _, h => simp only [Nat.reduceMul] at h; exact h
  | 8, _, h => simp only [Nat.reduceMul] at h; exact h
  | 9, _, h => simp only [Nat.reduceMul] at h; exact h
  | 10, _, h => simp only [Nat.reduceMul] at h; exact h
  | 11, _, h => simp only [Nat.reduceMul] at h; exact h
  | 12, _, h => simp only [Nat.reduceMul] at h; exact h
  | 13, _, h => simp only [Nat.reduceMul] at h; exact h
  | 14, _, h => simp only [Nat.reduceMul] at h; exact h
  | 15, _, h => simp only [Nat.reduceMul] at h; exact h
  | j + 16, hj, _ => exact absurd hj (by omega)

/-- `prepareBaseRadix80` after `computeDim4EqWeights`: the point's weights, laid out for rows of
base-field elements. -/
theorem radW_of {m1 m2 : Machine} {src ptr : Word} {p0 p1 p2 p3 : EF}
    (hsrc : ∀ i, i < 16 → m1.load (src + BitVec.ofNat 256 (32 * i)) =
      (dim4W (packed p0) (packed p1) (packed p2) (packed p3)).getD i 0)
    (hrad : ∀ i, i < 16 →
      m2.load (ptr + BitVec.ofNat 256 (64 * i)) = radLo (m1.load (src + BitVec.ofNat 256 i <<< 5)) ∧
      m2.load (ptr + BitVec.ofNat 256 (64 * i) + 32#256) =
        radHi (m1.load (src + BitVec.ofNat 256 i <<< 5))) :
    RadW m2 ptr p0 p1 p2 p3 := by
  intro j hj
  have h := hrad j hj
  rw [dim4_src hsrc j hj] at h
  match j, hj, h with
  | 0, _, h => simp only [Nat.reduceMul, BitVec.add_zero] at h; exact h
  | 1, _, h => simp only [Nat.reduceMul] at h; exact h
  | 2, _, h => simp only [Nat.reduceMul] at h; exact h
  | 3, _, h => simp only [Nat.reduceMul] at h; exact h
  | 4, _, h => simp only [Nat.reduceMul] at h; exact h
  | 5, _, h => simp only [Nat.reduceMul] at h; exact h
  | 6, _, h => simp only [Nat.reduceMul] at h; exact h
  | 7, _, h => simp only [Nat.reduceMul] at h; exact h
  | 8, _, h => simp only [Nat.reduceMul] at h; exact h
  | 9, _, h => simp only [Nat.reduceMul] at h; exact h
  | 10, _, h => simp only [Nat.reduceMul] at h; exact h
  | 11, _, h => simp only [Nat.reduceMul] at h; exact h
  | 12, _, h => simp only [Nat.reduceMul] at h; exact h
  | 13, _, h => simp only [Nat.reduceMul] at h; exact h
  | 14, _, h => simp only [Nat.reduceMul] at h; exact h
  | 15, _, h => simp only [Nat.reduceMul] at h; exact h
  | j + 16, hj, _ => exact absurd hj (by omega)

/-- The weights prepared for rows of extension elements folded at a point: for four coordinates
the point's, for five those of all but the first, otherwise none. -/
def PrepRow (m : Machine) (ptr : Word) (ps : List EF) : Prop :=
  (∀ p0 p1 p2 p3, ps = [p0, p1, p2, p3] → RowW m ptr p0 p1 p2 p3) ∧
    ∀ p0 p1 p2 p3 p4, ps = [p0, p1, p2, p3, p4] → RowW m ptr p1 p2 p3 p4

/-- `foldLeaf` of a row of extension elements, whatever the width: the Lean verifier's fold of
the row at the point. -/
theorem fun_foldLeaf_ext_any (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {row len off width point ptr : Word} {ps : List EF}
    {Q : List Word → Machine → Prop}
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hpf : point.toNat + 32 + 32 * ps.length ≤ free m)
    (hw : width.toNat = 2 ^ ps.length) (hprep : PrepRow m ptr ps)
    (hrow : row.toNat + len.toNat < 2 ^ 256) (hoff : off.toNat + 20 * width.toNat ≤ len.toNat)
    (hok : rowOk env.calldata (row.toNat + off.toNat) (5 * width.toNat))
    (h : ∀ m', m'.load 64#256 = m.load 64#256 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [packed (evalMultilinearByEvals
        (extRow env.calldata (row.toNat + off.toNat) width.toNat) ps)] m') :
    SCall R env fun_foldLeaf [row, len, off, width, point, 0#256, ptr] m Q := by
  by_cases h4 : ps.length = 4
  · have hw16 : width = 16#256 := BitVec.eq_of_toNat_eq (by rw [hw, h4]; rfl)
    subst hw16
    match ps, h4 with
    | [p0, p1, p2, p3], _ =>
      exact fun_foldLeaf_ext16 henv (hprep.1 p0 p1 p2 p3 rfl) hrow fun _ => h m rfl fun _ _ _ => rfl
  by_cases h5 : ps.length = 5
  · have hw32 : width = 32#256 := BitVec.eq_of_toNat_eq (by rw [hw, h5]; rfl)
    subst hw32
    match ps, h5 with
    | [p0, p1, p2, p3, p4], _ =>
      have hx : m.load (point + 32#256) = packed p0 := by
        have e := hpt.2.2 0 (by simp)
        rw [show (BitVec.ofNat 256 0 <<< 5 : Word) = 0#256 from rfl, BitVec.add_zero] at e
        exact e
      exact fun_foldLeaf_ext32 henv (hprep.2 p0 p1 p2 p3 p4 rfl) hx hrow
        fun _ => h m rfl fun _ _ _ => rfl
  · have h16 : width ≠ 16#256 := fun e => h4 (by
      rw [e] at hw
      exact (Nat.pow_right_injective (Nat.le_refl 2) (hw.symm.trans (by rfl : (16#256 : Word).toNat = 2 ^ 4))))
    have h32 : width ≠ 32#256 := fun e => h5 (by
      rw [e] at hw
      exact (Nat.pow_right_injective (Nat.le_refl 2) (hw.symm.trans (by rfl : (32#256 : Word).toNat = 2 ^ 5))))
    exact fun_foldLeaf_ext henv hcd hf h16 h32 hpt hp96 hpf (by omega) hok fun m' _ => h m'

end ZkEvm
