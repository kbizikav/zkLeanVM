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

end ZkEvm
