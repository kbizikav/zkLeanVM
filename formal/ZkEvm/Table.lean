module

public import ZkEvm.Sumcheck

@[expose] public section

/-!
# The table of the eq polynomial

`eqTable` of the contracts fills a new array with the Lean verifier's `evalEq` of the first
`count` coordinates of a point: one coordinate a turn, each element replaced by two, from the
top of the table down so that the table is doubled in place.

`evaluateBaseHypercube` is the inner product of base-field values with the `eq` table of a
point (`Verifier.dotProduct (evalEq point) values`, the values' multilinear extension at the
point).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

/-- Where the two elements each element of a list is replaced by are. -/
theorem getD_flatMap_pair (f g : EF → EF) : ∀ (l : List EF) (a : ℕ), a < l.length →
    (l.flatMap fun v => [f v, g v]).getD (2 * a) 0 = f (l.getD a 0) ∧
      (l.flatMap fun v => [f v, g v]).getD (2 * a + 1) 0 = g (l.getD a 0)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => ⟨rfl, rfl⟩
  | x :: l, a + 1, h => by
    have := getD_flatMap_pair f g l a (Nat.lt_of_succ_lt_succ h)
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 from by ring, List.flatMap_cons]
    exact this

/-- Each element replaced by two: twice the length. -/
theorem length_flatMap_pair (f g : EF → EF) : ∀ (l : List EF),
    (l.flatMap fun v => [f v, g v]).length = 2 * l.length
  | [] => rfl
  | x :: l => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      length_flatMap_pair f g l]
    omega

/-- The table of one more coordinate: each element times `1 - p` and times `p`. -/
theorem evalEq_take_succ {ps : List EF} {i : ℕ} (h : i < ps.length) :
    evalEq (ps.take (i + 1)) =
      (evalEq (ps.take i)).flatMap fun v => [v * (1 - ps.getD i 0), v * ps.getD i 0] := by
  rw [List.take_succ_eq_append_getElem h, evalEq, List.foldl_append, List.getD_eq_getElem _ _ h]
  rfl

/-- The table of `n` coordinates has `2 ^ n` elements. -/
theorem evalEq_length (l : List EF) : (evalEq l).length = 2 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [evalEq, List.foldl_append] at *
    show (List.flatMap _ _).length = _
    rw [length_flatMap_pair, ih, List.length_append, List.length_singleton, pow_succ]
    omega

/-- A shift by one is a doubling. -/
theorem shl1 (j : ℕ) : (BitVec.ofNat 256 j <<< 1 : Word) = BitVec.ofNat 256 (2 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `x + 1 - 1`. -/
theorem add_one_not (x : Word) : x + 1#256 + ~~~0#256 = x := by
  bv_omega

/-- `x + 2 - 1`. -/
theorem add_two_not (x : Word) : x + 2#256 + ~~~0#256 = x + 1#256 := by
  bv_omega

/-- `x + 2 - 2`. -/
theorem add_two_back (x : Word) :
    x + 2#256 + 115792089237316195423570985008687907853269984665640564039457584007913129639934#256 = x := by
  bv_omega

/-- An element of a list of packed elements. -/
theorem getD_map_packed {l : List EF} {j : ℕ} (h : j < l.length) :
    (l.map packed).getD j 0 = packed (l.getD j 0) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map,
    List.getD_eq_getElem _ _ h]

/-- What the table's stores leave: its length, the free pointer, the memory below the table. -/
def TabFr (m m0 m1 : Machine) (n : Word) : Prop :=
  m1.load (m.load 64#256) = n ∧ m1.load 64#256 = m0.load 64#256 ∧
    ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m1.byte b = m.byte b

/-- A store of an element of the table keeps `TabFr`. -/
theorem TabFr.store {m m0 m1 : Machine} {n : Word} (v : Word) {a : ℕ}
    (h : TabFr m m0 m1 n) (hf : 128 ≤ free m) (ha : free m + 32 * a + 32 < 2 ^ 64) :
    TabFr m m0 (m1.store (m.load 64#256 + BitVec.ofNat 256 a <<< 5 + 32#256) v) n := by
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hq := elem_toNat (p := m.load 64#256) (j := a) (by omega)
  exact ⟨(Machine.load_store_ne _ _ (by omega)).trans h.1,
    (Machine.load_store_ne _ _ (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega)).trans h.2.1,
    fun b hb hn => (Machine.byte_store_ne _ _ (by omega)).trans (h.2.2 b hb hn)⟩

/-- A store of an element of an array leaves its other elements. -/
theorem load_store_elem (M : Machine) {O : Word} (v : Word) {a b : ℕ}
    (ha : O.toNat + 32 * a + 32 < 2 ^ 64) (hb : O.toNat + 32 * b + 32 < 2 ^ 64) (hab : a ≠ b) :
    (M.store (O + BitVec.ofNat 256 a <<< 5 + 32#256) v).load
      (O + BitVec.ofNat 256 b <<< 5 + 32#256) = M.load (O + BitVec.ofNat 256 b <<< 5 + 32#256) :=
  Machine.load_store_ne _ _ (by rw [elem_toNat ha, elem_toNat hb]; omega)

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

set_option maxHeartbeats 1600000 in
/-- `eqTable`: a new array holds `evalEq` of the first `count` coordinates of the point; the
memory below it is as it was. It reverts unless `count < 32` and the point has `count`
coordinates. -/
theorem fun_eqTable_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {point count : Word} {ps : List EF} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (hA : Arr m point (ps.map packed))
    (hp : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * ps.length ≤ free m)
    (h : count.toNat < 32 → count.toNat ≤ ps.length → ∀ m',
      Arr m' (m.load 64#256) ((evalEq (ps.take count.toNat)).map packed) →
      free m' = free m + 32 + 32 * 2 ^ count.toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_eqTable [point, count] m Q := by
  obtain ⟨hlen, hfit, hel⟩ := hA
  rw [List.length_map] at hlen hfit
  refine SCall.intro ?_
  simp only [fun_eqTable, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  all_goals yul_vars
  · rename_i w3 h3 w4 w5a h5a w5 w3b h3b w4b h4 hnz h5 _ h4b hz
    have h5' := h5.symm
    subst h3 h5a h3b h5' h4b
    rw [h4, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, show (32#256 : Word).toNat = 32 from rfl] at hnz
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hlen, Nat.not_lt] at hz
    have hN : (1#256 <<< count.toNat : Word).toNat = 2 ^ count.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
        Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hNle : 2 ^ count.toNat ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    refine allocate_zero_spec henv hcd hf fun m0 hF hF64 => ?_
    rw [one_one]
    intro w hw
    subst hw
    yul_run using henv
    yul_vars
    refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    rename_i _ _ w6 h6 w7a w7 h7a h7
    subst h6 h7a h7
    have hfm : free m = (m.load 64#256).toNat := rfl
    have hFf := hF.free
    rw [hN] at hFf
    have hT0 : TabFr m m0 (m0.store (m.load 64#256 + 32#256)
        26959946667150639794667015087019630673637144422540572481103610249216#256) (1#256 <<< count.toNat) := by
      have := TabFr.store (m1 := m0) (a := 0) (n := 1#256 <<< count.toNat)
        26959946667150639794667015087019630673637144422540572481103610249216#256
        ⟨hF.len, rfl, hF.kept⟩ hf (by omega)
      rw [elemAddr] at this
      exact this
    have hE0 : (m0.store (m.load 64#256 + 32#256)
        26959946667150639794667015087019630673637144422540572481103610249216#256).load
        (m.load 64#256 + BitVec.ofNat 256 0 <<< 5 + 32#256) = packed 1 := by
      rw [elemAddr, packed_one]
      exact Machine.load_store _ _ _
    generalize m0.store (m.load 64#256 + 32#256)
        26959946667150639794667015087019630673637144422540572481103610249216#256 = ma at *
    generalize Evm.bool (decide (Evm.bool (decide (m.load point < count)) = 0)) = W4
    have hpl : ∀ (m1 : Machine), TabFr m m0 m1 (1#256 <<< count.toNat) → ∀ i, i < ps.length →
        (m1.load point).toNat = ps.length ∧
        m1.load (point + BitVec.ofNat 256 i <<< 5 + 32#256) = packed (ps.getD i 0) := by
      intro m1 hT i hi
      have hq := elem_toNat (p := point) (j := i) (by omega)
      refine ⟨by rw [load_kept fun b h1 h2 => hT.2.2 b (by omega) (by omega)]; exact hlen, ?_⟩
      rw [load_kept fun b h1 h2 => hT.2.2 b (by omega) (by omega),
        hel i (by rw [List.length_map]; exact hi),
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (i : ℕ) (w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 : Word),
      l = [point, count, m.load 64#256, 0#256, W4, count, BitVec.ofNat 256 (2 ^ i),
        BitVec.ofNat 256 i, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18] ∧
      i ≤ count.toNat ∧
      (∀ idx, idx < 2 ^ i → m1.load (m.load 64#256 + BitVec.ofNat 256 idx <<< 5 + 32#256) =
        packed ((evalEq (ps.take i)).getD idx 0)) ∧ TabFr m m0 m1 (1#256 <<< count.toNat)) ?_ ?_
    · refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, rfl, Nat.zero_le _, fun idx hidx => ?_, hT0⟩
      obtain rfl : idx = 0 := by omega
      exact hE0
    rintro l m1 ⟨i, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, rfl, hi, hTab, hT1⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i hx
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hx
      have hic : i = count.toNat := by omega
      subst hic
      have hlenT : (evalEq (ps.take count.toNat)).length = 2 ^ count.toNat := by
        rw [evalEq_length, List.length_take, Nat.min_eq_left hz]
      have hfree1 : free m1 = free m + 32 + 32 * 2 ^ count.toNat := by
        show (m1.load 64#256).toNat = _
        rw [hT1.2.1]
        exact hFf
      refine h hnz hz m1 ⟨?_, ?_, fun j hj => ?_⟩ hfree1 (by rw [hfree1, ← hFf]; exact hF64)
        hT1.2.2
      · rw [hT1.1, hN, List.length_map, hlenT]
      · rw [List.length_map, hlenT]
        omega
      · rw [List.length_map, hlenT] at hj
        rw [hTab j hj, getD_map_packed (by rw [hlenT]; exact hj)]
    · rename_i w8a w8 hlt h8a h8 _
      subst h8a h8
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hlt
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _ w9 h9
      rw [(hpl m1 hT1 i (by omega)).2] at h9
      subst h9
      yul_run using henv
      yul_vars
      rename_i w10 h10
      subst h10
      have hlenT : (evalEq (ps.take i)).length = 2 ^ i := by
        rw [evalEq_length, List.length_take, Nat.min_eq_left (by omega)]
      have hT' : ∀ a, a < 2 ^ i →
          (evalEq (ps.take (i + 1))).getD (2 * a) 0 =
            (evalEq (ps.take i)).getD a 0 * (1 - ps.getD i 0) ∧
          (evalEq (ps.take (i + 1))).getD (2 * a + 1) 0 =
            (evalEq (ps.take i)).getD a 0 * ps.getD i 0 := fun a ha => by
        rw [evalEq_take_succ (by omega)]
        exact getD_flatMap_pair _ _ _ a (by rw [hlenT]; exact ha)
      have hpow : 2 ^ (i + 1) ≤ 2 ^ count.toNat := Nat.pow_le_pow_right (by omega) (by omega)
      refine SExecs.loop ?_
      refine STurns.inv (fun l m2 => ∃ (j : ℕ) (w11 w12 w13 w14 w15 w16 w17 w18 : Word),
        l = [point, count, m.load 64#256, 0#256, W4, count, BitVec.ofNat 256 (2 ^ i),
          BitVec.ofNat 256 i, BitVec.ofNat 256 i, packed (ps.getD i 0), BitVec.ofNat 256 j,
          w11, w12, w13, w14, w15, w16, w17, w18] ∧
        j ≤ 2 ^ i ∧
        (∀ idx, idx < j → m2.load (m.load 64#256 + BitVec.ofNat 256 idx <<< 5 + 32#256) =
          packed ((evalEq (ps.take i)).getD idx 0)) ∧
        (∀ idx, 2 * j ≤ idx → idx < 2 ^ (i + 1) →
          m2.load (m.load 64#256 + BitVec.ofNat 256 idx <<< 5 + 32#256) =
            packed ((evalEq (ps.take (i + 1))).getD idx 0)) ∧ TabFr m m0 m2 (1#256 <<< count.toNat)) ?_ ?_
      · exact ⟨2 ^ i, w11, w12, w13, w14, w15, w16, w17, w18, rfl, Nat.le_refl _, hTab,
          fun idx h1 h2 => absurd h2 (by rw [pow_succ]; omega), hT1⟩
      rintro l m2 ⟨j, w11, w12, w13, w14, w15, w16, w17, w18, rfl, hj, hlo, hhi, hT2⟩
      have hpi : 2 ^ i ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
      yul_run using henv
      all_goals yul_vars
      · rename_i w6 w7 hj0 h6 h7
        subst h6 h7
        have hj0' : j = 0 := by
          have e := congrArg BitVec.toNat hj0
          rw [BitVec.toNat_ofNat] at e
          change _ = 0 at e
          omega
        subst hj0'
        refine fun _ => ⟨i + 1, BitVec.ofNat 256 i, packed (ps.getD i 0), 0#256, w11, w12, w13, w14,
          w15, w16, w17, w18, ?_, by omega,
          fun idx hidx => hhi idx (Nat.zero_le _) hidx, hT2⟩
        rw [shl1, pow_succ, Nat.mul_comm (2 ^ i) 2, BitVec.ofNat_add]
      · rename_i w11' w12' hjn h11 _ _
        subst h11
        obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 :=
          Nat.exists_eq_succ_of_ne_zero (fun h0 => hjn (by rw [h0]; rfl))
        rw [BitVec.ofNat_add, add_one_not]
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        rw [hlo a (by omega)]
        refine fun_mulPacked_spec ?_
        rw [one_one, mulW_packed]
        intro w13' h13
        subst h13
        yul_run using henv
        yul_vars
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        rw [hlo a (by omega)]
        refine usr_subLanes_spec ?_
        rw [one_one, subW_packed]
        intro w14' h14
        subst h14
        yul_run using henv
        yul_vars
        rename_i w12b h12b _ _ w15' w16' w17' h15 _ _ h17 _
        subst h12b h15 h17
        have e15 : (BitVec.ofNat 256 a + 1#256) <<< 1 = BitVec.ofNat 256 (2 * a) + 2#256 := by
          rw [← BitVec.ofNat_add, shl1, show 2 * (a + 1) = 2 * a + 2 from by ring, BitVec.ofNat_add]
        rw [e15, add_two_back]
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        yul_run using henv
        yul_vars
        rename_i w16b h16b w18' h18 _
        subst h16b h18
        rw [add_two_not, ← BitVec.ofNat_add]
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _
        yul_run using henv
        yul_vars
        rename_i w10' h10
        subst h10
        rw [add_one_not]
        have hp2 : 2 ^ (i + 1) = 2 * 2 ^ i := by
          rw [pow_succ]
          omega
        have hb : ∀ idx, idx < 2 ^ (i + 1) → (m.load 64#256).toNat + 32 * idx + 32 < 2 ^ 64 :=
          fun idx hidx => by omega
        refine fun _ => ⟨a, BitVec.ofNat 256 a, 0#256,
          packed ((evalEq (List.take i ps)).getD a 0 * ps.getD i 0),
          packed ((evalEq (List.take i ps)).getD a 0 -
            (evalEq (List.take i ps)).getD a 0 * ps.getD i 0),
          BitVec.ofNat 256 (2 * a) + 2#256, 0#256, BitVec.ofNat 256 (2 * a),
          BitVec.ofNat 256 (2 * a + 1), rfl, by omega, fun idx hidx => ?_, fun idx h1 h2 => ?_,
          (hT2.store _ hf (by omega)).store _ hf (by omega)⟩
        · rw [load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega),
            load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega)]
          exact hlo idx (by omega)
        · by_cases e1 : idx = 2 * a
          · subst e1
            rw [load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega),
              Machine.load_store, (hT' a (by omega)).1, mul_sub, mul_one]
          · by_cases e2 : idx = 2 * a + 1
            · subst e2
              rw [Machine.load_store, (hT' a (by omega)).2]
            · rw [load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega),
                load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega)]
              exact hhi idx (by omega) h2
  · rename_i hz1 hz2
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz2
    exact absurd hz1 hz2

/-! ## The multilinear extension of base-field values -/

/-- The table of a point in two parts: the products of the parts' tables. -/
theorem evalEq_append_getD (l1 : List EF) : ∀ (l2 : List EF) (a b : ℕ), a < 2 ^ l1.length →
    b < 2 ^ l2.length → (evalEq (l1 ++ l2)).getD (a * 2 ^ l2.length + b) 0 =
      (evalEq l1).getD a 0 * (evalEq l2).getD b 0 := by
  intro l2
  induction l2 using List.reverseRecOn with
  | nil =>
    intro a b _ hb
    obtain rfl : b = 0 := by
      rw [List.length_nil, pow_zero] at hb
      omega
    rw [List.append_nil, List.length_nil, pow_zero, Nat.mul_one, Nat.add_zero,
      show (evalEq []).getD 0 0 = (1 : EF) from rfl, mul_one]
  | append_singleton l x ih =>
    intro a b ha hb
    rw [List.length_append, List.length_singleton, pow_succ] at hb
    have e1 : evalEq (l1 ++ (l ++ [x])) =
        (evalEq (l1 ++ l)).flatMap fun v => [v * (1 - x), v * x] := by
      rw [← List.append_assoc, evalEq, List.foldl_append]
      rfl
    have e2 : evalEq (l ++ [x]) = (evalEq l).flatMap fun v => [v * (1 - x), v * x] := by
      rw [evalEq, List.foldl_append]
      rfl
    obtain ⟨c, hc⟩ : ∃ c, b = 2 * c ∨ b = 2 * c + 1 := ⟨b / 2, by omega⟩
    have hi : a * 2 ^ l.length + c < (evalEq (l1 ++ l)).length := by
      rw [evalEq_length, List.length_append, pow_add]
      calc a * 2 ^ l.length + c < (a + 1) * 2 ^ l.length := by rw [Nat.add_mul]; omega
        _ ≤ 2 ^ l1.length * 2 ^ l.length := Nat.mul_le_mul_right _ ha
    have hb2 : c < (evalEq l).length := by
      rw [evalEq_length]
      omega
    have p1 := getD_flatMap_pair (fun v => v * (1 - x)) (fun v => v * x) _ _ hi
    have p2 := getD_flatMap_pair (fun v => v * (1 - x)) (fun v => v * x) _ _ hb2
    have ih' := ih a c ha (by omega)
    rw [e1, e2, List.length_append, List.length_singleton, pow_succ]
    rcases hc with rfl | rfl
    · rw [show a * (2 ^ l.length * 2) + 2 * c = 2 * (a * 2 ^ l.length + c) from by ring,
        p1.1, p2.1, ih']
      ring
    · rw [show a * (2 ^ l.length * 2) + (2 * c + 1) = 2 * (a * 2 ^ l.length + c) + 1 from by
        ring, p1.2, p2.2, ih']
      ring

/-- The verifier's sum of a list, as a sum over its indices. -/
theorem sum_eq_range (l : List EF) : sum l = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [sum_snoc, List.length_append, List.length_singleton, Finset.sum_range_succ, ih]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hi)]
    · rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      rfl

/-- The verifier's inner product, as a sum over the indices. -/
theorem dotProduct_eq_range {A B : List EF} (h : A.length = B.length) :
    Verifier.dotProduct A B = ∑ i ∈ Finset.range A.length, A.getD i 0 * B.getD i 0 := by
  unfold Verifier.dotProduct
  rw [sum_eq_range, List.length_zipWith, ← h, Nat.min_self]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ _ (by rw [List.length_zipWith, ← h, Nat.min_self]; exact hi),
    List.getElem_zipWith, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h ▸ hi)]

/-- A sum over `A * B` indices, in `A` blocks of `B`. -/
theorem sum_blocks (f : ℕ → EF) (A B : ℕ) : ∑ i ∈ Finset.range (A * B), f i =
    ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, f (a * B + b) := by
  induction A with
  | zero => rw [Nat.zero_mul, Finset.sum_range_zero, Finset.sum_range_zero]
  | succ A ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- At most `2 ^ 16` products of numbers of 31 bits do not fill 80 bits. -/
theorem sum_lt80' {n : ℕ} (hn : n ≤ 2 ^ 16) {s c : ℕ → ℕ} (hs : ∀ j, j < n → s j < 2 ^ 31)
    (hc : ∀ j, j < n → c j < 2 ^ 31) : ∑ j ∈ Finset.range n, s j * c j < 2 ^ 80 := by
  have h : ∑ j ∈ Finset.range n, s j * c j ≤ ∑ _j ∈ Finset.range n, 2 ^ 62 :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.mp hj
      calc s j * c j ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (hs j hj).le (hc j hj).le
        _ = 2 ^ 62 := by norm_num
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  have := Nat.mul_le_mul_right (2 ^ 62) hn
  omega

/-- The lanes of at most `2 ^ 16` base-field scalars against weights, reduced: the scalars'
inner product with the weights. -/
theorem baseOutN_packed {n : ℕ} (hn : n ≤ 2 ^ 16) {s : ℕ → Word} {w : ℕ → EF}
    (hs : ∀ j, j < n → (s j).toNat < 2130706433) :
    baseOut
        (BitVec.ofNat 256 (∑ j ∈ Finset.range n, (radLo (packed (w j))).toNat * (s j).toNat))
        (BitVec.ofNat 256 (∑ j ∈ Finset.range n, (radHi (packed (w j))).toNat * (s j).toNat)) =
      packed (∑ j ∈ Finset.range n, EF.ofBase (((s j).toNat : ℕ) : F) * w j) := by
  have hs' : ∀ j, j < n → (s j).toNat < 2 ^ 31 := fun j hj => by
    have := hs j hj
    omega
  have b0 := sum_lt80' hn hs' (fun j _ => lt31 (w j).c0)
  have b1 := sum_lt80' hn hs' (fun j _ => lt31 (w j).c1)
  have b2 := sum_lt80' hn hs' (fun j _ => lt31 (w j).c2)
  have b3 := sum_lt80' hn hs' (fun j _ => lt31 (w j).c3)
  have b4 := sum_lt80' hn hs' (fun j _ => lt31 (w j).c4)
  have hA : (BitVec.ofNat 256 (∑ j ∈ Finset.range n,
      (radLo (packed (w j))).toNat * (s j).toNat) : Word).toNat =
      ∑ j ∈ Finset.range n, (s j).toNat * (w j).c0.val +
      (∑ j ∈ Finset.range n, (s j).toNat * (w j).c1.val) * 2 ^ 80 +
      (∑ j ∈ Finset.range n, (s j).toNat * (w j).c2.val) * 2 ^ 160 := by
    rw [BitVec.toNat_ofNat, Finset.sum_congr rfl (fun j _ => by
      rw [radLo_toNat (packed_lanes _) (lt32 _) (lt32 _) (lt32 _) (lt32 _) (lt32 _),
        Nat.mul_comm]), sum3]
    exact Nat.mod_eq_of_lt (by omega)
  have hB : (BitVec.ofNat 256 (∑ j ∈ Finset.range n,
      (radHi (packed (w j))).toNat * (s j).toNat) : Word).toNat =
      ∑ j ∈ Finset.range n, (s j).toNat * (w j).c3.val +
      (∑ j ∈ Finset.range n, (s j).toNat * (w j).c4.val) * 2 ^ 80 := by
    rw [BitVec.toNat_ofNat, Finset.sum_congr rfl (fun j _ => by
      rw [radHi_toNat (packed_lanes _) (lt32 _) (lt32 _), Nat.mul_comm]), sum2]
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [packed_lanes, baseOut_toNat hA hB b0 b1 b3]
  refine lanes5_congr (val_of_cast ?_) (val_of_cast ?_) (val_of_cast ?_) (val_of_cast ?_)
    (val_of_cast ?_)
  · rw [sum_c0, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c1, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c2, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c3, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c4, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]

/-- An element's address, as a number. -/
theorem elem_ofNat {p : Word} {j : ℕ} (h : p.toNat + 32 * j + 32 < 2 ^ 64) :
    BitVec.ofNat 256 (p.toNat + 32 + 32 * j) = p + BitVec.ofNat 256 j <<< 5 + 32#256 := by
  apply BitVec.eq_of_toNat_eq
  rw [elem_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A number below `2 ^ 256`, as a word and back. -/
theorem ofNat_toNat_lt {x : ℕ} (h : x < 2 ^ 256) : (BitVec.ofNat 256 x : Word).toNat = x := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- The word `evaluateBaseHypercube` stores for a block of `B` scalars: their lanes against the
spread weights, reduced. -/
def innerW (Lt : List EF) (vs : List Word) (B a : ℕ) : Word :=
  baseOut
    (BitVec.ofNat 256 (∑ j ∈ Finset.range B,
      (radLo (packed (Lt.getD j 0))).toNat * (vs.getD (a * B + j) 0).toNat))
    (BitVec.ofNat 256 (∑ j ∈ Finset.range B,
      (radHi (packed (Lt.getD j 0))).toNat * (vs.getD (a * B + j) 0).toNat))

/-- For scalars in range, the block's word is the scalars' inner product with the weights. -/
theorem innerW_packed {Lt : List EF} {vs : List Word} {B a : ℕ} (hB : B ≤ 2 ^ 16)
    (hv : ∀ j, j < B → (vs.getD (a * B + j) 0).toNat < 2130706433) :
    innerW Lt vs B a = packed (∑ j ∈ Finset.range B,
      EF.ofBase (((vs.getD (a * B + j) 0).toNat : ℕ) : F) * Lt.getD j 0) :=
  baseOutN_packed hB (s := fun j => vs.getD (a * B + j) 0) (w := fun j => Lt.getD j 0) hv

/-- The flag of a scalar out of range is 0 for a scalar in range. -/
theorem flag_zero (v : Word) :
    Evm.bool (decide (Evm.bool (decide (v < 2130706433#256)) = 0)) = 0#256 ↔
      v.toNat < 2130706433 := by
  have h : Evm.bool (decide (Evm.bool (decide (v < 2130706433#256)) = 0)) = 0 ↔
      v.toNat < 2130706433 := by
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def]
    rfl
  exact h

/-- The inner product with the table of a point in two parts: by blocks. -/
theorem dot_split {ps : List EF} {vs : List Word} {hv lv : ℕ} (hn : ps.length = hv + lv)
    (hsz : vs.length = 2 ^ ps.length) :
    Verifier.dotProduct (evalEq ps) (vs.map fun v => EF.ofBase ((v.toNat : ℕ) : F)) =
      ∑ c ∈ Finset.range (2 ^ hv), (evalEq (ps.take hv)).getD c 0 *
        ∑ j ∈ Finset.range (2 ^ lv),
          EF.ofBase (((vs.getD (c * 2 ^ lv + j) 0).toNat : ℕ) : F) *
            (evalEq (ps.drop hv)).getD j 0 := by
  rw [dotProduct_eq_range (by rw [evalEq_length, List.length_map, hsz]), evalEq_length, hn,
    pow_add, sum_blocks]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hc := Finset.mem_range.mp hc
  have hj := Finset.mem_range.mp hj
  have hidx : c * 2 ^ lv + j < vs.length := by
    rw [hsz, hn, pow_add]
    calc c * 2 ^ lv + j < (c + 1) * 2 ^ lv := by rw [Nat.add_mul]; omega
      _ ≤ 2 ^ hv * 2 ^ lv := Nat.mul_le_mul_right _ hc
  have e := evalEq_append_getD (ps.take hv) (ps.drop hv) c j
    (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact hc)
    (by rw [List.length_drop, show ps.length - hv = lv from by omega]; exact hj)
  rw [List.take_append_drop, List.length_drop, show ps.length - hv = lv from by omega] at e
  have eV : (vs.map fun v => EF.ofBase ((v.toNat : ℕ) : F)).getD (c * 2 ^ lv + j) 0 =
      EF.ofBase (((vs.getD (c * 2 ^ lv + j) 0).toNat : ℕ) : F) := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx), List.getElem_map,
      List.getD_eq_getElem _ _ hidx]
  rw [e, eV]
  ring

/-- An element of a list's tail. -/
theorem getD_drop' (l : List EF) (k i : ℕ) : (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

set_option maxHeartbeats 4000000 in
/-- `evaluateBaseHypercube`: the multilinear extension of base-field values at a point, as the
inner product of the values with the point's `eq` table. It reverts unless there are
`2 ^ |point|` values, each below the prime. The table is made in two halves, the low half
spread into lanes of 80 bits past the free pointer, each block of values summed against it
without reduction. -/
theorem fun_evaluateBaseHypercube_spec (henv : env.self.funs = funs)
    (hcd : env.calldata.size < 2 ^ 256) {evals point : Word} {vs : List Word} {ps : List EF}
    {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (hE : Arr m evals vs) (he : 96 ≤ evals.toNat ∧ evals.toNat + 32 + 32 * vs.length ≤ free m)
    (hA : Arr m point (ps.map packed))
    (hp : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * ps.length ≤ free m)
    (h : vs.length = 2 ^ ps.length → (∀ j, j < vs.length → (vs.getD j 0).toNat < 2130706433) →
      ∀ m', free m ≤ free m' → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [packed (Verifier.dotProduct (evalEq ps)
        (vs.map fun v => EF.ofBase ((v.toNat : ℕ) : F)))] m') :
    SCall R env fun_evaluateBaseHypercube [evals, point] m Q := by
  obtain ⟨hlen, hfit, hel⟩ := hA
  obtain ⟨hlenE, hfitE, helE⟩ := hE
  rw [List.length_map] at hlen hfit
  refine SCall.intro ?_
  simp only [fun_evaluateBaseHypercube, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  all_goals yul_vars
  · rename_i w2 h2 SZ F1 SM1 F2 LN LN1 HV _ hSZ hF1 hnz hSM1 _ hF2 _ _ hLN hsh hLN1 _ hHV _
    subst h2 hSZ hLN hLN1 hHV
    rw [hF1, bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hnz
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not]
      at hsh
    have hn256 : ps.length < 256 := by
      by_contra hge
      refine hnz ?_
      rw [hsh]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
        Nat.one_mul, hlen]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
    have hsz : vs.length = 2 ^ ps.length := by
      rw [← hlenE, hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (1#256 : Word).toNat = 1 from rfl, Nat.one_mul, hlen]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hn256)
    have hLN1 : (m.load point + 1#256).toNat = ps.length + 1 := by
      rw [toNat_addLit (by omega), hlen]
    have hHVn : ((m.load point + 1#256) >>> 1).toNat = (ps.length + 1) / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hLN1]
    generalize hHVd : (m.load point + 1#256) >>> 1 = HV at *
    refine checked_sub_spec fun hsub => ?_
    rw [one_one]
    yul_run using henv
    yul_vars
    rename_i hle16
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt,
      show (16#256 : Word).toNat = 16 from rfl, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsub),
      hHVn, hlen] at hle16
    rw [hHVn, hlen] at hsub
    have hA : Arr m point (ps.map packed) :=
      ⟨by rw [List.length_map]; exact hlen, by rw [List.length_map]; exact hfit, hel⟩
    refine fun_eqTable_spec henv hcd hf hA hp fun _ _ m1 hH hfree1 hf64 hk1 => ?_
    rw [one_one]
    intro w9 h9
    subst h9
    have hpt1 : m1.load point = m.load point :=
      load_kept fun b h1 h2 => hk1 b (by omega) (by omega)
    yul_run using henv
    yul_vars
    rw [hpt1]
    refine checked_sub_spec fun _ => ?_
    rw [one_one]
    intro w10 h10
    subst h10
    have hLVn : (m.load point - HV).toNat = ps.length - (ps.length + 1) / 2 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hHVn, hlen]; exact hsub)), hHVn, hlen]
    generalize m.load point - HV = LV at *
    yul_run using henv
    all_goals yul_vars
    · rename_i _ _ w11 h11 w12 h12 hnz12
      subst h11
      refine checked_add_spec fun _ => ?_
      rw [one_one]
      intro w13 h13
      subst h13
      yul_run using henv
      yul_vars
      rename_i w12b h12b _
      subst h12b
      have hN : (1#256 <<< LV.toNat : Word).toNat = 2 ^ LV.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
          Nat.one_mul]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hNle : 2 ^ LV.toNat ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
      have hf1 : 128 ≤ free m1 := by omega
      refine allocate_zero_spec henv hcd hf1 fun m0 hF hF64 => ?_
      rw [one_one]
      intro w hw
      subst hw
      yul_run using henv
      yul_vars
      refine memory_array_index_access_uint256_dyn_47812_spec fun _ => ?_
      rw [one_one]
      yul_run using henv
      yul_vars
      rename_i _ _ w14 h14 w15a _ w15 h15
      subst h14 h15
      have hFf := hF.free
      rw [hN] at hFf
      have hfm1 : free m1 = (m1.load 64#256).toNat := rfl
      have hT0 : TabFr m1 m0 (m0.store (m1.load 64#256 + 32#256)
          26959946667150639794667015087019630673637144422540572481103610249216#256) (1#256 <<< LV.toNat) := by
        have := TabFr.store (m1 := m0) (a := 0) (n := 1#256 <<< LV.toNat)
          26959946667150639794667015087019630673637144422540572481103610249216#256
          ⟨hF.len, rfl, hF.kept⟩ hf1 (by omega)
        rw [elemAddr] at this
        exact this
      have hE0 : (m0.store (m1.load 64#256 + 32#256)
          26959946667150639794667015087019630673637144422540572481103610249216#256).load
          (m1.load 64#256 + BitVec.ofNat 256 0 <<< 5 + 32#256) = packed 1 := by
        rw [elemAddr, packed_one]
        exact Machine.load_store _ _ _
      generalize m0.store (m1.load 64#256 + 32#256)
          26959946667150639794667015087019630673637144422540572481103610249216#256 = ma at *
      generalize Evm.bool (decide (Evm.bool (decide (m1.load point < HV + LV)) = 0)) = W12
      have hpl : ∀ (mX : Machine), TabFr m1 m0 mX (1#256 <<< LV.toNat) → ∀ i, i < ps.length →
          (mX.load point).toNat = ps.length ∧
          mX.load (point + BitVec.ofNat 256 i <<< 5 + 32#256) = packed (ps.getD i 0) := by
        intro mX hT i hi
        have hq := elem_toNat (p := point) (j := i) (by omega)
        refine ⟨by rw [load_kept fun b h1 h2 => hT.2.2 b (by omega) (by omega), hpt1]; exact hlen,
          ?_⟩
        rw [load_kept fun b h1 h2 => hT.2.2 b (by omega) (by omega),
          load_kept fun b h1 h2 => hk1 b (by omega) (by omega),
          hel i (by rw [List.length_map]; exact hi), getD_map_packed hi]
      have hqs : (ps.drop HV.toNat).length = LV.toNat := by
        rw [List.length_drop, hHVn, hLVn]
      refine SExecs.loop ?_
      refine STurns.inv (fun l mX => ∃ (i : ℕ) (w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 : Word),
        l = [evals, point, 0#256, m.load evals, F2, SM1, m.load point, m.load point + 1#256, HV,
          m.load 64#256, LV, m1.load 64#256, W12, HV + LV, BitVec.ofNat 256 (2 ^ i), BitVec.ofNat 256 i,
          w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
        i ≤ LV.toNat ∧
        (∀ idx, idx < 2 ^ i → mX.load (m1.load 64#256 + BitVec.ofNat 256 idx <<< 5 + 32#256) =
          packed ((evalEq ((ps.drop HV.toNat).take i)).getD idx 0)) ∧ TabFr m1 m0 mX (1#256 <<< LV.toNat)) ?_ ?_
      · refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, rfl, Nat.zero_le _, fun idx hidx => ?_, hT0⟩
        obtain rfl : idx = 0 := by omega
        exact hE0
      rintro l mX ⟨i, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, rfl, hi, hTab, hT1⟩
      yul_run using henv
      all_goals yul_vars
      · rename_i hx _
        rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)] at hx
        have hic : i = LV.toNat := by omega
        subst hic
        have hfm : free m = (m.load 64#256).toNat := rfl
        have hHle : 2 ^ HV.toNat ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
        have hLt : ∀ idx, idx < 2 ^ LV.toNat →
            mX.load (m1.load 64#256 + BitVec.ofNat 256 idx <<< 5 + 32#256) =
              packed ((evalEq (ps.drop HV.toNat)).getD idx 0) := by
          intro idx hidx
          rw [hTab idx hidx, List.take_of_length_le (by rw [hqs])]
        have hfX : free mX = free m1 + 32 + 32 * 2 ^ LV.toNat := by
          show (mX.load 64#256).toNat = _
          rw [hT1.2.1]
          exact hFf
        have hHlenX : (mX.load (m.load 64#256)).toNat = 2 ^ HV.toNat := by
          rw [load_kept fun b h1 h2 => hT1.2.2 b (by omega) (by omega), hH.1, List.length_map,
            evalEq_length, List.length_take, Nat.min_eq_left (by omega)]
        refine allocate_zero_spec henv hcd (by omega) fun m3 hF3 hF364 => ?_
        rw [one_one]
        intro w26 h26
        subst h26
        yul_run using henv
        yul_vars
        rename_i w27a _ w27 h27 _ SP hSP SE w30 w31 _ hSE h30 h31
        subst h27 hSP
        have hfm3 : free m3 = (m3.load 64#256).toNat := rfl
        have hfmX : free mX = (mX.load 64#256).toNat := rfl
        have hf3 : free m3 = free mX + 32 + 32 * 2 ^ HV.toNat := by
          rw [hF3.free, hHlenX]
        have hL3 : ∀ idx, idx < 2 ^ LV.toNat →
            m3.load (m1.load 64#256 + BitVec.ofNat 256 idx <<< 5 + 32#256) =
              packed ((evalEq (ps.drop HV.toNat)).getD idx 0) := by
          intro idx hidx
          have hq := elem_toNat (p := m1.load 64#256) (j := idx) (by omega)
          rw [load_kept fun b h1 h2 => hF3.kept b (by omega) (by omega)]
          exact hLt idx hidx
        have hSEn : SE.toNat = free m3 + 64 * 2 ^ LV.toNat := by
          rw [hSE, load_kept (q := m1.load 64#256) fun b h1 h2 => hF3.kept b (by omega) (by omega),
            hT1.1,
            BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hN]
          omega
        have e30 : m1.load 64#256 + 32#256 =
            BitVec.ofNat 256 ((m1.load 64#256).toNat + 32 + 32 * 0) := by
          rw [elem_ofNat (by omega), elemAddr]
        have e31 : m3.load 64#256 = BitVec.ofNat 256 (free m3 + 64 * 0) := by
          rw [Nat.mul_zero, Nat.add_zero, hfm3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [e30] at h30
        rw [e31] at h31
        subst h30 h31
        clear hSE e30 e31
        refine SExecs.loop ?_
        refine STurns.inv (fun l mS => ∃ (k : ℕ) (w32 : Word),
          l = [evals, point, 0#256, m.load evals, F2, SM1, m.load point, m.load point + 1#256, HV,
            m.load 64#256, LV, m1.load 64#256, W12, HV + LV, BitVec.ofNat 256 (2 ^ LV.toNat),
            BitVec.ofNat 256 LV.toNat, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25,
            mX.load 64#256, 0#256, m3.load 64#256, SE,
            BitVec.ofNat 256 ((m1.load 64#256).toNat + 32 + 32 * k),
            BitVec.ofNat 256 (free m3 + 64 * k), w32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
          k ≤ 2 ^ LV.toNat ∧
          (∀ j, j < k →
            mS.load (BitVec.ofNat 256 (free m3 + 64 * j)) =
              radLo (packed ((evalEq (ps.drop HV.toNat)).getD j 0)) ∧
            mS.load (BitVec.ofNat 256 (free m3 + 64 * j + 32)) =
              radHi (packed ((evalEq (ps.drop HV.toNat)).getD j 0))) ∧
          (∀ b, b < free m3 → mS.byte b = m3.byte b)) ?_ ?_
        · exact ⟨0, 0, rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _),
            fun b _ => rfl⟩
        rintro l mS ⟨k, w32, rfl, hk, hSp, hkS⟩
        yul_run using henv
        all_goals yul_vars
        · rename_i w33 IE w35 hx h33 _ hIE h35
          rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega), hSEn]
            at hx
          have hkc : k = 2 ^ LV.toNat := by omega
          subst hkc
          have hES : ∀ j, j < vs.length →
              mS.load (evals + BitVec.ofNat 256 j <<< 5 + 32#256) = vs.getD j 0 := by
            intro j hj
            have hq := elem_toNat (p := evals) (j := j) (by omega)
            rw [load_kept fun b h1 h2 => hkS b (by omega),
              load_kept fun b h1 h2 => hF3.kept b (by omega) (by omega),
              load_kept fun b h1 h2 => hT1.2.2 b (by omega) (by omega),
              load_kept fun b h1 h2 => hk1 b (by omega) (by omega)]
            exact helE j hj
          have hHS : ∀ a, a < 2 ^ HV.toNat →
              mS.load (m.load 64#256 + BitVec.ofNat 256 a <<< 5 + 32#256) =
                packed ((evalEq (ps.take HV.toNat)).getD a 0) := by
            intro a ha
            have hq := elem_toNat (p := m.load 64#256) (j := a) (by omega)
            have hl : (evalEq (ps.take HV.toNat)).length = 2 ^ HV.toNat := by
              rw [evalEq_length, List.length_take, Nat.min_eq_left (by omega)]
            rw [load_kept fun b h1 h2 => hkS b (by omega),
              load_kept fun b h1 h2 => hF3.kept b (by omega) (by omega),
              load_kept fun b h1 h2 => hT1.2.2 b (by omega) (by omega),
              hH.2.2 a (by rw [List.length_map, hl]; exact ha), getD_map_packed (by rw [hl]; exact ha)]
          have hIlenS : (mS.load (mX.load 64#256)).toNat = 2 ^ HV.toNat := by
            rw [load_kept fun b h1 h2 => hkS b (by omega), hF3.len]
            exact hHlenX
          have hIEn : IE.toNat = (mX.load 64#256).toNat + 32 + 32 * 2 ^ HV.toNat := by
            have e5 : (mS.load (mX.load 64#256) <<< 5).toNat = 32 * 2 ^ HV.toNat := by
              rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hIlenS]
              omega
            have e6 : (mX.load 64#256 + mS.load (mX.load 64#256) <<< 5).toNat =
                (mX.load 64#256).toNat + 32 * 2 ^ HV.toNat := by
              rw [BitVec.toNat_add, e5]
              omega
            rw [hIE, toNat_addLit (by omega), e6]
            omega
          have e33 : evals + 32#256 =
              BitVec.ofNat 256 (evals.toNat + 32 + 32 * (0 * 2 ^ LV.toNat)) := by
            rw [Nat.zero_mul, elem_ofNat (by omega), elemAddr]
          have e35 : mX.load 64#256 + 32#256 =
              BitVec.ofNat 256 ((mX.load 64#256).toNat + 32 + 32 * 0) := by
            rw [elem_ofNat (by omega), elemAddr]
          rw [e33] at h33
          rw [e35] at h35
          subst h33 h35
          clear hIE e33 e35
          generalize BitVec.ofNat 256 ((m1.load 64#256).toNat + 32 + 32 * 2 ^ LV.toNat) = W30
          generalize BitVec.ofNat 256 (free m3 + 64 * 2 ^ LV.toNat) = W31
          refine SExecs.loop ?_
          refine STurns.inv (fun l mM => ∃ (a : ℕ) (oor w36 w37 w38 w39 : Word),
            l = [evals, point, 0#256, m.load evals, F2, SM1, m.load point, m.load point + 1#256, HV,
            m.load 64#256, LV, m1.load 64#256, W12, HV + LV, BitVec.ofNat 256 (2 ^ LV.toNat),
            BitVec.ofNat 256 LV.toNat, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25,
            mX.load 64#256, oor, m3.load 64#256, SE, W30, W31, w32,
              BitVec.ofNat 256 (evals.toNat + 32 + 32 * (a * 2 ^ LV.toNat)), IE,
              BitVec.ofNat 256 ((mX.load 64#256).toNat + 32 + 32 * a), w36, w37, w38, w39,
              0, 0, 0, 0] ∧
            a ≤ 2 ^ HV.toNat ∧
            (oor = 0 ↔ ∀ j, j < a * 2 ^ LV.toNat → (vs.getD j 0).toNat < 2130706433) ∧
            (∀ a', a' < a → mM.load (BitVec.ofNat 256 ((mX.load 64#256).toNat + 32 + 32 * a')) =
              innerW (evalEq (ps.drop HV.toNat)) vs (2 ^ LV.toNat) a') ∧
            (∀ b, (b < (mX.load 64#256).toNat + 32 ∨ free m3 ≤ b) → mM.byte b = mS.byte b))
            ?_ ?_
          · exact ⟨0, 0#256, 0, 0, 0, 0, rfl, Nat.zero_le _,
              ⟨fun _ j hj => absurd hj (by omega), fun _ => rfl⟩,
              fun a' ha' => absurd ha' (Nat.not_lt_zero _), fun b _ => rfl⟩
          rintro l mM ⟨a, oor, w36, w37, w38, w39, rfl, ha, hoor, hIn, hkM⟩
          yul_run using henv
          all_goals yul_vars
          · rename_i w40a _ w40 h40 hx hnz
            subst h40
            rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
              hIEn] at hx
            have hac : a = 2 ^ HV.toNat := by omega
            subst hac
            have hsplit : 2 ^ ps.length = 2 ^ HV.toNat * 2 ^ LV.toNat := by
              rw [← pow_add, hHVn, hLVn]
              congr 1
              omega
            refine SExecs.loop ?_
            refine STurns.inv (fun l m2 => ∃ (i : ℕ) (w41 : Word),
              l = [evals, point, 0#256, m.load evals, F2, SM1, m.load point, m.load point + 1#256, HV,
              m.load 64#256, LV, m1.load 64#256, W12, HV + LV, BitVec.ofNat 256 (2 ^ LV.toNat),
              BitVec.ofNat 256 LV.toNat, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25,
              mX.load 64#256, oor, m3.load 64#256, SE, W30, W31, w32,
              BitVec.ofNat 256 (evals.toNat + 32 + 32 * (2 ^ HV.toNat * 2 ^ LV.toNat)), IE,
              BitVec.ofNat 256 ((mX.load 64#256).toNat + 32 + 32 * 2 ^ HV.toNat), w36, w37, w38, w39, BitVec.ofNat 256 i, w41, 0, 0] ∧
              i ≤ vs.length ∧ (∀ j, j < i → (vs.getD j 0).toNat < 2130706433) ∧ m2 = mM) ?_ ?_
            · exact ⟨0, 0, rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩
            rintro l m2 ⟨i, w41, rfl, hi, hall, rfl⟩
            yul_run using henv
            all_goals yul_vars
            · rename_i _ _ _ _ hxi
              rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
                hlenE] at hxi
              have hie : i = vs.length := by omega
              subst hie
              rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hnz
              exact absurd (hoor.mpr (by rw [← hsplit, ← hsz]; exact hall)) hnz
            · rename_i hlti
              rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
                hlenE] at hlti
              refine index_dyn_spec fun _ => ?_
              rw [one_one]
              intro _ w41' h41
              have hq := elem_toNat (p := evals) (j := i) (by omega)
              rw [load_kept (fun b h1 h2 => hkM b (Or.inl (by omega))), hES i hlti] at h41
              subst h41
              yul_run using henv
              yul_vars
              rename_i wi hok hwi
              rw [← BitVec.ofNat_add] at hwi
              subst hwi
              refine fun _ => ⟨i + 1, vs.getD i 0, rfl, by omega,
                fun j hj => ?_, trivial⟩
              by_cases e : j = i
              · subst e
                exact (flag_zero _).mp hok
              · exact hall j (by omega)
          · rename_i w42a _ w42 h42 hx hz
            subst h42
            rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
              hIEn] at hx
            have hac : a = 2 ^ HV.toNat := by omega
            subst hac
            have hsplit : 2 ^ ps.length = 2 ^ HV.toNat * 2 ^ LV.toNat := by
              rw [← pow_add, hHVn, hLVn]
              congr 1
              omega
            rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
              not_not] at hz
            have hall := hoor.mp hz
            rw [← hsplit, ← hsz] at hall
            refine SExecs.loop ?_
            refine STurns.inv (fun l m2 => ∃ (i : ℕ) (w43 : Word),
              l = [evals, point,
              packed (∑ c ∈ Finset.range i, (evalEq (ps.take HV.toNat)).getD c 0 *
                ∑ j ∈ Finset.range (2 ^ LV.toNat),
                  EF.ofBase (((vs.getD (c * 2 ^ LV.toNat + j) 0).toNat : ℕ) : F) *
                    (evalEq (ps.drop HV.toNat)).getD j 0), m.load evals, F2, SM1, m.load point, m.load point + 1#256, HV,
              m.load 64#256, LV, m1.load 64#256, W12, HV + LV, BitVec.ofNat 256 (2 ^ LV.toNat),
              BitVec.ofNat 256 LV.toNat, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25,
              mX.load 64#256, oor, m3.load 64#256, SE, W30, W31, w32,
              BitVec.ofNat 256 (evals.toNat + 32 + 32 * (2 ^ HV.toNat * 2 ^ LV.toNat)), IE,
              BitVec.ofNat 256 ((mX.load 64#256).toNat + 32 + 32 * 2 ^ HV.toNat), w36, w37, w38, w39, 0, 0, BitVec.ofNat 256 i, w43] ∧
              i ≤ 2 ^ HV.toNat ∧ m2 = mM) ?_ ?_
            · exact ⟨0, 0, by rw [Finset.sum_range_zero, packed_zero], Nat.zero_le _, rfl⟩
            rintro l m2 ⟨i, w43, rfl, hi, rfl⟩
            have h64 : (64#256 : Word).toNat = 64 := rfl
            have hfreeM : free m2 = free m3 := by
              show (m2.load 64#256).toNat = _
              rw [load_kept fun b h1 h2 => hkM b (Or.inl (by omega)),
                load_kept fun b h1 h2 => hkS b (by omega)]
              rfl
            have hHlenM : (m2.load (m.load 64#256)).toNat = 2 ^ HV.toNat := by
              rw [load_kept fun b h1 h2 => hkM b (Or.inl (by omega)),
                load_kept fun b h1 h2 => hkS b (by omega),
                load_kept fun b h1 h2 => hF3.kept b (by omega) (by omega)]
              exact hHlenX
            yul_run using henv
            all_goals yul_vars
            · rename_i hc
              exact absurd hc (by decide)
            · rename_i _ _ hbrk
              rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not,
                BitVec.lt_def, ofNat_toNat_lt (by omega), hHlenM] at hbrk
              have hie : i = 2 ^ HV.toNat := by omega
              subst hie
              rw [← dot_split (by omega) hsz]
              refine h hsz hall m2 (by omega) (by omega) fun b hb hn => ?_
              rw [hkM b (Or.inl (by omega)), hkS b (by omega), hF3.kept b (by omega) hn,
                hT1.2.2 b (by omega) hn, hk1 b hb hn]
            · rename_i _ _ hcont
              rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
                not_not, BitVec.lt_def, ofNat_toNat_lt (by omega), hHlenM] at hcont
              refine index_dyn_spec fun _ => ?_
              rw [one_one]
              intro _ w43' h43
              have hq := elem_toNat (p := m.load 64#256) (j := i) (by omega)
              rw [load_kept (fun b h1 h2 => hkM b (Or.inl (by omega))), hHS i hcont] at h43
              subst h43
              yul_run using henv
              yul_vars
              refine index_dyn_spec fun _ => ?_
              rw [one_one]
              intro _
              have hq2 := elem_toNat (p := mX.load 64#256) (j := i) (by omega)
              have hblk : ∀ j, j < 2 ^ LV.toNat →
                  (vs.getD (i * 2 ^ LV.toNat + j) 0).toNat < 2130706433 := fun j hj =>
                hall _ (by
                  rw [hsz, hsplit]
                  calc i * 2 ^ LV.toNat + j < (i + 1) * 2 ^ LV.toNat := by
                        rw [Nat.add_mul]; omega
                    _ ≤ 2 ^ HV.toNat * 2 ^ LV.toNat := Nat.mul_le_mul_right _ hcont)
              rw [← elem_ofNat (by omega), hIn i hcont, innerW_packed hNle hblk]
              yul_run using henv
              yul_vars
              refine fun_mulPacked_spec ?_
              rw [one_one, mulW_packed]
              yul_run using henv
              yul_vars
              refine usr_addLanes_spec ?_
              rw [one_one, addW_packed]
              intro w2 h2
              subst h2
              yul_run using henv
              yul_vars
              rename_i wi hwi
              rw [← BitVec.ofNat_add] at hwi
              subst hwi
              refine fun _ => ⟨i + 1, packed ((evalEq (ps.take HV.toNat)).getD i 0), ?_, by omega,
                trivial⟩
              rw [Finset.sum_range_succ]
          · rename_i w36' h36 w37' h37 w38' hlt h38
            rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega), hIEn]
              at hlt
            have ha' : a < 2 ^ HV.toNat := by omega
            rw [show (0#256 : Word) = BitVec.ofNat 256 (∑ j ∈ Finset.range 0,
                (radLo (packed ((evalEq (ps.drop HV.toNat)).getD j 0))).toNat *
                  (vs.getD (a * 2 ^ LV.toNat + j) 0).toNat) from by
              rw [Finset.sum_range_zero]] at h36
            rw [show (0#256 : Word) = BitVec.ofNat 256 (∑ j ∈ Finset.range 0,
                (radHi (packed ((evalEq (ps.drop HV.toNat)).getD j 0))).toNat *
                  (vs.getD (a * 2 ^ LV.toNat + j) 0).toNat) from by
              rw [Finset.sum_range_zero]] at h37
            rw [show m3.load 64#256 = BitVec.ofNat 256 (free m3 + 64 * 0) from by
              rw [Nat.mul_zero, Nat.add_zero, hfm3, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at h38
            subst h36 h37 h38
            refine SExecs.loop ?_
            refine STurns.inv (fun l m2 => ∃ (b : ℕ) (oor' w39 : Word),
              l = [evals, point, 0#256, m.load evals, F2, SM1, m.load point, m.load point + 1#256, HV,
              m.load 64#256, LV, m1.load 64#256, W12, HV + LV, BitVec.ofNat 256 (2 ^ LV.toNat),
              BitVec.ofNat 256 LV.toNat, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25,
              mX.load 64#256, oor', m3.load 64#256, SE, W30, W31, w32,
                BitVec.ofNat 256 (evals.toNat + 32 + 32 * (a * 2 ^ LV.toNat + b)), IE,
                BitVec.ofNat 256 ((mX.load 64#256).toNat + 32 + 32 * a),
                BitVec.ofNat 256 (∑ j ∈ Finset.range b,
                  (radLo (packed ((evalEq (ps.drop HV.toNat)).getD j 0))).toNat *
                  (vs.getD (a * 2 ^ LV.toNat + j) 0).toNat),
                BitVec.ofNat 256 (∑ j ∈ Finset.range b,
                  (radHi (packed ((evalEq (ps.drop HV.toNat)).getD j 0))).toNat *
                  (vs.getD (a * 2 ^ LV.toNat + j) 0).toNat),
                BitVec.ofNat 256 (free m3 + 64 * b), w39, 0, 0, 0, 0] ∧
              b ≤ 2 ^ LV.toNat ∧
              (oor' = 0 ↔ ∀ j, j < a * 2 ^ LV.toNat + b → (vs.getD j 0).toNat < 2130706433) ∧
              m2 = mM) ?_ ?_
            · exact ⟨0, oor, w39, rfl, Nat.zero_le _, hoor, rfl⟩
            rintro l m2 ⟨b, oor', w39', rfl, hb, hoor', rfl⟩
            have hsplit : 2 ^ ps.length = 2 ^ HV.toNat * 2 ^ LV.toNat := by
              rw [← pow_add, hHVn, hLVn]
              congr 1
              omega
            yul_run using henv
            all_goals yul_vars
            · rename_i wd hx _ hd
              rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
                hSEn] at hx
              have hbc : b = 2 ^ LV.toNat := by omega
              subst hbc
              rw [← BitVec.ofNat_add, show (mX.load 64#256).toNat + 32 + 32 * a + 32 =
                (mX.load 64#256).toNat + 32 + 32 * (a + 1) from by omega] at hd
              subst hd
              have a0 := ofNat_toNat_lt (x := (mX.load 64#256).toNat + 32 + 32 * a) (by omega)
              have hmul : (a + 1) * 2 ^ LV.toNat = a * 2 ^ LV.toNat + 2 ^ LV.toNat := by ring
              refine fun _ => ⟨a + 1, oor',
                BitVec.ofNat 256 (∑ j ∈ Finset.range (2 ^ LV.toNat),
                  (radLo (packed ((evalEq (ps.drop HV.toNat)).getD j 0))).toNat *
                    (vs.getD (a * 2 ^ LV.toNat + j) 0).toNat),
                BitVec.ofNat 256 (∑ j ∈ Finset.range (2 ^ LV.toNat),
                  (radHi (packed ((evalEq (ps.drop HV.toNat)).getD j 0))).toNat *
                    (vs.getD (a * 2 ^ LV.toNat + j) 0).toNat),
                BitVec.ofNat 256 (free m3 + 64 * 2 ^ LV.toNat), w39', ?_, by omega, ?_,
                fun a'' ha'' => ?_, fun i hi => ?_⟩
              · rw [hmul]
              · rw [hmul]
                exact hoor'
              · by_cases e : a'' = a
                · subst e
                  rw [Machine.load_store, innerW, baseOut, or_regroup]
                · have b0 := ofNat_toNat_lt (x := (mX.load 64#256).toNat + 32 + 32 * a'')
                    (by omega)
                  rw [Machine.load_store_ne _ _ (by omega)]
                  exact hIn a'' (by omega)
              · rw [Machine.byte_store_ne _ _ (by omega)]
                exact hkM i hi
            · rename_i v src' oor2 lo' hi' wn hltb _ hv hsrc ho _ hlo _ hhi hw
              rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega), hSEn]
                at hltb
              have hb' : b < 2 ^ LV.toNat := by omega
              have hidx : a * 2 ^ LV.toNat + b < vs.length := by
                rw [hsz, hsplit]
                calc a * 2 ^ LV.toNat + b < (a + 1) * 2 ^ LV.toNat := by rw [Nat.add_mul]; omega
                  _ ≤ 2 ^ HV.toNat * 2 ^ LV.toNat := Nat.mul_le_mul_right _ ha'
              have hq := elem_toNat (p := evals) (j := a * 2 ^ LV.toNat + b) (by omega)
              rw [elem_ofNat (by omega), load_kept (fun i h1 h2 => hkM i (Or.inl (by omega))),
                hES _ hidx] at hv
              subst hv
              have a0 := ofNat_toNat_lt (x := free m3 + 64 * b) (by omega)
              have a1 := ofNat_toNat_lt (x := free m3 + 64 * b + 32) (by omega)
              have elo : ∀ (f : ℕ → ℕ) (X V : Word), X.toNat * V.toNat = f b →
                  BitVec.ofNat 256 (∑ j ∈ Finset.range b, f j) + X * V =
                    BitVec.ofNat 256 (∑ j ∈ Finset.range (b + 1), f j) := by
                intro f X V hf
                rw [Finset.sum_range_succ, BitVec.ofNat_add, ← hf, BitVec.ofNat_mul,
                  BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
              rw [load_kept (fun i h1 h2 => hkM i (Or.inr (by omega))), (hSp b hb').1,
                elo (fun j => (radLo (packed ((evalEq (ps.drop HV.toNat)).getD j 0))).toNat *
                  (vs.getD (a * 2 ^ LV.toNat + j) 0).toNat) _ _ rfl] at hlo
              rw [← BitVec.ofNat_add (free m3 + 64 * b) 32,
                load_kept (fun i h1 h2 => hkM i (Or.inr (by omega))), (hSp b hb').2,
                elo (fun j => (radHi (packed ((evalEq (ps.drop HV.toNat)).getD j 0))).toNat *
                  (vs.getD (a * 2 ^ LV.toNat + j) 0).toNat) _ _ rfl] at hhi
              rw [← BitVec.ofNat_add, show evals.toNat + 32 + 32 * (a * 2 ^ LV.toNat + b) + 32 =
                evals.toNat + 32 + 32 * (a * 2 ^ LV.toNat + (b + 1)) from by omega] at hsrc
              rw [← BitVec.ofNat_add, show free m3 + 64 * b + 64 = free m3 + 64 * (b + 1) from by
                omega] at hw
              subst hsrc ho hlo hhi hw
              refine fun _ => ⟨b + 1, _, vs.getD (a * 2 ^ LV.toNat + b) 0, rfl, by omega, ?_,
                trivial⟩
              constructor
              · intro h0 j hj
                have h0' := BitVec.or_eq_zero_iff.mp h0
                have h2 := (flag_zero _).mp h0'.2
                by_cases e : j = a * 2 ^ LV.toNat + b
                · subst e
                  exact h2
                · exact hoor'.mp h0'.1 j (by omega)
              · intro hall
                exact BitVec.or_eq_zero_iff.mpr ⟨hoor'.mpr fun j hj => hall j (by omega),
                  (flag_zero _).mpr (hall _ (by omega))⟩
        · rename_i c w30' w31' hlt _ hc _ _ h30 h31
          rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega), hSEn]
            at hlt
          have hk' : k < 2 ^ LV.toNat := by omega
          have hq := elem_toNat (p := m1.load 64#256) (j := k) (by omega)
          rw [elem_ofNat (by omega), load_kept (fun b h1 h2 => hkS b (by omega)), hL3 k hk'] at hc
          rw [← BitVec.ofNat_add] at h30 h31
          subst hc h30 h31
          have a0 := ofNat_toNat_lt (x := free m3 + 64 * k) (by omega)
          rw [← BitVec.ofNat_add]
          have a1 := ofNat_toNat_lt (x := free m3 + 64 * k + 32) (by omega)
          refine fun _ => ⟨k + 1, packed ((evalEq (ps.drop HV.toNat)).getD k 0), ?_, by omega,
            fun j hj => ?_, fun b hb => ?_⟩
          · rw [show (m1.load 64#256).toNat + 32 + 32 * (k + 1) =
              (m1.load 64#256).toNat + 32 + 32 * k + 32 from by omega,
              show free m3 + 64 * (k + 1) = free m3 + 64 * k + 64 from by omega]
          · by_cases hjk : j = k
            · subst hjk
              exact ⟨by rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]; rfl,
                by rw [Machine.load_store]; rfl⟩
            · have b0 := ofNat_toNat_lt (x := free m3 + 64 * j) (by omega)
              have b1 := ofNat_toNat_lt (x := free m3 + 64 * j + 32) (by omega)
              rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
                Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
              exact hSp j (by omega)
          · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
            exact hkS b hb
      · rename_i hlt
        rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)] at hlt
        refine checked_add_spec fun hadd => ?_
        rw [one_one]
        yul_run using henv
        yul_vars
        have eidx : HV + BitVec.ofNat 256 i = BitVec.ofNat 256 (HV.toNat + i) := by
          rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [eidx]
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w16' h16
        rw [(hpl mX hT1 (HV.toNat + i) (by omega)).2, ← getD_drop'] at h16
        subst h16
        yul_run using henv
        yul_vars
        rename_i w17' h17
        subst h17
        have hlenT : (evalEq ((ps.drop HV.toNat).take i)).length = 2 ^ i := by
          rw [evalEq_length, List.length_take, Nat.min_eq_left (by omega)]
        have hT' : ∀ a, a < 2 ^ i →
            (evalEq ((ps.drop HV.toNat).take (i + 1))).getD (2 * a) 0 =
              (evalEq ((ps.drop HV.toNat).take i)).getD a 0 *
                (1 - (ps.drop HV.toNat).getD i 0) ∧
            (evalEq ((ps.drop HV.toNat).take (i + 1))).getD (2 * a + 1) 0 =
              (evalEq ((ps.drop HV.toNat).take i)).getD a 0 * (ps.drop HV.toNat).getD i 0 :=
          fun a ha => by
            rw [evalEq_take_succ (by omega)]
            exact getD_flatMap_pair _ _ _ a (by rw [hlenT]; exact ha)
        have hpow : 2 ^ (i + 1) ≤ 2 ^ LV.toNat := Nat.pow_le_pow_right (by omega) (by omega)
        have hpi : 2 ^ i ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
        refine SExecs.loop ?_
        refine STurns.inv (fun l m2 => ∃ (j : ℕ) (w18 w19 w20 w21 w22 w23 w24 w25 : Word),
          l = [evals, point, 0#256, m.load evals, F2, SM1, m.load point, m.load point + 1#256, HV,
            m.load 64#256, LV, m1.load 64#256, W12, HV + LV, BitVec.ofNat 256 (2 ^ i), BitVec.ofNat 256 i,
            packed ((ps.drop HV.toNat).getD i 0), BitVec.ofNat 256 j,
            w18, w19, w20, w21, w22, w23, w24, w25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
          j ≤ 2 ^ i ∧
          (∀ idx, idx < j → m2.load (m1.load 64#256 + BitVec.ofNat 256 idx <<< 5 + 32#256) =
            packed ((evalEq ((ps.drop HV.toNat).take i)).getD idx 0)) ∧
          (∀ idx, 2 * j ≤ idx → idx < 2 ^ (i + 1) →
            m2.load (m1.load 64#256 + BitVec.ofNat 256 idx <<< 5 + 32#256) =
              packed ((evalEq ((ps.drop HV.toNat).take (i + 1))).getD idx 0)) ∧
          TabFr m1 m0 m2 (1#256 <<< LV.toNat)) ?_ ?_
        · exact ⟨2 ^ i, w18, w19, w20, w21, w22, w23, w24, w25, rfl, Nat.le_refl _, hTab,
            fun idx h1 h2 => absurd h2 (by rw [pow_succ]; omega), hT1⟩
        rintro l m2 ⟨j, w18, w19, w20, w21, w22, w23, w24, w25, rfl, hj, hlo, hhi, hT2⟩
        yul_run using henv
        all_goals yul_vars
        · rename_i w6 w7 hj0 h6 h7
          subst h6 h7
          have hj0' : j = 0 := by
            have e := congrArg BitVec.toNat hj0
            rw [BitVec.toNat_ofNat] at e
            change _ = 0 at e
            omega
          subst hj0'
          refine fun _ => ⟨i + 1, packed ((ps.drop HV.toNat).getD i 0), 0#256, w18, w19, w20, w21,
            w22, w23, w24, w25, ?_, by omega,
            fun idx hidx => hhi idx (Nat.zero_le _) hidx, hT2⟩
          rw [shl1, pow_succ, Nat.mul_comm (2 ^ i) 2, BitVec.ofNat_add]
        · rename_i w11' w12' hjn h11 _ _
          subst h11
          obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 :=
            Nat.exists_eq_succ_of_ne_zero (fun h0 => hjn (by rw [h0]; rfl))
          rw [BitVec.ofNat_add, add_one_not]
          refine index_dyn_spec fun _ => ?_
          rw [one_one]
          intro _
          rw [hlo a (by omega)]
          refine fun_mulPacked_spec ?_
          rw [one_one, mulW_packed]
          intro w13' h13
          subst h13
          yul_run using henv
          yul_vars
          refine index_dyn_spec fun _ => ?_
          rw [one_one]
          intro _
          rw [hlo a (by omega)]
          refine usr_subLanes_spec ?_
          rw [one_one, subW_packed]
          intro w14' h14
          subst h14
          yul_run using henv
          yul_vars
          rename_i w12b h12b _ _ w15' w16' w17' h15 _ _ h17 _
          subst h12b h15 h17
          have e15 : (BitVec.ofNat 256 a + 1#256) <<< 1 = BitVec.ofNat 256 (2 * a) + 2#256 := by
            rw [← BitVec.ofNat_add, shl1, show 2 * (a + 1) = 2 * a + 2 from by ring, BitVec.ofNat_add]
          rw [e15, add_two_back]
          refine index_dyn_spec fun _ => ?_
          rw [one_one]
          intro _
          yul_run using henv
          yul_vars
          rename_i w16b h16b w18' h18 _
          subst h16b h18
          rw [add_two_not, ← BitVec.ofNat_add]
          refine index_dyn_spec fun _ => ?_
          rw [one_one]
          intro _
          yul_run using henv
          yul_vars
          rename_i w10' h10
          subst h10
          rw [add_one_not]
          have hp2 : 2 ^ (i + 1) = 2 * 2 ^ i := by
            rw [pow_succ]
            omega
          have hb : ∀ idx, idx < 2 ^ (i + 1) → (m1.load 64#256).toNat + 32 * idx + 32 < 2 ^ 64 :=
            fun idx hidx => by omega
          refine fun _ => ⟨a, BitVec.ofNat 256 a, 0#256,
            packed ((evalEq (List.take i (ps.drop HV.toNat))).getD a 0 * (ps.drop HV.toNat).getD i 0),
            packed ((evalEq (List.take i (ps.drop HV.toNat))).getD a 0 -
              (evalEq (List.take i (ps.drop HV.toNat))).getD a 0 * (ps.drop HV.toNat).getD i 0),
            BitVec.ofNat 256 (2 * a) + 2#256, 0#256, BitVec.ofNat 256 (2 * a),
            BitVec.ofNat 256 (2 * a + 1), rfl, by omega, fun idx hidx => ?_, fun idx h1 h2 => ?_,
            (hT2.store _ hf1 (by omega)).store _ hf1 (by omega)⟩
          · rw [load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega),
              load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega)]
            exact hlo idx (by omega)
          · by_cases e1 : idx = 2 * a
            · subst e1
              rw [load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega),
                Machine.load_store, (hT' a (by omega)).1, mul_sub, mul_one]
            · by_cases e2 : idx = 2 * a + 1
              · subst e2
                rw [Machine.load_store, (hT' a (by omega)).2]
              · rw [load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega),
                  load_store_elem _ _ (hb _ (by omega)) (hb _ (by omega)) (by omega)]
                exact hhi idx (by omega) h2
    · rename_i _ _ _ _ _ hz1 hz2
      rw [bool_eq_zero, decide_eq_false_iff_not] at hz2
      exact absurd hz1 hz2
  · rename_i hz1 hz2 _ _ _ _ _ _ _
    rw [bool_eq_zero, decide_eq_false_iff_not] at hz2
    exact absurd hz1 hz2

end ZkEvm
