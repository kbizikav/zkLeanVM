module

public import ZkEvm.Sumcheck

@[expose] public section

/-!
# The table of the eq polynomial

`eqTable` of the contracts fills a new array with the Lean verifier's `evalEq` of the first
`count` coordinates of a point: one coordinate a turn, each element replaced by two, from the
top of the table down so that the table is doubled in place.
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
def TabFr (m m0 m1 : Machine) (count : Word) : Prop :=
  m1.load (m.load 64#256) = 1#256 <<< count.toNat ∧ m1.load 64#256 = m0.load 64#256 ∧
    ∀ b, b < free m → ¬(64 ≤ b ∧ b < 96) → m1.byte b = m.byte b

/-- A store of an element of the table keeps `TabFr`. -/
theorem TabFr.store {m m0 m1 : Machine} {count : Word} (v : Word) {a : ℕ}
    (h : TabFr m m0 m1 count) (hf : 128 ≤ free m) (ha : free m + 32 * a + 32 < 2 ^ 64) :
    TabFr m m0 (m1.store (m.load 64#256 + BitVec.ofNat 256 a <<< 5 + 32#256) v) count := by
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
      free m' = free m + 32 + 32 * 2 ^ count.toNat →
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
        26959946667150639794667015087019630673637144422540572481103610249216#256) count := by
      have := TabFr.store (m1 := m0) (a := 0) (count := count)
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
    have hpl : ∀ (m1 : Machine), TabFr m m0 m1 count → ∀ i, i < ps.length →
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
        packed ((evalEq (ps.take i)).getD idx 0)) ∧ TabFr m m0 m1 count) ?_ ?_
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
      refine h hnz hz m1 ⟨?_, ?_, fun j hj => ?_⟩ ?_ hT1.2.2
      · rw [hT1.1, hN, List.length_map, hlenT]
      · rw [List.length_map, hlenT]
        omega
      · rw [List.length_map, hlenT] at hj
        rw [hTab j hj, getD_map_packed (by rw [hlenT]; exact hj)]
      · show (m1.load 64#256).toNat = _
        rw [hT1.2.1]
        exact hFf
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
            packed ((evalEq (ps.take (i + 1))).getD idx 0)) ∧ TabFr m m0 m2 count) ?_ ?_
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

end ZkEvm
