module

public import ZkEvm.Sumcheck
public import ZkEvm.Radix

@[expose] public section

/-! The split equality table and radix-80 blocks of the multilinear evaluation. -/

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
theorem radix80OutN_packed {n : ℕ} (hn : n ≤ 2 ^ 16) {s : ℕ → Word} {w : ℕ → EF}
    (hs : ∀ j, j < n → (s j).toNat < 2130706433) :
    radix80Out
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
  rw [packed_lanes, radix80Out_toNat hA hB b0 b1 b3]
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
  radix80Out
    (BitVec.ofNat 256 (∑ j ∈ Finset.range B,
      (radLo (packed (Lt.getD j 0))).toNat * (vs.getD (a * B + j) 0).toNat))
    (BitVec.ofNat 256 (∑ j ∈ Finset.range B,
      (radHi (packed (Lt.getD j 0))).toNat * (vs.getD (a * B + j) 0).toNat))

/-- For scalars in range, the block's word is the scalars' inner product with the weights. -/
theorem innerW_packed {Lt : List EF} {vs : List Word} {B a : ℕ} (hB : B ≤ 2 ^ 16)
    (hv : ∀ j, j < B → (vs.getD (a * B + j) 0).toNat < 2130706433) :
    innerW Lt vs B a = packed (∑ j ∈ Finset.range B,
      EF.ofBase (((vs.getD (a * B + j) 0).toNat : ℕ) : F) * Lt.getD j 0) :=
  radix80OutN_packed hB (s := fun j => vs.getD (a * B + j) 0) (w := fun j => Lt.getD j 0) hv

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

end ZkEvm
