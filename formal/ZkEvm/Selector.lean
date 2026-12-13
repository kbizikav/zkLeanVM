module

public import ZkEvm.Statement

@[expose] public section

/-!
# The selector of an index

A statement's value at the selector `i` has the weight `eq(point, bits of i)` on the coordinates
its point leaves. The contracts' `selector` computes it with a cache: a binary heap whose node
`2 ^ d + i` holds the product for the first `d` coordinates and the index `i`. It walks up from the
deepest cached node to one that is filled, walks back down filling the nodes it passes, then
multiplies in the coordinates past the cache. The result is the Lean verifier's `eqAtIndex`
(`fun_selector_spec`), whatever the cache held, as long as what it held was right (`SelCache`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- One more coordinate of a selector: the index's last bit picks its factor. -/
theorem eqAtIndex_succ (pt : List EF) (I d : ℕ) :
    eqAtIndex pt I (d + 1) = eqAtIndex pt (I >>> 1) d *
      (if I % 2 = 1 then pt.getD d 0 else 1 - pt.getD d 0) := by
  unfold eqAtIndex
  rw [List.range_succ, List.map_append, List.map_singleton, prod_snoc]
  congr 1
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    show (if (I >>> (d + 1 - 1 - j)) % 2 = 1 then _ else _) =
      if ((I >>> 1) >>> (d - 1 - j)) % 2 = 1 then _ else _
    rw [← Nat.shiftRight_add, show 1 + (d - 1 - j) = d + 1 - 1 - j from by omega]
  · show (if (I >>> (d + 1 - 1 - d)) % 2 = 1 then _ else _) = _
    rw [show d + 1 - 1 - d = 0 from by omega, Nat.shiftRight_zero]

/-- The index's leading bits, one more of them. -/
theorem shr_step {I c d : ℕ} (h : d < c) :
    I >>> (c - (d + 1)) >>> 1 = I >>> (c - d) ∧
      I >>> (c - (d + 1)) = 2 * (I >>> (c - d)) + (I >>> (c - (d + 1))) % 2 := by
  have e : I >>> (c - (d + 1)) >>> 1 = I >>> (c - d) := by
    rw [← Nat.shiftRight_add, show c - (d + 1) + 1 = c - d from by omega]
  refine ⟨e, ?_⟩
  rw [← e, Nat.shiftRight_eq_div_pow _ 1]
  omega

/-- The leading bits of an index below `2 ^ c`. -/
theorem shr_lt {I c d : ℕ} (hI : I < 2 ^ c) (h : d ≤ c) : I >>> (c - d) < 2 ^ d := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    show d + (c - d) = c from by omega]
  exact hI

/-- A heap key names its level and its index. -/
theorem key_inj {d e i j : ℕ} (h : 2 ^ d + i = 2 ^ e + j) (hi : i < 2 ^ d) (hj : j < 2 ^ e) :
    d = e ∧ i = j := by
  have hde : d = e := by
    rcases Nat.lt_trichotomy d e with hlt | heq | hgt
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_of_lt hlt)
      rw [Nat.pow_succ] at this
      omega
    · exact heq
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.succ_le_of_lt hgt)
      rw [Nat.pow_succ] at this
      omega
  subst hde
  exact ⟨rfl, by omega⟩

/-- A stored node without its mark. -/
theorem packed_unmark (e : EF) :
    (packed e ||| 1#256) &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639934#256 =
      packed e := by
  apply BitVec.eq_of_toNat_eq
  have hp := packed_toNat e
  have hlt := packedNat_lt e
  have hev : packedNat e % 2 = 0 := by
    unfold packedNat
    omega
  rw [BitVec.toNat_and, BitVec.toNat_or, hp, show (1#256 : Word).toNat = 1 from rfl,
    show (115792089237316195423570985008687907853269984665640564039457584007913129639934#256 :
      Word).toNat = 115792089237316195423570985008687907853269984665640564039457584007913129639934
      from rfl]
  have e1 : packedNat e ||| 1 = packedNat e + 1 := by
    have := or_disj 1 (packedNat e / 2) 1 (by omega)
    rw [show 2 ^ 1 * (packedNat e / 2) = packedNat e from by omega] at this
    exact this
  rw [e1, and_split 1,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639934 % 2 ^ 1 =
      0 from by norm_num,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639934 / 2 ^ 1 =
      2 ^ 255 - 1 from by norm_num, Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Half a key. -/
theorem shr1 (k : ℕ) (hk : k < 2 ^ 256) : (BitVec.ofNat 256 k >>> 1 : Word) = BitVec.ofNat 256 (k / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The place of a key's parent, as the contract computes it from the key. -/
theorem half_addr (k : ℕ) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 256 k <<< 4 &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639904#256 : Word) =
      BitVec.ofNat 256 (k / 2) <<< 5 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,
    show (115792089237316195423570985008687907853269984665640564039457584007913129639904#256 :
      Word).toNat = 115792089237316195423570985008687907853269984665640564039457584007913129639904
      from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, and_split 5,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639904 % 2 ^ 5 =
      0 from by norm_num,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639904 / 2 ^ 5 =
      2 ^ 251 - 1 from by norm_num, Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A key's child. -/
theorem child_key (k b : ℕ) (hb : b < 2) :
    (BitVec.ofNat 256 k <<< 1 ||| BitVec.ofNat 256 b : Word) = BitVec.ofNat 256 (2 * k + b) := by
  rw [shl1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 256)]
  have := or_disj 1 (2 * k % 2 ^ 256 / 2) b (by omega)
  rw [show 2 ^ 1 * (2 * k % 2 ^ 256 / 2) = 2 * k % 2 ^ 256 from by omega] at this
  rw [this]
  omega

/-- The cache of a point's selectors: a heap of depth `D` at `N` whose node `2 ^ d + i` is zero
or holds, with bit zero set, the selector of the index `i` on the first `d` coordinates. -/
structure SelCache (m : Machine) (cache : Word) (pt : List EF) (D : ℕ) (N : Word) : Prop where
  depth : m.load cache = BitVec.ofNat 256 D
  le : D ≤ 10
  nodes : m.load (cache + 32#256) = N
  node : ∀ d i, d ≤ D → i < 2 ^ d →
    m.load (N + BitVec.ofNat 256 (2 ^ d + i) <<< 5 + 32#256) = 0 ∨
    m.load (N + BitVec.ofNat 256 (2 ^ d + i) <<< 5 + 32#256) = packed (eqAtIndex pt i d) ||| 1#256

/-- One less. -/
theorem toNat_dec {x : Word} (h : 1 ≤ x.toNat) : (x + ~~~0#256).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_add, show (~~~0#256 : Word).toNat = 2 ^ 256 - 1 from rfl]
  have := x.isLt
  omega

/-- A bit of the index. -/
theorem bit_toNat (x : Word) (n : ℕ) : (x >>> n &&& 1#256).toNat = (x.toNat >>> n) % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (1#256 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod]

set_option maxHeartbeats 1000000 in
/-- The end of `selector`: the coordinates past the cached ones. -/
theorem selector_tail (henv : env.self.funs = funs) {cache point index count : Word}
    {pt : List EF} {d0 : ℕ}
    {x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : Word}
    {Q : Flow → List Word → Machine → Prop}
    (hP : Arr m point (pt.map packed)) (hc : count.toNat ≤ pt.length) (hd : d0 ≤ count.toNat)
    (h : ∀ l', l'.getD 4 0 = packed (eqAtIndex pt index.toNat count.toNat) → Q .next l' m) :
    SExecs R env (fun_selector.body.drop 11)
      [cache, point, index, count,
        packed (eqAtIndex pt (index.toNat >>> (count.toNat - d0)) d0), x5, x6, x7, x8,
        BitVec.ofNat 256 d0, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22]
      m Q := by
  have hP' := hP
  obtain ⟨hpl, hpf, hpe⟩ := hP
  rw [List.length_map] at hpl hpf
  simp only [fun_selector, List.drop_succ_cons, List.drop_zero]
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (d : ℕ) (y19 y20 y21 y22 : Word),
    l = [cache, point, index, count,
      packed (eqAtIndex pt (index.toNat >>> (count.toNat - d)) d), x5, x6, x7, x8,
      BitVec.ofNat 256 d, x10, x11, x12, x13, x14, x15, x16, x17, x18, y19, y20, y21, y22] ∧
    d ≤ count.toNat ∧ m' = m) ?_ ?_
  · exact ⟨d0, _, _, _, _, rfl, hd, rfl⟩
  rintro l m1 ⟨d, y19, y20, y21, y22, rfl, hdc, rfl⟩
  have hc64 : count.toNat < 2 ^ 64 := by omega
  yul_run using henv
  all_goals yul_vars
  · rename_i hex
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega)] at hex
    have hde : d = count.toNat := by omega
    subst hde
    refine h _ ?_
    rw [Nat.sub_self, Nat.shiftRight_zero]
    rfl
  rename_i hlt
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega)] at hlt
  refine checked_sub_spec fun _ => ?_
  rw [one_one]
  intro w19 h19
  have t19 : w19.toNat = count.toNat - d := by
    rw [h19, BitVec.toNat_sub, ofNat_toNat_lt (by omega)]
    omega
  clear h19
  have hs := eqAtIndex_succ pt (index.toNat >>> (count.toNat - (d + 1))) d
  rw [(shr_step hlt).1] at hs
  yul_run using henv
  all_goals yul_vars
  all_goals (
    rename_i w20 w21 h21 w22 h20 _ h22 hb
    subst h21 h20 h22
    have t20 : (w19 + ~~~0#256).toNat = count.toNat - (d + 1) := by
      rw [toNat_dec (by omega), t19]
      omega
    rw [t20] at hb
    have hbit := bit_toNat index (count.toNat - (d + 1))
    refine index_dyn_spec fun _ => ?_
    rw [one_one]
    intro _
    rw [elemAddr, hP'.at (by omega)])
  · rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hb
    have hb1 : (index.toNat >>> (count.toNat - (d + 1))) % 2 = 1 := by
      have : (index >>> (count.toNat - (d + 1)) &&& 1#256).toNat ≠ 0 := fun h0 =>
        hb (BitVec.eq_of_toNat_eq h0)
      omega
    rw [ite_eq_left hb1] at hs
    yul_run using henv
    yul_vars
    rename_i w21 h21
    subst h21
    refine fun_mulPacked_spec ?_
    rw [one_one, mulW_packed, ← hs]
    intro w4 h4
    subst h4
    yul_run using henv
    yul_vars
    rename_i wd hwd
    rw [← BitVec.ofNat_add] at hwd
    subst hwd
    exact fun _ => ⟨d + 1, _, _, _, _, rfl, by omega, trivial⟩
  · rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
      at hb
    have hb0 : ¬(index.toNat >>> (count.toNat - (d + 1))) % 2 = 1 := by
      rw [hb] at hbit
      have : (0 : Word).toNat = 0 := rfl
      omega
    rw [ite_eq_right hb0] at hs
    refine usr_subLanes_48210_spec ?_
    rw [one_one, ← packed_one, subW_packed]
    yul_run using henv
    yul_vars
    rename_i w21 h21
    subst h21
    refine fun_mulPacked_spec ?_
    rw [one_one, mulW_packed, ← hs]
    intro w4 h4
    subst h4
    yul_run using henv
    yul_vars
    rename_i wd hwd
    rw [← BitVec.ofNat_add] at hwd
    subst hwd
    exact fun _ => ⟨d + 1, _, _, _, _, rfl, by omega, trivial⟩

/-- A node of the cache filled in. -/
theorem SelCache.store {cache N : Word} {pt : List EF} {D : ℕ} (hC : SelCache m cache pt D N)
    (hN : N.toNat + 32 + 32 * 2 ^ (D + 1) < 2 ^ 64) (hcb : cache.toNat + 64 < 2 ^ 64)
    (hNc : cache.toNat + 64 ≤ N.toNat + 32 ∨ N.toNat + 32 + 32 * 2 ^ (D + 1) ≤ cache.toNat)
    {d i : ℕ} (hd : d ≤ D) (hi : i < 2 ^ d) :
    SelCache (m.store (N + BitVec.ofNat 256 (2 ^ d + i) <<< 5 + 32#256)
      (packed (eqAtIndex pt i d) ||| 1#256)) cache pt D N ∧
    ∀ j, ¬(N.toNat + 32 ≤ j ∧ j < N.toNat + 32 + 32 * 2 ^ (D + 1)) →
      (m.store (N + BitVec.ofNat 256 (2 ^ d + i) <<< 5 + 32#256)
        (packed (eqAtIndex pt i d) ||| 1#256)).byte j = m.byte j := by
  have hkb : ∀ d' i', d' ≤ D → i' < 2 ^ d' → 2 ^ d' + i' < 2 ^ (D + 1) := fun d' i' h1 h2 => by
    have := Nat.pow_le_pow_right (n := 2) (by omega) h1
    rw [Nat.pow_succ]
    omega
  have hk := hkb d i hd hi
  have ta := elem_toNat (p := N) (j := 2 ^ d + i) (by omega)
  have tc32 := toNat_addLit (a := cache) (k := 32) (by omega)
  refine ⟨⟨?_, hC.le, ?_, fun d' i' hd' hi' => ?_⟩, fun j hj => ?_⟩
  · rw [Machine.load_store_ne _ _ (by omega)]
    exact hC.depth
  · rw [Machine.load_store_ne _ _ (by omega)]
    exact hC.nodes
  · by_cases hkk : 2 ^ d' + i' = 2 ^ d + i
    · obtain ⟨rfl, rfl⟩ := key_inj hkk hi' hi
      exact Or.inr (Machine.load_store _ _ _)
    · have hk' := hkb d' i' hd' hi'
      have ta' := elem_toNat (p := N) (j := 2 ^ d' + i') (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact hC.node d' i' hd' hi'
  · exact Machine.byte_store_ne _ _ (by omega)

set_option maxHeartbeats 2000000 in
/-- The middle of `selector`: the cached coordinates, then the rest. -/
theorem selector_block (henv : env.self.funs = funs) {cache point index count N : Word}
    {pt : List EF} {D c' : ℕ} {x5 x6 x8 cw : Word} {Q : Flow → List Word → Machine → Prop}
    (hC : SelCache m cache pt D N) (hP : Arr m point (pt.map packed))
    (hN : N.toNat + 32 + 32 * 2 ^ (D + 1) < 2 ^ 64)
    (hNp : point.toNat + 32 + 32 * pt.length ≤ N.toNat + 32 ∨
      N.toNat + 32 + 32 * 2 ^ (D + 1) ≤ point.toNat)
    (hNc : cache.toNat + 64 ≤ N.toNat + 32 ∨ N.toNat + 32 + 32 * 2 ^ (D + 1) ≤ cache.toNat)
    (hcb : cache.toNat + 64 < 2 ^ 64)
    (hc : count.toNat ≤ pt.length) (hI : index.toNat < 2 ^ count.toNat)
    (hc256 : count.toNat < 256) (hcw : cw = BitVec.ofNat 256 c') (hcD : c' ≤ D)
    (hcc : c' ≤ count.toNat)
    (h : ∀ l' m', l'.getD 4 0 = packed (eqAtIndex pt index.toNat count.toNat) →
      SelCache m' cache pt D N →
      (∀ i, ¬(N.toNat + 32 ≤ i ∧ i < N.toNat + 32 + 32 * 2 ^ (D + 1)) → m'.byte i = m.byte i) →
      Q .next l' m') :
    SExecs R env (fun_selector.body.drop 10)
      [cache, point, index, count, 26959946667150639794667015087019630673637144422540572481103610249216#256, x5, x6, cw, x8, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0] m Q := by
  subst hcw
  rw [show fun_selector.body.drop 10 =
    (fun_selector.body.drop 10).take 1 ++ fun_selector.body.drop 11 from rfl]
  refine SExecs.append _ ?_
  generalize hK : andThen R env (List.drop 11 fun_selector.body) Q = K
  simp only [fun_selector, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero]
  have hD := hC.le
  have hpD : 2 ^ c' ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) hcD
  have hpD10 : 2 ^ D ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hD
  yul_run using henv
  all_goals yul_vars
  rotate_left
  · rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not]
      at hz
    have hc0 : c' = 0 := by
      have := congrArg BitVec.toNat hz
      rw [ofNat_toNat_lt (by omega)] at this
      exact this
    subst hc0 hK
    rw [andThen_next, ← packed_one]
    exact selector_tail henv (d0 := 0) hP hc (Nat.zero_le _) fun l' hl' =>
      h l' m hl' hC fun _ _ => rfl
  rename_i w10 hnz _ h10
  subst h10
  rw [hC.nodes]
  rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hnz
  have hc1 : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · exact absurd (by rw [h0]; rfl) hnz
    · exact h0
  refine checked_sub_spec fun _ => ?_
  rw [one_one]
  yul_run using henv
  yul_vars
  have tc : (BitVec.ofNat 256 c' : Word).toNat = c' := ofNat_toNat_lt (by omega)
  have tsub : (count - BitVec.ofNat 256 c').toNat = count.toNat - c' := by
    rw [BitVec.toNat_sub, tc]
    have := count.isLt
    omega
  rw [tc, tsub]
  have hkey : ∀ d, d ≤ c' → index.toNat >>> (count.toNat - d) < 2 ^ d ∧ 2 ^ d ≤ 2 ^ D ∧
      2 ^ d + index.toNat >>> (count.toNat - d) < 2 ^ (D + 1) := fun d hd => by
    have h1 := shr_lt hI (by omega : d ≤ count.toNat)
    have h2 : 2 ^ d ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [Nat.pow_succ]
    omega
  have hp11 : 2 ^ (D + 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  refine checked_add_spec fun hadd => ?_
  rw [one_one]
  intro w11 h11
  have e11 : w11 = BitVec.ofNat 256 (2 ^ c' + index.toNat >>> (count.toNat - c')) := by
    apply BitVec.eq_of_toNat_eq
    have := (hkey c' (le_refl _)).2.2
    rw [h11, hadd, BitVec.toNat_ushiftRight, ofNat_toNat_lt (by omega), BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  clear h11 hadd
  subst e11
  yul_run using henv
  yul_vars
  rename_i w12a h12a w12 w9 _ h12 h9
  subst h12a h12 h9
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (d : ℕ) (y13 : Word),
    l = [cache, point, index, count, 26959946667150639794667015087019630673637144422540572481103610249216#256, x5, x6, BitVec.ofNat 256 c', x8, BitVec.ofNat 256 d, N,
      BitVec.ofNat 256 (2 ^ d + index.toNat >>> (count.toNat - d)),
      m.load (N + BitVec.ofNat 256 (2 ^ d + index.toNat >>> (count.toNat - d)) <<< 5 + 32#256),
      y13, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧ d ≤ c' ∧ m' = m) ?_ ?_
  · exact ⟨c', 0, rfl, le_refl _, rfl⟩
  rintro l m1 ⟨d, y13, rfl, hdc, rfl⟩
  obtain ⟨hk1, hk2, hk3⟩ := hkey d hdc
  yul_run using henv
  all_goals yul_vars
  · rename_i hc0 _ _
    exact absurd hc0 (by decide)
  · rename_i w13 w4 h13 hnode h4
    subst h13 h4
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hnode
    rcases hC.node d _ (by omega) hk1 with hz | hv
    · exact absurd hz hnode
    rw [hv, packed_unmark]
    clear hnode hv hk1 hk2 hk3
    refine SExecs.loop ?_
    refine STurns.inv (fun l m' => ∃ (e : ℕ) (y12 y13 y14 y15 y16 y17 y18 : Word),
      l = [cache, point, index, count,
        packed (eqAtIndex pt (index.toNat >>> (count.toNat - e)) e), x5, x6,
        BitVec.ofNat 256 c', x8, BitVec.ofNat 256 e, N,
        BitVec.ofNat 256 (2 ^ e + index.toNat >>> (count.toNat - e)), y12, y13, y14, y15, y16,
        y17, y18, 0, 0, 0, 0] ∧ e ≤ c' ∧ SelCache m' cache pt D N ∧
      (∀ i, ¬(N.toNat + 32 ≤ i ∧ i < N.toNat + 32 + 32 * 2 ^ (D + 1)) → m'.byte i = m1.byte i))
      ?_ ?_
    · exact ⟨d, _, _, _, _, _, _, _, rfl, hdc, hC, fun _ _ => rfl⟩
    rintro l m2 ⟨e, y12, y13, y14, y15, y16, y17, y18, rfl, hec, hC2, hk2⟩
    obtain ⟨hk1, hk2', hk3⟩ := hkey e hec
    have hP2 : Arr m2 point (pt.map packed) := Arr.same hP fun i h1 h2 =>
      hk2 i (by rw [List.length_map] at h2; omega)
    yul_run using henv
    all_goals yul_vars
    · rename_i hex
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega), tc]
        at hex
      have hee : e = c' := by omega
      subst hee hK
      rw [andThen_next]
      exact selector_tail henv (d0 := e) hP2 hc (by omega) fun l' hl' => h l' m2 hl' hC2 hk2
    rename_i hlt
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega), tc] at hlt
    refine checked_sub_spec fun _ => ?_
    rw [one_one]
    intro w14 h14
    have t14 : w14.toNat = count.toNat - e := by
      rw [h14, BitVec.toNat_sub, ofNat_toNat_lt (by omega)]
      have := count.isLt
      omega
    clear h14
    have hs := eqAtIndex_succ pt (index.toNat >>> (count.toNat - (e + 1))) e
    obtain ⟨hsh1, hsh2⟩ := shr_step (I := index.toNat) (by omega : e < count.toNat)
    rw [hsh1] at hs
    have hkn := hkey (e + 1) (by omega)
    have hkey' : 2 * (2 ^ e + index.toNat >>> (count.toNat - e)) +
        (index.toNat >>> (count.toNat - (e + 1))) % 2 =
        2 ^ (e + 1) + index.toNat >>> (count.toNat - (e + 1)) := by
      rw [Nat.pow_succ]
      omega
    yul_run using henv
    all_goals yul_vars
    all_goals (
      rename_i w15 w16 w11 w17 h17 w18 h15 _ h16 h11 h18 hb
      subst h17 h15
      have t15 : (w14 + ~~~0#256).toNat = count.toNat - (e + 1) := by
        rw [toNat_dec (by omega), t14]
        omega
      rw [t15] at h16
      have e16 : w16 = BitVec.ofNat 256 ((index.toNat >>> (count.toNat - (e + 1))) % 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [h16, bit_toNat, ofNat_toNat_lt (by omega)]
      clear h16
      subst e16
      rw [child_key _ _ (Nat.mod_lt _ (by omega)), hkey'] at h11
      subst h11 h18
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [elemAddr, hP2.at (by omega)])
    · rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at hb
      have hb1 : (index.toNat >>> (count.toNat - (e + 1))) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (index.toNat >>> (count.toNat - (e + 1))) with h0 | h1
        · exact absurd (by rw [h0]; rfl) hb
        · exact h1
      rw [ite_eq_left hb1] at hs
      yul_run using henv
      yul_vars
      rename_i w17 h17
      subst h17
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed, ← hs]
      intro w4 h4
      subst h4
      yul_run using henv
      yul_vars
      refine increment_spec fun _ => ?_
      rw [one_one, ← BitVec.ofNat_add]
      intro w9 h9
      subst h9
      yul_run using henv
      obtain ⟨hC3, hk3'⟩ := hC2.store (d := e + 1)
        (i := index.toNat >>> (count.toNat - (e + 1))) hN hcb hNc (by omega) hkn.1
      exact fun _ => ⟨e + 1, _, _, _, _, _, _, _, rfl, by omega, hC3, fun i hi => by
        rw [hk3' i hi]
        exact hk2 i hi⟩
    · rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not]
        at hb
      have hb0 : ¬(index.toNat >>> (count.toNat - (e + 1))) % 2 = 1 := fun h1 => by
        rw [h1] at hb
        exact absurd hb (by decide)
      rw [ite_eq_right hb0] at hs
      refine usr_subLanes_48210_spec ?_
      rw [one_one, ← packed_one, subW_packed]
      yul_run using henv
      yul_vars
      rename_i w17 h17
      subst h17
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed, ← hs]
      intro w4 h4
      subst h4
      yul_run using henv
      yul_vars
      refine increment_spec fun _ => ?_
      rw [one_one, ← BitVec.ofNat_add]
      intro w9 h9
      subst h9
      yul_run using henv
      obtain ⟨hC3, hk3'⟩ := hC2.store (d := e + 1)
        (i := index.toNat >>> (count.toNat - (e + 1))) hN hcb hNc (by omega) hkn.1
      exact fun _ => ⟨e + 1, _, _, _, _, _, _, _, rfl, by omega, hC3, fun i hi => by
        rw [hk3' i hi]
        exact hk2 i hi⟩
  · rename_i w13 w11 h13 hnode h11
    rw [shr1 _ (by omega)] at h11
    subst h13 h11
    refine decrement_spec fun hd0 => ?_
    rw [one_one]
    intro w9 h9
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by rw [h0]; rfl) hd0
      · exact h0
    have e9 : w9 = BitVec.ofNat 256 (d - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [h9, toNat_dec (by rw [ofNat_toNat_lt (by omega)]; exact hd1), ofNat_toNat_lt (by omega),
        ofNat_toNat_lt (by omega)]
    clear h9
    subst e9
    have hhalf : (2 ^ d + index.toNat >>> (count.toNat - d)) / 2 =
        2 ^ (d - 1) + index.toNat >>> (count.toNat - (d - 1)) := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have := (shr_step (I := index.toNat) (by omega : d' < count.toNat)).2
      rw [Nat.pow_succ, Nat.add_sub_cancel]
      omega
    yul_run using henv
    yul_vars
    rename_i w12 h12
    rw [half_addr _ (by omega), hhalf] at h12
    subst h12
    rw [hhalf]
    exact fun _ => ⟨d - 1, _, rfl, by omega, trivial⟩

set_option maxHeartbeats 2000000 in
/-- `selector`: the selector of an index on the first `count` coordinates of a point, the Lean
verifier's `eqAtIndex`. It reads the cache and fills in the nodes it passes. -/
theorem fun_selector_spec (henv : env.self.funs = funs) {cache point index count N : Word}
    {pt : List EF} {D : ℕ} {Q : List Word → Machine → Prop}
    (hC : SelCache m cache pt D N) (hP : Arr m point (pt.map packed))
    (hN : N.toNat + 32 + 32 * 2 ^ (D + 1) < 2 ^ 64)
    (hNp : point.toNat + 32 + 32 * pt.length ≤ N.toNat + 32 ∨
      N.toNat + 32 + 32 * 2 ^ (D + 1) ≤ point.toNat)
    (hNc : cache.toNat + 64 ≤ N.toNat + 32 ∨ N.toNat + 32 + 32 * 2 ^ (D + 1) ≤ cache.toNat)
    (hcb : cache.toNat + 64 < 2 ^ 64)
    (h : count.toNat ≤ pt.length → index.toNat < 2 ^ count.toNat → ∀ m',
      SelCache m' cache pt D N →
      (∀ i, ¬(N.toNat + 32 ≤ i ∧ i < N.toNat + 32 + 32 * 2 ^ (D + 1)) → m'.byte i = m.byte i) →
      Q [packed (eqAtIndex pt index.toNat count.toNat)] m') :
    SCall R env fun_selector [cache, point, index, count] m Q := by
  have hpl : (m.load point).toNat = pt.length := by rw [hP.1, List.length_map]
  refine SCall.intro ?_
  rw [← List.take_append_drop 10 fun_selector.body]
  refine SExecs.append _ ?_
  generalize hK : andThen R env (List.drop 10 fun_selector.body) _ = K
  simp only [fun_selector, List.take_succ_cons, List.take_zero, Nat.reduceSub,
    List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  all_goals yul_vars
  rotate_left 2
  · rename_i hz hv _ _ _ _ _
    rw [bool_eq_zero, decide_eq_false_iff_not] at hv
    exact absurd hz hv
  · rename_i hz hv _ _ _ _ _
    rw [bool_eq_zero, decide_eq_false_iff_not] at hv
    exact absurd hz hv
  all_goals (
    rename_i h9 w1 h1 w hw _ h5 hv5 h7 hv7 _ h6 h8 hb h3
    subst h9 h1 hw h5 h7 h6 h8
    rw [h3]
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      hpl] at hv5
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (1#256 : Word).toNat = 1 from rfl, Nat.one_mul] at hv7
    have hc256 : count.toNat < 256 := by
      by_contra hge
      rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))] at hv7
      omega
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hc256)] at hv7
    have hD := hC.le
    have tD : (BitVec.ofNat 256 D : Word).toNat = D := ofNat_toNat_lt (by omega)
    rw [hC.depth] at hb ⊢
    subst hK
    rw [andThen_next])
  · rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not, BitVec.lt_def,
      tD] at hb
    refine selector_block henv hC hP hN hNp hNc hcb (by omega) hv7 hc256 rfl (le_refl _)
      (by omega) fun l' m' hl' hC' hk' => ?_
    show Q [l'.getD 4 0] m'
    rw [hl']
    exact h (by omega) hv7 m' hC' hk'
  · rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not, not_not,
      BitVec.lt_def, tD] at hb
    refine selector_block henv (c' := count.toNat) hC hP hN hNp hNc hcb (by omega) hv7 hc256
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (by omega) (le_refl _)
      fun l' m' hl' hC' hk' => ?_
    show Q [l'.getD 4 0] m'
    rw [hl']
    exact h (by omega) hv7 m' hC' hk'

end ZkEvm
