module

public import ZkEvm.Observe

@[expose] public section

/-!
# The contracts' reading of extension elements

`readExtension` reads `n` extension elements, twenty bytes each, and zeros up to a whole thirty-two
bytes. It turns each element's bytes within a word (`swapW`: the five coefficients in the word's
lanes, as the contracts hold an element), checks the coefficients to be below the prime
(`swapBad`), stores the words in a new array and absorbs the bytes. The word's bits are followed
one by one (`swapW_eq`), and the check is `validatePacked`'s (`swap_valid`). The function is the
Lean verifier's `readEFs` (`fun_readExtension_spec`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-! ## Twenty bytes of the proof as an extension element -/

/-- A word with each two bytes turned. -/
def swap8 (V : Word) : Word :=
  (V <<< 8 &&& 115341536360906404779899502576747487978354537254490211650198994186870666100480#256) |||
    (V >>> 8 &&& 450552876409790643671482431940419874915447411150352389258589821042463539455#256)

/-- The word `readExtension` stores for twenty bytes of the proof: each four bytes turned, and
nothing below them. -/
def swapW (V : Word) : Word :=
  (swap8 V <<< 16 &&& 115790322417210952336529717160220497262186272106477679906485762209348373708800#256) |||
    (swap8 V >>> 16 &&& 1766820105243087041267848467410591083712559083655970457557460971211980800#256)

/-- What `readExtension` adds to its flag for them: zero if each four bytes are below the
prime. -/
def swapBad (V : Word) : Word :=
  (swap8 V <<< 16 &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240#256) |||
    ((swap8 V <<< 16 &&& 57894277785072881288030353890118944591287977082672680819345677429064136130560#256 |||
        (swap8 V >>> 16 &&& 1766820105243087041267848467410591083712559083655970457557460971211980800#256)) +
      452312821728632006638659744032470891714787547824814258031432022097081139200#256) &&&
      57896044632138071048499363270101552670898295023804999087140084780284237578240#256

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- The word stored, by its lanes: bit by bit. -/
theorem swapW_eq (V : Word) : swapW V =
    top4le V <<< 224 ||| top4le (V <<< 32) <<< 192 |||
      (top4le (V <<< 64) <<< 160 ||| top4le (V <<< 96) <<< 128) ||| top4le (V <<< 128) <<< 96 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [swapW, swap8, top4le, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- Nothing is below the lanes. -/
theorem swap_low (A B : Word) :
    ((A &&& 115790322417210952336529717160220497262186272106477679906485762209348373708800#256) ||| (B &&& 1766820105243087041267848467410591083712559083655970457557460971211980800#256)) &&&
      79228162514264337593543950335#256 = 0#256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  interval_cases i <;> simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- The lanes' top bits are the first half's. -/
theorem swap_sign (A B : Word) :
    ((A &&& 115790322417210952336529717160220497262186272106477679906485762209348373708800#256) ||| (B &&& 1766820105243087041267848467410591083712559083655970457557460971211980800#256)) &&&
      57896044632138071048499363270101552670898295023804999087140084780284237578240#256 =
      A &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240#256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  interval_cases i <;> simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- The lanes without their top bits. -/
theorem swap_mag (A B : Word) :
    ((A &&& 115790322417210952336529717160220497262186272106477679906485762209348373708800#256) ||| (B &&& 1766820105243087041267848467410591083712559083655970457557460971211980800#256)) &&&
      57896044605178124375071621738586355182371689641756336789803234890035348111360#256 =
      (A &&& 57894277785072881288030353890118944591287977082672680819345677429064136130560#256) ||| (B &&& 1766820105243087041267848467410591083712559083655970457557460971211980800#256) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  interval_cases i <;> simp

/-- The flag not raised: the word stored is one `validatePacked` passes. -/
theorem swap_valid {V : Word} (h : swapBad V = 0) : validW (swapW V) := by
  unfold validW swapW
  rw [swap_low, swap_sign, swap_mag, BitVec.zero_or]
  exact h

/-- The top four bytes of a word shifted by whole elements: the calldata's, further on. -/
theorem top4le_shl (cd : Array UInt8) (p : Nat) {j : Nat} (hj : j < 5) :
    (top4le (wordOfBytes (readBytes cd p 32) <<< (32 * j))).toNat = u32le cd (p + 4 * j) := by
  have hv := (wordOfBytes (readBytes cd p 32)).isLt
  rw [top4le_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  show _ = 2 ^ 24 * (byteAt cd (p + (4 * j + 3))).toNat +
    2 ^ 16 * (byteAt cd (p + (4 * j + 2))).toNat + 2 ^ 8 * (byteAt cd (p + (4 * j + 1))).toNat +
    (byteAt cd (p + 4 * j)).toNat
  rw [calldata_byte cd p (4 * j + 3) (by omega), calldata_byte cd p (4 * j + 2) (by omega),
    calldata_byte cd p (4 * j + 1) (by omega), calldata_byte cd p (4 * j) (by omega)]
  generalize (wordOfBytes (readBytes cd p 32)).toNat = v at hv ⊢
  interval_cases j <;> omega

/-- The word stored for twenty bytes of the calldata: their five elements in its lanes. -/
theorem swapW_lanes (cd : Array UInt8) (p : Nat) :
    (swapW (wordOfBytes (readBytes cd p 32))).toNat =
      lanes5 (u32le cd p) (u32le cd (p + 4)) (u32le cd (p + 8)) (u32le cd (p + 12))
        (u32le cd (p + 16)) := by
  rw [swapW_eq]
  exact assemble (top4le_calldata cd p) (top4le_shl cd p (j := 1) (by decide))
    (top4le_shl cd p (j := 2) (by decide)) (top4le_shl cd p (j := 3) (by decide))
    (top4le_shl cd p (j := 4) (by decide)) (u32le_lt _ _) (u32le_lt _ _) (u32le_lt _ _)
    (u32le_lt _ _) (u32le_lt _ _)

/-- A word `validatePacked` passes, by its lanes: they are below the prime, and the word is the
element's with them as coefficients. -/
theorem valid_lanes {W : Word} {u0 u1 u2 u3 u4 : ℕ} (hv : validW W)
    (hW : W.toNat = lanes5 u0 u1 u2 u3 u4) (h1 : u1 < 2 ^ 32)
    (h2 : u2 < 2 ^ 32) (h3 : u3 < 2 ^ 32) (h4 : u4 < 2 ^ 32) :
    W = packed ⟨natToF u0, natToF u1, natToF u2, natToF u3, natToF u4⟩ ∧
      u0 < P ∧ u1 < P ∧ u2 < P ∧ u3 < P ∧ u4 < P := by
  obtain ⟨e, rfl⟩ := validW_packed hv
  have hp := packed_lanes e
  rw [hW] at hp
  have b0 := lt32 e.c0
  have b1 := lt32 e.c1
  have b2 := lt32 e.c2
  have b3 := lt32 e.c3
  have b4 := lt32 e.c4
  unfold lanes5 at hp
  have e0 : u0 = e.c0.val := by omega
  have e1 : u1 = e.c1.val := by omega
  have e2 : u2 = e.c2.val := by omega
  have e3 : u3 = e.c3.val := by omega
  have e4 : u4 = e.c4.val := by omega
  have nat : ∀ x : F, natToF x.val = x := fun x => Fin.ext (Nat.mod_eq_of_lt x.isLt)
  refine ⟨by rw [e0, e1, e2, e3, e4, nat, nat, nat, nat, nat], e0 ▸ e.c0.isLt, e1 ▸ e.c1.isLt,
    e2 ▸ e.c2.isLt, e3 ▸ e.c3.isLt, e4 ▸ e.c4.isLt⟩

/-! ## What is read, as the Lean verifier has it -/

/-- Coefficients, five by five, as extension elements. -/
theorem embedEF_range : ∀ (n : Nat) (f : Nat → F), Verifier.embedEF ((List.range (5 * n)).map f) =
    (List.range n).map fun j => ⟨f (5 * j), f (5 * j + 1), f (5 * j + 2), f (5 * j + 3),
      f (5 * j + 4)⟩
  | 0, _ => rfl
  | n + 1, f => by
    rw [show 5 * (n + 1) = 5 + 5 * n from by omega, List.range_add, List.map_append,
      List.map_map]
    show Verifier.embedEF (f 0 :: f 1 :: f 2 :: f 3 :: f 4 ::
      (List.range (5 * n)).map (f ∘ fun x => 5 + x)) = _
    rw [Verifier.embedEF, embedEF_range n, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp, Nat.succ_eq_add_one, show 5 * (j + 1) = 5 + 5 * j from by omega,
      Nat.add_assoc]

/-- A word with its last three bits cleared. -/
theorem and_m8 (x : Word) :
    (x &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928#256).toNat = x.toNat / 8 * 8 := by
  have hx := x.isLt
  have e : (x &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928#256).toNat = x.toNat &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928 := by
    rw [BitVec.toNat_and]; rfl
  rw [e, and_split 3, show 115792089237316195423570985008687907853269984665640564039457584007913129639928 % 2 ^ 3 = 0 from by norm_num,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639928 / 2 ^ 3 = 2 ^ 253 - 1 from by norm_num, Nat.and_zero,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A word with its last five bits cleared. -/
theorem and_m32 (x : Word) :
    (x &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = x.toNat / 32 * 32 := by
  have hx := x.isLt
  have e : (x &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = x.toNat &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904 := by
    rw [BitVec.toNat_and]; rfl
  rw [e, and_split 5, show 115792089237316195423570985008687907853269984665640564039457584007913129639904 % 2 ^ 5 = 0 from by norm_num,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639904 / 2 ^ 5 = 2 ^ 251 - 1 from by norm_num, Nat.and_zero,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- No elements: nothing is read. -/
theorem runK_readEFs_zero {s : KState} (hfit : s.offset ≤ s.transcript.size) :
    runK (readEFs 0) s = some ([], s) := by
  have hraw := runK_readRaw (n := 0) (k := 0) rfl hfit
    (chunk_drop_zero hfit fun j _ h2 => absurd h2 (Nat.not_lt_zero _))
  simp only [readEFs, readBase, absorb, runK_bind, hraw, Option.bind_some, List.take_zero,
    List.isEmpty_nil, ↓reduceIte, runK_pure, Nat.mul_zero]
  rfl

set_option maxHeartbeats 1600000 in
/-- `readExtension`: `n` extension elements of the proof, their coefficients checked to be in
range and the rest of the last eight zero, read into a new array and absorbed: the Lean
verifier's `readEFs`. -/
theorem fun_readExtension_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st off len n : Word} {s : KState} {Q : List Word → Machine → Prop}
    (ht : TRel env.calldata m st off len s)
    (h : ∀ m' es s', runK (readEFs n.toNat) s = some (es, s') → es.length = n.toNat →
      TRel env.calldata m' st off len s' → TStep m m' st →
      Arr m' (m.load 64#256) (es.map packed) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * n.toNat) → Q [m.load 64#256] m') :
    SCall R env fun_readExtension [st, off, len, n] m Q := by
  have hr := ht.chal
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hheld := ht.held
  have hp := ht.proof
  have hfits := hp.fits
  refine SCall.intro ?_
  simp only [fun_readExtension, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine checked_add_spec fun hadd => ?_
  yul_run using henv
  yul_vars
  rename_i v12 hv12 hle
  subst hv12
  refine allocate_zero_spec henv hcd (by omega) fun m0 hF hF64 => ?_
  intro w hw
  subst hw
  yul_run using henv
  yul_vars
  rename_i w4 h4 w3 h3 cur0 dst0 end0 hc0 hd0 he0
  subst he0
  subst hd0
  subst hc0
  subst h3
  have hFf := hF.free
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hN : n.toNat < 2 ^ 59 := by omega
  have hoN : (m.load (st + 32#256)).toNat = 4 * s.offset := ht.offset
  have e5 : (n * 5#256).toNat = 5 * n.toNat := by
    rw [BitVec.toNat_mul, show (5#256 : Word).toNat = 5 from rfl]; omega
  have e9 : (n * 5#256 + 7#256).toNat = 5 * n.toNat + 7 := by rw [toNat_addLit (by omega), e5]
  have e10 := and_m8 (n * 5#256 + 7#256)
  rw [e9] at e10
  have e11 := and_m32 ((n * 5#256 + 7#256) <<< 2)
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e9, Nat.mod_eq_of_lt (by omega),
    show (2 : ℕ) ^ 2 = 4 from rfl, show (5 * n.toNat + 7) * 4 / 32 * 32 =
      4 * ((5 * n.toNat + 7) / 8 * 8) from by omega] at e11
  rw [e11] at hadd
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt, hadd] at hle
  generalize n * 5#256 = v5 at *
  generalize v5 + 7#256 = v9 at *
  generalize (v9 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639928#256) = v10 at *
  generalize (v9 <<< 2 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = v11 at *
  have hsz := hp.size
  have hfit : s.offset + (5 * n.toNat + 7) / 8 * 8 ≤ s.transcript.size := by rw [hsz]; omega
  obtain ⟨hK0, hS0, hH0⟩ := Fresh.held hr hF
  have a32s : (st + 32#256).toNat = st.toNat + 32 := toNat_addLit (by have := hheld.1; omega)
  have e16 : (m.load 64#256 + 32#256).toNat = (m.load 64#256).toNat + 32 := toNat_addLit (by omega)
  have e5n : (n <<< 5).toNat = 32 * n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have eend : (m.load 64#256 + n <<< 5 + 32#256).toNat = (m.load 64#256).toNat + 32 * n.toNat + 32 := by
    rw [toNat_addLit (by rw [BitVec.toNat_add, e5n]; omega), BitVec.toNat_add, e5n]; omega
  have ecur : (off + m.load (st + 32#256)).toNat = off.toNat + (m.load (st + 32#256)).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hU : ∀ j, j < (5 * n.toNat + 7) / 8 * 8 → s.transcript.getD (s.offset + j) 0 =
      natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j)) := fun j hj => by
    rw [hp.elem _ (by omega), show off.toNat + 4 * (s.offset + j) =
      off.toNat + (m.load (st + 32#256)).toNat + 4 * j from by omega]
  have fin : ∀ (m1 : Machine), KRel m1 (m.load st) s → Step m m1 (m.load st) →
      Held m1 (m.load st) (free m) (free m + 32 + 32 * n.toNat) → m1.load (m.load 64#256) = n →
      (∀ j, j < n.toNat → validW (swapW (wordOfBytes (readBytes env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 20 * j) 32)))) →
      (∀ j, 5 * n.toNat ≤ j → j < (5 * n.toNat + 7) / 8 * 8 → u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j) = 0) →
      (∀ j, j < n.toNat → m1.load (m.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
        swapW (wordOfBytes (readBytes env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 20 * j) 32))) →
      (n ≠ 0 → ∀ m', KRel m' (m.load st) { s with
          input := s.input ++ readBytes env.calldata (off + m.load (st + 32#256)).toNat (n * 20#256).toNat,
          remaining := 0 } → Step m1 m' (m.load st) →
        Q [m.load 64#256] (m'.store (st + 32#256) (m.load (st + 32#256) + v11))) ∧
      (n = 0 → Q [m.load 64#256] (m1.store (st + 32#256) (m.load (st + 32#256) + v11))) := by
    intro m1 hr1 hst1 hh1 hn1' hcanW hpad hel
    have hlim : ∀ j, j < n.toNat → swapW (wordOfBytes (readBytes env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 20 * j) 32)) =
        packed ⟨natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j))), natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j + 1))),
          natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j + 2))), natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j + 3))),
          natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j + 4)))⟩ ∧
        u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j)) < P ∧ u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j + 1)) < P ∧ u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j + 2)) < P ∧
        u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j + 3)) < P ∧ u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * (5 * j + 4)) < P := fun j hj =>
      valid_lanes (hcanW j hj) ((swapW_lanes _ _).trans (lanes5_congr
        (congrArg (u32le env.calldata) (by omega)) (congrArg (u32le env.calldata) (by omega))
        (congrArg (u32le env.calldata) (by omega)) (congrArg (u32le env.calldata) (by omega))
        (congrArg (u32le env.calldata) (by omega)))) (u32le_lt _ _) (u32le_lt _ _) (u32le_lt _ _)
        (u32le_lt _ _)
    have hcan : ∀ i, i < 5 * n.toNat → u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * i) < P := fun i hi => by
      obtain ⟨_, c0, c1, c2, c3, c4⟩ := hlim (i / 5) (by omega)
      rcases (by omega : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4) with
        t | t | t | t | t
      · rw [show i = 5 * (i / 5) from by omega]; exact c0
      · rw [show i = 5 * (i / 5) + 1 from by omega]; exact c1
      · rw [show i = 5 * (i / 5) + 2 from by omega]; exact c2
      · rw [show i = 5 * (i / 5) + 3 from by omega]; exact c3
      · rw [show i = 5 * (i / 5) + 4 from by omega]; exact c4
    have hle' := hheld.1
    refine ⟨fun hnz m' hK hS => ?_, fun hn0 => ?_⟩
    · have hN1 : 1 ≤ n.toNat := by
        rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq h0) hnz
        · exact h0
      have hz := chunk_drop_zero hfit (n := 5 * n.toNat) fun j h1 h2 => by
        rw [hU j h2, hpad j h1 h2]; rfl
      have hrunB := runK_readBase (n := 5 * n.toNat) (by omega) rfl hfit hz
      have hxs : (chunk s ((5 * n.toNat + 7) / 8 * 8)).take (5 * n.toNat) = ((List.range (5 * n.toNat)).map fun i => natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * i))) := by
        rw [take_chunk hfit (by omega)]
        exact List.map_congr_left fun i hi => hU i (by have := List.mem_range.mp hi; omega)
      rw [hxs] at hrunB
      have hrun : runK (readEFs n.toNat) s = some (Verifier.embedEF ((List.range (5 * n.toNat)).map fun i => natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * i))),
          { s with offset := s.offset + (5 * n.toNat + 7) / 8 * 8, input := s.input ++ ((List.range (5 * n.toNat)).map fun i => natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * i))).flatMap leBytes,
                   remaining := 0 }) := by
        simp only [readEFs, runK_bind, hrunB, Option.bind_some, runK_pure]
      rw [embedEF_range] at hrun
      have e20 : (n * 20#256).toNat = 4 * (5 * n.toNat) := by
        rw [BitVec.toNat_mul, show (20#256 : Word).toNat = 20 from rfl]; omega
      have hbytes : readBytes env.calldata (off + m.load (st + 32#256)).toNat (n * 20#256).toNat =
          ((List.range (5 * n.toNat)).map fun i => natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * i))).flatMap leBytes := by
        rw [ecur, e20]; exact readBytes_elems _ _ _ hcan
      obtain ⟨hT, hTS, hHt⟩ := TRel.advance (m.load (st + 32#256) + v11) ht
        (s1 := { s with offset := s.offset + (5 * n.toNat + 7) / 8 * 8, input := s.input ++ ((List.range (5 * n.toNat)).map fun i => natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * i))).flatMap leBytes,
                        remaining := 0 })
        ⟨by rw [← hbytes]; exact hK.chal, rfl, Nat.zero_le _, fun h0 => absurd rfl h0⟩
        (hst1.trans hS) (by rw [hadd, hoN]; show _ = 4 * (s.offset + _); omega) rfl
      obtain ⟨hh2, hb2⟩ := hh1.step hS
      refine h _ _ _ hrun (by rw [List.length_map, List.length_range]) hT hTS
        ⟨?_, ?_, fun j hj => ?_⟩ (hHt _ _ hh2)
      · rw [List.length_map, List.length_map, List.length_range]
        exact congrArg BitVec.toNat ((Machine.load_store_ne _ _ (by omega)).trans
          ((load_kept fun i h1 h2 => hb2 i (by omega) (by omega)).trans hn1'))
      · rw [List.length_map, List.length_map, List.length_range]; omega
      · rw [List.length_map, List.length_map, List.length_range] at hj
        have hqj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
        rw [List.map_map]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
          Option.map_some, Option.getD_some, Function.comp_apply]
        rw [← (hlim j hj).1, ← hel j hj]
        refine (Machine.load_store_ne _ _ ?_).trans (load_kept fun i h1 h2 => hb2 i ?_ ?_)
        all_goals omega
    · have hN0 : n.toNat = 0 := by rw [hn0]; rfl
      obtain ⟨hT, hTS, hHt⟩ := TRel.advance (m.load (st + 32#256) + v11) ht (s1 := s) hr1 hst1
        (by rw [hadd, hoN]; omega) rfl
      refine h _ [] s (by rw [hN0]; exact runK_readEFs_zero (by omega)) hN0.symm hT hTS
        ⟨?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ (hHt _ _ hh1)
      · exact (congrArg BitVec.toNat ((Machine.load_store_ne _ _ (by omega)).trans hn1')).trans
          hN0
      · show (m.load 64#256).toNat + 32 + 32 * 0 < 2 ^ 64
        omega
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (k : ℕ) (bad cur dst v17 v18 v19 v20 : Word),
      l = [st, off, len, n, m.load 64#256, v5, Evm.bool (decide (n = 0)), st + 32#256, m.load (st + 32#256), v9, v10, v11,
        m.load (st + 32#256) + v11, bad, cur, dst, m.load 64#256 + n <<< 5 + 32#256, v17, v18, v19, v20, 0, 0, 0, 0] ∧
      k ≤ n.toNat ∧ cur.toNat = off.toNat + (m.load (st + 32#256)).toNat + 20 * k ∧
      dst.toNat = (m.load 64#256).toNat + 32 + 32 * k ∧
      KRel m1 (m.load st) s ∧ Step m m1 (m.load st) ∧
      Held m1 (m.load st) (free m) (free m + 32 + 32 * n.toNat) ∧ m1.load (m.load 64#256) = n ∧
      (bad = 0 → ∀ j, j < k → validW (swapW (wordOfBytes (readBytes env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 20 * j) 32)))) ∧
      ∀ j, j < k → m1.load (m.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
        swapW (wordOfBytes (readBytes env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 20 * j) 32)))
    ⟨0, _, _, _, _, _, _, _, rfl, Nat.zero_le _, ecur, e16, hK0, hS0, hH0, hF.len,
      fun _ j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩ ?_
  rintro l m1 ⟨k, bad, cur, dst, v17, v18, v19, v20, rfl, hk, hcur, hdst, hr1, hst1, hh1, hn1',
    hbad, hel⟩
  have hst' : m1.load st = m.load st :=
    load_kept fun i h1 h2 => (hheld.step hst1).2 i h1 (by omega)
  have hexit : ¬(dst.toNat < (m.load 64#256).toNat + 32 * n.toNat + 32) →
      (off + (m.load (st + 32#256) + v11) - cur ≠ 0 →
        bad ||| wordOfBytes (readBytes env.calldata cur.toNat 32) >>>
          (256#256 - (off + (m.load (st + 32#256) + v11) - cur) <<< 3).toNat = 0 →
        (n ≠ 0 → ∀ m', KRel m' (m.load st) { s with
          input := s.input ++ readBytes env.calldata (off + m.load (st + 32#256)).toNat (n * 20#256).toNat,
          remaining := 0 } → Step m1 m' (m.load st) →
        Q [m.load 64#256] (m'.store (st + 32#256) (m.load (st + 32#256) + v11))) ∧
      (n = 0 → Q [m.load 64#256] (m1.store (st + 32#256) (m.load (st + 32#256) + v11)))) ∧
      (off + (m.load (st + 32#256) + v11) - cur = 0 → bad = 0 →
        (n ≠ 0 → ∀ m', KRel m' (m.load st) { s with
          input := s.input ++ readBytes env.calldata (off + m.load (st + 32#256)).toNat (n * 20#256).toNat,
          remaining := 0 } → Step m1 m' (m.load st) →
        Q [m.load 64#256] (m'.store (st + 32#256) (m.load (st + 32#256) + v11))) ∧
      (n = 0 → Q [m.load 64#256] (m1.store (st + 32#256) (m.load (st + 32#256) + v11)))) := by
    intro hx
    obtain rfl : k = n.toNat := by omega
    have hv21 : off + (m.load (st + 32#256) + v11) - cur = BitVec.ofNat 256 (4 * ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, hadd, hcur, toNat_ofNat_small (by omega)]
      omega
    rw [hv21]
    refine ⟨fun hne hb2 => ?_, fun hz hb => ?_⟩
    · have hsh : (256#256 - BitVec.ofNat 256 (4 * ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat)) <<< 3).toNat = 256 - 8 * (4 * ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat)) := by
        rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          toNat_ofNat_small (by omega), show (256#256 : Word).toNat = 256 from rfl]
        omega
      rw [hsh] at hb2
      obtain ⟨hb, hW⟩ := BitVec.or_eq_zero_iff.mp hb2
      have hW' : (wordOfBytes (readBytes env.calldata cur.toNat 32)).toNat <
          2 ^ (32 * (8 - ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat))) := by
        have e := congrArg BitVec.toNat hW
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
        have := (Nat.div_eq_zero_iff.mp e).resolve_left (by positivity)
        rwa [show 256 - 8 * (4 * ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat)) = 32 * (8 - ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat)) from by omega] at this
      have zz : ∀ x, cur.toNat ≤ x → x < cur.toNat + (4 * ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat)) → byteAt env.calldata x = 0 :=
        fun x h1 h2 => by
          have := pad_zero hW' (i := x - cur.toNat) (by omega)
          rwa [show cur.toNat + (x - cur.toNat) = x from by omega] at this
      exact fin m1 hr1 hst1 hh1 hn1' (hbad hb) (fun j h1 h2 => u32le_zero
        (zz _ (by omega) (by omega)) (zz _ (by omega) (by omega)) (zz _ (by omega) (by omega))
        (zz _ (by omega) (by omega))) hel
    · have e := congrArg BitVec.toNat hz
      rw [toNat_ofNat_small (by omega)] at e
      replace e : (4 * ((5 * n.toNat + 7) / 8 * 8 - 5 * n.toNat)) = 0 := e
      exact fin m1 hr1 hst1 hh1 hn1' (hbad hb) (fun j h1 h2 => absurd h2 (by omega)) hel
  yul_run using henv
  · yul_vars
    refine SExecs.loop ?_
    refine STurns.inv (fun l _ => ∃ (B W I : Word),
        l = [st, off, len, n, m.load 64#256, v5, Evm.bool (decide (n = 0)), st + 32#256, m.load (st + 32#256), v9, v10, v11,
          m.load (st + 32#256) + v11, B, cur, dst, m.load 64#256 + n <<< 5 + 32#256, v17, v18, v19, v20, W, I, 0, 0])
      ⟨_, _, _, rfl⟩ ?_
    rintro l m2 ⟨B, W, I, rfl⟩
    yul_run using henv
    refine index_dyn_spec fun _ => ?_
    yul_run using henv
    refine fun_validatePacked_spec fun _ => ?_
    yul_run
    exact fun _ => ⟨_, _, _, rfl⟩
  · yul_vars
    rename_i hx h21 hne hbd hb2 hnz _ h23 h24 _
    subst h24
    subst h23
    subst hbd
    subst h21
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, eend] at hx
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not] at hb2
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hnz
    have F := (hexit hx).1 hne hb2
    rw [hst']
    refine fun_observeBytesCalldata_spec henv hr1 fun m' hK hS => ?_
    yul_run
    yul_vars
    exact F.1 hnz m' hK hS
  · yul_vars
    rename_i hx h21 hne hbd hb2 hn0 _
    subst hbd
    subst h21
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, eend] at hx
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not] at hb2 hn0
    exact ((hexit hx).1 hne hb2).2 hn0
  · yul_vars
    refine SExecs.loop ?_
    refine STurns.inv (fun l _ => ∃ (B W I : Word),
        l = [st, off, len, n, m.load 64#256, v5, Evm.bool (decide (n = 0)), st + 32#256, m.load (st + 32#256), v9, v10, v11,
          m.load (st + 32#256) + v11, B, cur, dst, m.load 64#256 + n <<< 5 + 32#256, v17, v18, v19, v20, W, I, 0, 0])
      ⟨_, _, _, rfl⟩ ?_
    rintro l m2 ⟨B, W, I, rfl⟩
    yul_run using henv
    refine index_dyn_spec fun _ => ?_
    yul_run using henv
    refine fun_validatePacked_spec fun _ => ?_
    yul_run
    exact fun _ => ⟨_, _, _, rfl⟩
  · yul_vars
    rename_i hx h21 hz hb hnz _ h23 h24 _
    subst h24
    subst h23
    subst h21
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, eend] at hx
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not] at hb
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hnz
    have F := (hexit hx).2 hz hb
    rw [hst']
    refine fun_observeBytesCalldata_spec henv hr1 fun m' hK hS => ?_
    yul_run
    yul_vars
    exact F.1 hnz m' hK hS
  · yul_vars
    rename_i hx h21 hz hb hn0 _
    subst h21
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, eend] at hx
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not] at hb hn0
    exact ((hexit hx).2 hz hb).2 hn0
  · yul_vars
    rename_i hx h17 h18 h19 h20 h13 tdst hd hcu
    subst hcu
    subst hd
    subst h13
    subst h20
    subst h19
    subst h18
    subst h17
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hdst, eend] at hx
    have hkn : k < n.toNat := by omega
    obtain ⟨hK3, hH3, hS3⟩ := Held.store (q := dst)
      (v := swapW (wordOfBytes (readBytes env.calldata cur.toNat 32))) hr1 hh1 (by omega)
      (by omega) hst1 (Nat.le_refl _)
    have hdk : dst = m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256 :=
      BitVec.eq_of_toNat_eq (by rw [hdst, elem_toNat (by omega)]; omega)
    refine fun _ => ⟨k + 1, _, _, _, _, _, _, _, rfl, by omega, ?_, ?_, hK3, hS3, hH3, ?_,
      fun hb0 j hj => ?_, fun j hj => ?_⟩
    · rw [toNat_addLit (by omega), hcur]; omega
    · rw [toNat_addLit (by omega), hdst]; omega
    · refine (Machine.load_store_ne _ _ ?_).trans hn1'
      omega
    · obtain ⟨hb, hfl⟩ := BitVec.or_eq_zero_iff.mp hb0
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact hbad hb j hj'
      · rw [← hcur]; exact swap_valid hfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · have hqj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
        refine (Machine.load_store_ne _ _ ?_).trans (hel j hj')
        omega
      · rw [← hdk, Machine.load_store, ← hcur]
        rfl

end ZkEvm
