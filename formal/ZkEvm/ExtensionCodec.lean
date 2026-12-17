module

public import ZkEvm.Reader

@[expose] public section

/-!
# Decoding extension elements

The pairwise reader uses one `usr_decode` call per twenty bytes. The sign check
is postponed until all words and their biased forms have been combined.
The resulting word has the same validity criterion as `validatePacked`.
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

def laneFlags (w : Word) : Word :=
  w ||| (w + 452312821728632006638659744032470891714787547824814258031432022097081139200#256)

def signBits (flags : Word) : Word :=
  flags &&& 57896044632138071048499363270101552670898295023804999087140084780284237578240#256

def swapBad (V : Word) : Word := signBits (laneFlags (swapW V))

theorem signBits_split {a b : Word} (h : signBits (a ||| b) = 0) :
    signBits a = 0 ∧ signBits b = 0 := by
  rw [signBits, BitVec.and_or_distrib_right] at h
  exact BitVec.or_eq_zero_iff.mp h

theorem usr_decode_spec {src : Word} {Q : List Word → Machine → Prop}
    (h : Q [swapW (wordOfBytes (readBytes env.calldata src.toNat 32))] m) :
    SCall R env usr_decode [src] m Q := by
  refine SCall.intro ?_
  simp only [usr_decode, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  exact h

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

/-- The flag not raised: the word stored is one `validatePacked` passes. -/
theorem swap_valid {V : Word} (h : swapBad V = 0) : validW (swapW V) := by
  obtain ⟨hs, hc⟩ := signBits_split h
  have hz : swapW V &&& 79228162514264337593543950335#256 = 0#256 := swap_low _ _
  have hs' : swapW V &&&
      57896044632138071048499363270101552670898295023804999087140084780284237578240#256 = 0#256 := hs
  have hm : swapW V &&&
      57896044605178124375071621738586355182371689641756336789803234890035348111360#256 = swapW V := by
    have mask : (57896044605178124375071621738586355182371689641756336789803234890035348111360#256 |||
        57896044632138071048499363270101552670898295023804999087140084780284237578240#256 |||
        79228162514264337593543950335#256) = BitVec.allOnes 256 := rfl
    have he := congrArg (fun w => swapW V &&& w) mask
    simp only [BitVec.and_or_distrib_left, hz, hs', BitVec.or_zero, BitVec.and_allOnes] at he
    exact he
  rw [validW, hz, hs', hm, BitVec.zero_or, BitVec.zero_or]
  exact hc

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

end ZkEvm
