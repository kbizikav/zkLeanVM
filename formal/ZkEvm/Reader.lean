module

public import ZkEvm.Array

@[expose] public section

/-!
# The contracts' reading of the proof

The proof's transcript is in the calldata, four bytes an element, the least significant first
(`Tr`). The transcript library's state is two words: the pointer to the challenger, and how far
the proof is read (`TRel`); its functions leave the memory as the challenger's do, but for the
second word (`TStep`).

`readBase` reads thirty-two bytes: `n` elements, each checked to be in range, and zeros after
them; it copies the elements to a new array and absorbs their bytes. That is the Lean verifier's
`readBase n` (`readBaseCode_spec`). The contracts have the code for eight elements and for one
(`fun_readBase_spec`, `fun_readBase_b_spec`): it is read once, by the number (`readBaseCode`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

theorem runK_get (s : KState) : runK (get : KM Id KState) s = some (s, s) := rfl

theorem runK_set (s' s : KState) : runK (set s' : KM Id PUnit) s = some (⟨⟩, s') := rfl

theorem runK_modify (f : KState → KState) (s : KState) :
    runK (modify f : KM Id PUnit) s = some (⟨⟩, f s) := rfl

theorem runK_need (s : KState) : runK (need true : KM Id Unit) s = some ((), s) := rfl

/-- The eight elements the transcript is read at. -/
def chunk (s : KState) : List F := (s.transcript.extract s.offset (s.offset + 8)).toList

/-- The Lean verifier's `readRaw` of at most eight elements, on a state that has them and zeros
after. -/
theorem runK_readRaw {s : KState} {n : Nat} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hfit : s.offset + 8 ≤ s.transcript.size)
    (hz : ((chunk s).drop n).all (· == 0) = true) :
    runK (readRaw n) s = some ((chunk s).take n, { s with offset := s.offset + 8 }) := by
  have hp : (n + Verifier.rate - 1) / Verifier.rate * Verifier.rate = 8 := by
    show (n + 8 - 1) / 8 * 8 = 8
    omega
  rw [chunk] at hz
  simp only [readRaw, runK_bind, runK_get, Option.bind_some, hp, hz, decide_eq_true hfit,
    runK_need, runK_set, runK_pure, chunk]

/-- The Lean verifier's `readBase` of at most eight elements. -/
theorem runK_readBase {s : KState} {n : Nat} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hfit : s.offset + 8 ≤ s.transcript.size)
    (hz : ((chunk s).drop n).all (· == 0) = true) :
    runK (readBase n) s = some ((chunk s).take n,
      { s with offset := s.offset + 8, input := s.input ++ ((chunk s).take n).flatMap leBytes,
               remaining := 0 }) := by
  have hl : (chunk s).length = 8 := by
    simp only [chunk, Array.length_toList, Array.size_extract]
    omega
  have hne : ((chunk s).take n).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_take, hl]
    omega
  simp only [readBase, absorb, runK_bind, runK_readRaw hn1 hn8 hfit hz, Option.bind_some, hne,
    Bool.false_eq_true, ↓reduceIte, runK_modify, runK_pure]

/-! ## The proof's transcript in the calldata -/

/-- Four bytes of the calldata as a number, the first the least significant. -/
def u32le (cd : Array UInt8) (p : Nat) : Nat :=
  2 ^ 24 * (byteAt cd (p + 3)).toNat + 2 ^ 16 * (byteAt cd (p + 2)).toNat +
    2 ^ 8 * (byteAt cd (p + 1)).toNat + (byteAt cd p).toNat

/-- A word's top four bytes as a number, the first the least significant: how the contracts
read an element of the proof. -/
def top4le (w : Word) : Word :=
  ((w >>> 200 &&& 4278190080#256) ||| (w >>> 216 &&& 16711680#256)) |||
    ((w >>> 232 &&& 65280#256) ||| w >>> 248)

/-- The four bytes, by the word's digits. -/
theorem top4le_toNat (w : Word) :
    (top4le w).toNat = 2 ^ 24 * (w.toNat / 2 ^ 224 % 256) + 2 ^ 16 * (w.toNat / 2 ^ 232 % 256) +
      2 ^ 8 * (w.toNat / 2 ^ 240 % 256) + w.toNat / 2 ^ 248 % 256 := by
  have hw := w.isLt
  rw [top4le, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_and,
    BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    show (4278190080#256 : Word).toNat = 4278190080 from rfl,
    show (16711680#256 : Word).toNat = 16711680 from rfl,
    show (65280#256 : Word).toNat = 65280 from rfl]
  generalize w.toNat = n at hw ⊢
  have e1 : n >>> 200 &&& 4278190080 = 2 ^ 24 * (n / 2 ^ 224 % 256) := by
    rw [Nat.shiftRight_eq_div_pow, and_split 24,
      show 4278190080 % 2 ^ 24 = 0 from by norm_num,
      show 4278190080 / 2 ^ 24 = 2 ^ 8 - 1 from by norm_num,
      Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.div_div_eq_div_mul, ← pow_add, Nat.zero_add]
  have e2 : n >>> 216 &&& 16711680 = 2 ^ 16 * (n / 2 ^ 232 % 256) := by
    rw [Nat.shiftRight_eq_div_pow, and_split 16,
      show 16711680 % 2 ^ 16 = 0 from by norm_num,
      show 16711680 / 2 ^ 16 = 2 ^ 8 - 1 from by norm_num,
      Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.div_div_eq_div_mul, ← pow_add, Nat.zero_add]
  have e3 : n >>> 232 &&& 65280 = 2 ^ 8 * (n / 2 ^ 240 % 256) := by
    rw [Nat.shiftRight_eq_div_pow, and_split 8,
      show 65280 % 2 ^ 8 = 0 from by norm_num, show 65280 / 2 ^ 8 = 2 ^ 8 - 1 from by norm_num,
      Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.div_div_eq_div_mul, ← pow_add, Nat.zero_add]
  have e4 : n >>> 248 = n / 2 ^ 248 % 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [e1, e2, e3, e4, or_disj 24 _ _ (by omega), or_disj 8 _ _ (by omega),
    show 2 ^ 24 * (n / 2 ^ 224 % 256) + 2 ^ 16 * (n / 2 ^ 232 % 256) =
      2 ^ 16 * (2 ^ 8 * (n / 2 ^ 224 % 256) + n / 2 ^ 232 % 256) by omega,
    or_disj 16 _ _ (by omega)]
  omega

/-- A byte of the calldata, from the word read at `p`. -/
theorem calldata_byte (cd : Array UInt8) (p i : Nat) (h : i < 32) :
    (byteAt cd (p + i)).toNat =
      (wordOfBytes (readBytes cd p 32)).toNat / 2 ^ (8 * (31 - i)) % 256 := by
  have e := getD_bytesOfWord (wordOfBytes (readBytes cd p 32)) i h
  rw [bytesOfWord_wordOfBytes (readBytes_length _ _ _), getD_readBytes, ite_eq_left h] at e
  rw [e, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]

/-- The contracts read an element of the proof as its four bytes say. -/
theorem top4le_calldata (cd : Array UInt8) (p : Nat) :
    (top4le (wordOfBytes (readBytes cd p 32))).toNat = u32le cd p := by
  rw [top4le_toNat, u32le, calldata_byte cd p 3 (by decide), calldata_byte cd p 2 (by decide),
    calldata_byte cd p 1 (by decide), ← Nat.add_zero p, calldata_byte cd (p + 0) 0 (by decide)]

/-- Four bytes are below `2^32`. -/
theorem u32le_lt (cd : Array UInt8) (p : Nat) : u32le cd p < 2 ^ 32 := by
  have h0 := (byteAt cd p).toNat_lt
  have h1 := (byteAt cd (p + 1)).toNat_lt
  have h2 := (byteAt cd (p + 2)).toNat_lt
  have h3 := (byteAt cd (p + 3)).toNat_lt
  rw [u32le]
  omega

/-- The four bytes of an element in range are its bytes as the Lean verifier absorbs them. -/
theorem leBytes_calldata (cd : Array UInt8) (p : Nat) (h : u32le cd p < P) :
    leBytes (natToF (u32le cd p)) = readBytes cd p 4 := by
  have hv : (natToF (u32le cd p)).val = u32le cd p := Nat.mod_eq_of_lt h
  have h0 := (byteAt cd p).toNat_lt
  have h1 := (byteAt cd (p + 1)).toNat_lt
  have h2 := (byteAt cd (p + 2)).toNat_lt
  have h3 := (byteAt cd (p + 3)).toNat_lt
  obtain ⟨d3, d2, d1, d0⟩ := digits4 h3 h2 h1 h0
  show (List.range 4).map (fun k => UInt8.ofNat ((natToF (u32le cd p)).val / 256 ^ k % 256)) =
    (List.range 4).map fun i => cd.getD (p + i) 0
  refine List.map_congr_left fun i hi => ?_
  rw [hv]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat']
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by have := List.mem_range.mp hi; omega
  rcases h4 with rfl | rfl | rfl | rfl
  · exact (Nat.mod_eq_of_lt (by omega)).trans d0
  · exact (Nat.mod_eq_of_lt (by omega)).trans d1
  · exact (Nat.mod_eq_of_lt (by omega)).trans d2
  · exact (Nat.mod_eq_of_lt (by omega)).trans d3

/-- The proof's transcript in the calldata: four bytes an element. -/
structure Tr (cd : Array UInt8) (off len : Word) (tr : Array F) : Prop where
  size : tr.size = len.toNat / 4
  fits : off.toNat + len.toNat ≤ cd.size
  elem : ∀ k, k < tr.size → tr.getD k 0 = natToF (u32le cd (off.toNat + 4 * k))

/-- Eight elements are read at. -/
theorem chunk_length {s : KState} (hfit : s.offset + 8 ≤ s.transcript.size) :
    (chunk s).length = 8 := by
  simp only [chunk, Array.length_toList, Array.size_extract]
  omega

/-- An element of the eight, by its place in the transcript. -/
theorem chunk_getD {s : KState} (hfit : s.offset + 8 ≤ s.transcript.size) {j : Nat} (hj : j < 8) :
    (chunk s).getD j 0 = s.transcript.getD (s.offset + j) 0 := by
  have h1 : j < (chunk s).length := by rw [chunk_length hfit]; exact hj
  rw [List.getD_eq_getElem _ _ h1]
  simp only [chunk, Array.getElem_toList, Array.getElem_extract]
  exact (Array.getElem_eq_getD 0).trans rfl

/-! ## Bytes absorbed, and the state's words written -/

/-- Bytes written past those absorbed, in a buffer that has room for them: they are absorbed. -/
theorem append_bytes {m m' : Machine} {self : Word} {input : List UInt8} (bs : List UInt8)
    {out idx out' idx' : Word} (hc : Chal m self input out idx)
    (hcap : input.length + bs.length ≤ (m.load (m.load self)).toNat)
    (htop : (m.load self).toNat + 32 + input.length + bs.length ≤ 2 ^ 32)
    (hnew : readBytes m'.memory ((m.load self).toNat + 32 + input.length) bs.length = bs)
    (hlen : (m'.load (self + 32#256)).toNat = input.length + bs.length)
    (hout : m'.load (self + 64#256) = out') (hidx : m'.load (self + 96#256) = idx')
    (kept : ∀ i, ¬((m.load self).toNat + 32 + input.length ≤ i ∧
        i < (m.load self).toNat + 32 + (m.load (m.load self)).toNat) →
      ¬(self.toNat + 32 ≤ i ∧ i < self.toNat + 128) → m'.byte i = m.byte i) :
    Chal m' self (input ++ bs) out' idx' ∧ Step m m' self := by
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have c64 := c64
  have hbuf := hc.buf
  have hcap0 := hc.cap
  have e0 : m'.load self = m.load self :=
    load_kept fun i h1 h2 => kept i (by omega) (by omega)
  have e2 : m'.load (m.load self) = m.load (m.load self) :=
    load_kept fun i h1 h2 => kept i (by omega) (by omega)
  have ef : free m' = free m := by
    show (m'.load 64#256).toNat = (m.load 64#256).toNat
    rw [load_kept fun i h1 h2 => kept i (by omega) (by omega)]
  refine ⟨⟨hlo, by omega, ?_, hout, hidx, ?_, ?_, ?_, ?_⟩, ⟨by omega, ?_, ?_⟩⟩
  · rw [hlen, List.length_append]
  · rw [e0, e2, List.length_append]; exact hcap
  · rw [e0, List.length_append, readBytes_add]
    refine congrArg₂ (· ++ ·) ?_ hnew
    exact (Machine.read_congr fun i hi => kept _ (by omega) (by omega)).trans hc.bytes
  · rw [e0, List.length_append]; omega
  · rw [e0, e2, ef]; exact hbuf
  · intro i hi hs hf hb
    exact kept i (fun h => hb ⟨by omega, h.2⟩) (by omega)
  · exact fun i hi => moved_of_kept (fun j hj => kept j (by omega) (by omega)) i hi |> Or.inl

/-- The count of the digest's bytes left is set: the rest of the memory is as it was. -/
theorem Chal.setLeft_step {self : Word} {input : List UInt8} {out idx : Word}
    (hc : Chal m self input out idx) (v : Word) : Step m (m.store (self + 96#256) v) self := by
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hbuf := hc.buf
  have a96 : (self + 96#256).toNat = self.toNat + 96 := toNat_addLit (by omega)
  exact ⟨le_of_eq (hc.setLeft v).2.symm,
    fun i hi hs _ _ => Machine.byte_store_ne _ _ (by omega),
    fun i hi => Or.inl (moved_of_kept (fun j hj => Machine.byte_store_ne _ _ (by omega)) i hi)⟩

/-- A sum that does not overflow. -/
theorem checked_add_spec {a b : Word} {Q : List Word → Machine → Prop}
    (h : (a + b).toNat = a.toNat + b.toNat → Q [a + b] m) :
    SCall R env checked_add_uint256 [a, b] m Q := by
  refine SCall.intro ?_
  simp only [checked_add_uint256, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt, BitVec.toNat_add] at hz
  have ha := a.isLt
  have hb := b.isLt
  exact h (by rw [BitVec.toNat_add]; omega)

/-- The end of `readBase`'s code: the proof is rejected if what was read is out of range, and
the bytes read are absorbed. -/
def readBaseTail (n : ℕ) : List Stmt :=
    [.ite (.op .iszero [(.op .iszero [(.var 13)])]) [ .set [21] (.lit 0), .set [21] (.lit 0),
    .loop (.op .lt [(.var 21), (.lit n)]) [ .set [21] (.op .add [(.var 21), (.lit 1)])] [ .ite
    (.op .iszero [(.op .lt [(.op .mload [(.call 33 [(.var 10), (.var 21)])]), (.lit
    2130706433)])]) [ .expr (.op .revert [(.lit 0), (.lit 0)])] []], .expr (.op .revert [(.lit
    0), (.lit 0)])] [], .set [22] (.op .mload [(.var 0)]), .set [6] (.lit 0), .expr (.op .mstore
    [(.op .add [(.var 22), (.lit 96)]), (.lit 0)]), .set [23] (.op .add [(.var 22), (.lit 32)]),
    .set [24] (.op .mload [(.var 23)]), .set [25] (.call 28 [(.var 24), (.lit (4 * n))]), .expr
    (.call 58 [(.var 22), (.var 25)]), .set [26] (.op .mload [(.var 22)]), .expr (.op
    .calldatacopy [(.op .add [(.op .add [(.var 26), (.var 24)]), (.lit 32)]), (.op .add [(.var
    1), (.var 5)]), (.lit (4 * n))]), .expr (.op .mstore [(.var 23), (.var 25)]), .expr (.op
    .mstore [(.var 4), (.var 7)])]

/-- `readBase`'s code, by the number of elements read: the contracts have it for eight and for
one. -/
def readBaseCode (n : ℕ) : Fun :=
    ⟨3, [3], 27, [ .set [4] (.op .add [(.var 0), (.lit 32)]), .set [5] (.op .mload [(.var 4)]),
    .set [6] (.lit 0), .set [6] (.lit 0), .set [6] (.lit 0), .set [7] (.lit 0), .set [7] (.op
    .add [(.var 5), (.lit 32)]), .ite (.op .gt [(.var 5), (.var 7)]) [ .expr (.op .mstore [(.lit
    0), (.lit 35408467139433450592217433187231851964531694900788300625387963629091585785856)]),
    .expr (.op .mstore [(.lit 4), (.lit 17)]), .expr (.op .revert [(.lit 0), (.lit 36)])] [],
    .ite (.op .gt [(.var 7), (.var 2)]) [ .expr (.op .revert [(.lit 0), (.lit 0)])] [], .set [8]
    (.lit 0), .set [9] (.lit 0), .ite (.op .gt [(.lit n), (.lit 18446744073709551615)]) [ .expr
    (.op .mstore [(.lit 0), (.lit
    35408467139433450592217433187231851964531694900788300625387963629091585785856)]), .expr (.op
    .mstore [(.lit 4), (.lit 65)]), .expr (.op .revert [(.lit 0), (.lit 36)])] [], .set [9] (.op
    .add [(.op .shl [(.lit 5), (.lit n)]), (.lit 32)]), .set [10] (.op .mload [(.lit 64)]),
    .expr (.call 6 [(.var 10), (.var 9)]), .expr (.op .mstore [(.var 10), (.lit n)]), .set [8]
    (.var 10), .set [11] (.lit 0), .ite (.op .gt [(.lit n), (.lit 18446744073709551615)]) [
    .expr (.op .mstore [(.lit 0), (.lit
    35408467139433450592217433187231851964531694900788300625387963629091585785856)]), .expr (.op
    .mstore [(.lit 4), (.lit 65)]), .expr (.op .revert [(.lit 0), (.lit 36)])] [], .set [11]
    (.var 9), .set [12] (.op .add [(.var 10), (.lit 32)]), .expr (.op .calldatacopy [(.var 12),
    (.op .calldatasize []), (.op .add [(.var 9), (.lit
    115792089237316195423570985008687907853269984665640564039457584007913129639904)])]), .set
    [3] (.var 10), .set [13] (.lit 0), .set [13] (.lit 0), .set [14] (.op .add [(.var 1), (.var
    5)]), .set [15] (.var 14), .set [16] (.var 12), .set [17] (.op .add [(.var 10), (.lit (32 *
    n + 32))]), .loop (.op .lt [(.var 16), (.var 17)]) [ .set [16] (.op .add [(.var 16), (.lit
    32)]), .set [14] (.op .add [(.var 14), (.lit 4)])] [ .set [18] (.op .calldataload [(.var
    14)]), .set [19] (.op .or [(.op .or [(.op .and [(.op .shr [(.lit 200), (.var 18)]), (.lit
    4278190080)]), (.op .and [(.op .shr [(.lit 216), (.var 18)]), (.lit 16711680)])]), (.op .or
    [(.op .and [(.op .shr [(.lit 232), (.var 18)]), (.lit 65280)]), (.op .shr [(.lit 248), (.var
    18)])])]), .set [13] (.op .or [(.var 13), (.op .iszero [(.op .lt [(.var 19), (.lit
    2130706433)])])]), .expr (.op .mstore [(.var 16), (.var 19)])], .set [20] (.op .add [(.op
    .sub [(.var 15), (.var 14)]), (.lit 32)]), .ite (.var 20) [ .set [13] (.op .or [(.var 13),
    (.op .shr [(.op .sub [(.lit 256), (.op .shl [(.lit 3), (.var 20)])]), (.op .calldataload
    [(.var 14)])])])] []] ++ readBaseTail n⟩

theorem fun_readBase_eq : fun_readBase = readBaseCode 8 := rfl

theorem fun_readBase_b_eq : fun_readBase_b = readBaseCode 1 := rfl

/-- The end of `readBase`: unless what was read is out of range, its bytes are absorbed and the
proof is read thirty-two bytes further. -/
theorem readBaseTail_spec (henv : env.self.funs = funs) {n : ℕ} {st off o p bad ch : Word}
    {s : KState}
    {x2 x6 x8 x9 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Word}
    {Q : Flow → List Word → Machine → Prop} (hn8 : n ≤ 8) (hst : m.load st = ch)
    (hr : KRel m ch s)
    (h : bad = 0 → ∀ m' l', KRel m' ch { s with
        input := s.input ++ readBytes env.calldata (off + o).toNat (4 * n), remaining := 0 } →
      Step m m' ch → l'.getD 3 0 = p → Q .next l' (m'.store (st + 32#256) (o + 32#256))) :
    SExecs R env (readBaseTail n)
      [st, off, x2, p, st + 32#256, o, x6, o + 32#256, x8, x9, p, x11, x12, bad, x14, x15, x16,
        x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] m Q := by
  simp only [readBaseTail]
  yul_run using henv
  · refine SExecs.loop ?_
    refine STurns.inv (fun _ _ => True) trivial ?_
    intro l m1 _
    yul_run using henv
    refine index_dyn_spec fun _ => ?_
    yul_run
    exact fun _ => trivial
  · yul_vars
    subst_vars
    have hb : Evm.bool (decide (Evm.bool (decide (bad = 0)) = 0)) = 0 := by
      with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not] at hb
    have hc := hr.chal
    obtain ⟨hC1, hf1⟩ := hc.setLeft 0#256
    have hS1 := hc.setLeft_step 0#256
    refine checked_add_spec fun hadd => ?_
    yul_run using henv
    yul_vars
    rename_i w hw
    subst hw
    refine fun_ensureCapacity_spec hC1 fun m2 hG => ?_
    yul_run
    yul_vars
    rename_i w _ hw tcp _ _
    subst hw
    have hn4 : (BitVec.ofNat 256 (4 * n) : Word).toNat = 4 * n := toNat_ofNat_small (by omega)
    have hL := hC1.len
    have htop := hc.top
    rw [hn4] at hadd ⊢
    have hG' := hG (by rw [hadd, hL]; omega)
    have hC2 := hG'.chal
    have hcap := hG'.cap
    have hbuf := hC2.buf
    have hlo := hC2.lo
    have hhi := hC2.hi
    have hF : free m2 < 2 ^ 256 := (m2.load 64#256).isLt
    have htop2 := hC2.top
    have a32 : (m.load st + 32#256).toNat = (m.load st).toNat + 32 := toNat_addLit (by omega)
    have a64 : (m.load st + 64#256).toNat = (m.load st).toNat + 64 := toNat_addLit (by omega)
    have a96 : (m.load st + 96#256).toNat = (m.load st).toNat + 96 := toNat_addLit (by omega)
    rw [hadd, hL] at hcap
    have tcp' := tooFar_iff.mp tcp
    rw [hn4] at tcp'
    have ad : (m2.load (m.load st) + (m.store (m.load st + 96#256) 0#256).load
        (m.load st + 32#256) + 32#256).toNat = (m2.load (m.load st)).toNat + 32 + s.input.length := by
      have e1 := BitVec.toNat_add (m2.load (m.load st))
        ((m.store (m.load st + 96#256) 0#256).load (m.load st + 32#256))
      rw [hL, Nat.mod_eq_of_lt (by omega)] at e1
      rw [toNat_addLit (by omega), e1]
      omega
    rw [ad] at tcp' ⊢
    have hbl : (readBytes env.calldata (off + o).toNat (4 * n)).length = 4 * n :=
      readBytes_length _ _ _
    refine (fun hAB => ?_) (append_bytes (out' := wordOfBytes s.output) (idx' := 0#256)
      (m' := (m2.write ((m2.load (m.load st)).toNat + 32 + s.input.length)
        (readBytes env.calldata (off + o).toNat (4 * n))).store (m.load st + 32#256)
        ((m.store (m.load st + 96#256) 0#256).load (m.load st + 32#256) + BitVec.ofNat 256 (4 * n)))
      (readBytes env.calldata (off + o).toNat (4 * n)) hC2 (by rw [hbl]; omega)
      (by rw [hbl]; omega) ?_ ?_ ?_ ?_ ?_)
    · obtain ⟨hC3, hS3⟩ := hAB
      exact h hb _ _ ⟨hC3, rfl, Nat.zero_le _, fun h0 => absurd rfl h0⟩
        (hS1.trans (hG'.step.trans hS3)) rfl
    · refine (Machine.read_congr fun i hi => Machine.byte_store_ne _ _ ?_).trans
        (Machine.read_write _ _ _)
      rw [hbl] at hi
      omega
    · rw [Machine.load_store, hadd, hL, hbl]
    · refine (Machine.load_store_ne _ _ ?_).trans ((Machine.load_write_ne _ _ ?_).trans hC2.block)
      · omega
      · rw [hbl]; omega
    · refine (Machine.load_store_ne _ _ ?_).trans ((Machine.load_write_ne _ _ ?_).trans hC2.left)
      · omega
      · rw [hbl]; omega
    · intro i h1 h2
      rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_write_ne _ _ (by rw [hbl]; omega)]

/-! ## What is read, as the Lean verifier has it -/

/-- Elements in range, read four bytes each: the bytes are the elements' as the Lean verifier
absorbs them. -/
theorem readBytes_elems (cd : Array UInt8) (p : Nat) : ∀ n : Nat,
    (∀ j, j < n → u32le cd (p + 4 * j) < P) →
    readBytes cd p (4 * n) =
      ((List.range n).map fun j => natToF (u32le cd (p + 4 * j))).flatMap leBytes
  | 0, _ => rfl
  | n + 1, h => by
    rw [show 4 * (n + 1) = 4 * n + 4 from rfl, readBytes_add, List.range_succ, List.map_append,
      List.flatMap_append, readBytes_elems cd p n fun j hj => h j (Nat.lt_succ_of_lt hj),
      List.map_singleton, List.flatMap_singleton, leBytes_calldata cd _ (h n (Nat.lt_succ_self n))]

/-- The elements read, by their place in the transcript. -/
theorem take_chunk {s : KState} (hfit : s.offset + 8 ≤ s.transcript.size) {n : Nat} (hn8 : n ≤ 8) :
    (chunk s).take n = (List.range n).map fun j => s.transcript.getD (s.offset + j) 0 := by
  have hl := chunk_length hfit
  apply List.ext_getElem
  · rw [List.length_take, hl, List.length_map, List.length_range]
    omega
  · intro j h1 h2
    rw [List.length_map, List.length_range] at h2
    rw [List.getElem_take, List.getElem_map, List.getElem_range,
      ← chunk_getD hfit (by omega : j < 8), List.getD_eq_getElem _ _ (by omega)]

/-- The elements after those read are zero. -/
theorem chunk_drop_zero {s : KState} (hfit : s.offset + 8 ≤ s.transcript.size) {n : Nat}
    (h : ∀ j, n ≤ j → j < 8 → s.transcript.getD (s.offset + j) 0 = 0) :
    ((chunk s).drop n).all (· == 0) = true := by
  have hl := chunk_length hfit
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.length_drop, hl] at hi
  rw [List.getElem_drop, ← List.getD_eq_getElem _ 0 (by omega), chunk_getD hfit (by omega),
    h _ (by omega) (by omega)]
  rfl

/-- A word read from the calldata that is below `2^(32 n)`: its first `32 - 4 n` bytes are
zero. -/
theorem pad_zero {cd : Array UInt8} {q n : Nat}
    (hW : (wordOfBytes (readBytes cd q 32)).toNat < 2 ^ (32 * n)) {i : Nat} (hi : i + 4 * n < 32) :
    byteAt cd (q + i) = 0 := by
  apply UInt8.toNat_inj.mp
  rw [calldata_byte cd q i (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le hW
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  rfl

/-- Four zero bytes are zero. -/
theorem u32le_zero {cd : Array UInt8} {p : Nat} (h0 : byteAt cd p = 0) (h1 : byteAt cd (p + 1) = 0)
    (h2 : byteAt cd (p + 2) = 0) (h3 : byteAt cd (p + 3) = 0) : u32le cd p = 0 := by
  rw [u32le, h0, h1, h2, h3]
  rfl

/-- The transcript library's state at `st`: the challenger it points to, and how far the proof
is read. -/
structure TRel (m : Machine) (st : Word) (s : KState) : Prop where
  chal : KRel m (m.load st) s
  held : Held m (m.load st) st.toNat (st.toNat + 64)
  offset : (m.load (st + 32#256)).toNat = 4 * s.offset

/-- What the transcript library's functions leave of the memory: as the challenger's do, but for
the word that says how far the proof is read. -/
structure TStep (m m' : Machine) (st : Word) : Prop where
  ptr : m'.load st = m.load st
  free : free m ≤ free m'
  kept : ∀ i, i < ZkEvm.free m → ¬((m.load st).toNat ≤ i ∧ i < (m.load st).toNat + 128) →
    ¬(64 ≤ i ∧ i < 96) → ¬inBuf m (m.load st) i → ¬(st.toNat + 32 ≤ i ∧ i < st.toNat + 64) →
    m'.byte i = m.byte i
  moved : ∀ i, inBuf m' (m.load st) i → inBuf m (m.load st) i ∨ ZkEvm.free m ≤ i

/-- After the challenger's functions, the word that says how far the proof is read is set. -/
theorem TRel.advance {m1 : Machine} {st : Word} (v : Word) {s s1 : KState} (ht : TRel m st s)
    (hr : KRel m1 (m.load st) s1) (hs : Step m m1 (m.load st)) (hv : v.toNat = 4 * s1.offset) :
    TRel (m1.store (st + 32#256) v) st s1 ∧ TStep m (m1.store (st + 32#256) v) st ∧
      ∀ lo hi, Held m1 (m.load st) lo hi → Held (m1.store (st + 32#256) v) (m.load st) lo hi := by
  obtain ⟨hh1, hb1⟩ := ht.held.step hs
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hle := ht.held.1
  have a32 : (st + 32#256).toNat = st.toNat + 32 := toNat_addLit (by omega)
  obtain ⟨hK, hfree, hI⟩ := hr.store_held v hh1 (q := st + 32#256) (by omega) (by omega)
  have e1 : m1.load st = m.load st := load_kept fun i h1 h2 => hb1 i h1 (by omega)
  have ep : (m1.store (st + 32#256) v).load st = m.load st :=
    (Machine.load_store_ne _ _ (Or.inl (by omega))).trans e1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨ep, hs.free.trans (le_of_eq hfree.symm), fun i hi a b c d => ?_,
    fun i hi => hs.moved i ((hI i).mp hi)⟩, fun lo hi hh => hh.same hfree hI⟩
  · rw [ep]; exact hK
  · rw [ep]; exact hh1.same hfree hI
  · rw [Machine.load_store]; exact hv
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact hs.kept i hi a b c

attribute [local irreducible] readBaseTail

/-- `readBase`: `n` elements of the proof, each in range and the rest of the eight zero, read
into a new array and absorbed. -/
theorem readBaseCode_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) {st off len : Word} {s : KState}
    {Q : List Word → Machine → Prop}
    (ht : TRel m st s) (hp : Tr env.calldata off len s.transcript)
    (h : ∀ m' xs s', runK (readBase n) s = some (xs, s') → xs.length = n → TRel m' st s' →
      TStep m m' st → Arr m' (m.load 64#256) (xs.map fun x => BitVec.ofNat 256 x.val) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * n) → Q [m.load 64#256] m') :
    SCall R env (readBaseCode n) [st, off, len] m Q := by
  have hr := ht.chal
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hheld := ht.held
  have hfits := hp.fits
  refine SCall.intro ?_
  simp only [readBaseCode, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  have hov : Evm.bool (decide (m.load (st + 32#256) + 32#256 < m.load (st + 32#256))) = 0 := by
    with_reducible assumption
  have hin : Evm.bool (decide (len < m.load (st + 32#256) + 32#256)) = 0 := by
    with_reducible assumption
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hov hin
  refine finalize_allocation_spec fun hA hB => ?_
  replace hA : _ < 2 ^ 64 := Nat.lt_succ_of_le hA
  yul_run using henv
  yul_vars
  rename_i t5 _ _ _ _ _
  clear t5
  subst_vars
  have hnn : (BitVec.ofNat 256 n : Word).toNat = n := toNat_ofNat_small (by omega)
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hoN : (m.load (st + 32#256)).toNat = 4 * s.offset := ht.offset
  have ho32 : (m.load (st + 32#256) + 32#256).toNat = (m.load (st + 32#256)).toNat + 32 := by
    have e := BitVec.toNat_add (m.load (st + 32#256)) 32#256
    rw [show (32#256 : Word).toNat = 32 from rfl] at e
    have := (m.load (st + 32#256)).isLt
    omega
  rw [ho32] at hin
  have a32s : (st + 32#256).toNat = st.toNat + 32 := toNat_addLit (by have := hheld.1; omega)
  obtain ⟨hF, hF64⟩ := alloc_fresh hcd (by omega) (by omega) hA hB
  generalize ((m.store (64#256) _).store (m.load 64#256) (BitVec.ofNat 256 n)).write _ _ = m0
    at hF ⊢
  obtain ⟨hK0, hS0, hH0⟩ := Fresh.held hr hF
  have hFf := hF.free
  rw [hnn] at hFf hF64 hH0
  have e17 : (m.load 64#256 + BitVec.ofNat 256 (32 * n + 32)).toNat =
      (m.load 64#256).toNat + 32 * n + 32 := by rw [toNat_addLit (by omega)]; omega
  have e16 : (m.load 64#256 + 32#256).toNat = (m.load 64#256).toNat + 32 := toNat_addLit (by omega)
  have ecur : (off + m.load (st + 32#256)).toNat = off.toNat + (m.load (st + 32#256)).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hfit : s.offset + 8 ≤ s.transcript.size := by rw [hp.size]; omega
  have hU : ∀ j, j < 8 → s.transcript.getD (s.offset + j) 0 = natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j)) :=
    fun j hj => by
      rw [hp.elem _ (by omega), show off.toNat + 4 * (s.offset + j) =
        off.toNat + (m.load (st + 32#256)).toNat + 4 * j from by omega]
  have fin : ∀ (m1 : Machine), KRel m1 (m.load st) s → Step m m1 (m.load st) →
      Held m1 (m.load st) (free m) (free m + 32 + 32 * n) →
      m1.load (m.load 64#256) = BitVec.ofNat 256 n →
      (∀ j, j < n → u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j) < P) →
      (∀ j, n ≤ j → j < 8 → u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j) = 0) →
      (∀ j, j < n → m1.load (m.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
        BitVec.ofNat 256 (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j))) →
      ∀ m', KRel m' (m.load st) { s with
        input := s.input ++ readBytes env.calldata (off + m.load (st + 32#256)).toNat (4 * n), remaining := 0 } →
      Step m1 m' (m.load st) →
      Q [m.load 64#256] (m'.store (st + 32#256) (m.load (st + 32#256) + 32#256)) := by
    intro m1 hr1 hst1 hh1 hn1' hcan hpad hel m' hK hS
    have hz := chunk_drop_zero hfit (n := n) fun j h1 h2 => by
      rw [hU j h2, hpad j h1 h2]; rfl
    have hrun := runK_readBase hn1 hn8 hfit hz
    have hxs := take_chunk hfit hn8
    have hbytes : readBytes env.calldata (off + m.load (st + 32#256)).toNat (4 * n) =
        ((chunk s).take n).flatMap leBytes := by
      rw [ecur, readBytes_elems _ _ n hcan, hxs]
      refine congrArg (fun l : List F => l.flatMap leBytes) (List.map_congr_left fun j hj => ?_)
      exact (hU j (by have := List.mem_range.mp hj; omega)).symm
    obtain ⟨hT, hTS, hHt⟩ := TRel.advance (m.load (st + 32#256) + 32#256) ht
      (s1 := { s with offset := s.offset + 8,
                      input := s.input ++ ((chunk s).take n).flatMap leBytes, remaining := 0 })
      ⟨by rw [← hbytes]; exact hK.chal, rfl, Nat.zero_le _, fun h0 => absurd rfl h0⟩
      (hst1.trans hS) (by rw [ho32, hoN]; show _ = 4 * (s.offset + 8); omega)
    obtain ⟨hh2, hb2⟩ := hh1.step hS
    have hlenxs : ((chunk s).take n).length = n := by
      rw [List.length_take, chunk_length hfit]; omega
    have hle := hheld.1
    refine h _ _ _ hrun hlenxs hT hTS ⟨?_, ?_, fun j hj => ?_⟩ (hHt _ _ hh2)
    · rw [List.length_map, hlenxs]
      refine (congrArg BitVec.toNat ((Machine.load_store_ne _ _ ?_).trans
        ((load_kept fun i h1 h2 => hb2 i ?_ ?_).trans hn1'))).trans hnn
      all_goals omega
    · rw [List.length_map, hlenxs]; omega
    · rw [List.length_map, hlenxs] at hj
      have hqj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
      rw [hxs, List.map_map]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some, Function.comp_apply]
      rw [hU j (by omega), show (natToF (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j))).val = u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j) from
        Nat.mod_eq_of_lt (hcan j hj), ← hel j hj]
      refine (Machine.load_store_ne _ _ ?_).trans (load_kept fun i h1 h2 => hb2 i ?_ ?_)
      all_goals omega
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (k : ℕ) (bad cur dst v18 v19 : Word),
      l = [st, off, len, m.load 64#256, st + 32#256, m.load (st + 32#256), 0#256,
        m.load (st + 32#256) + 32#256, m.load 64#256, BitVec.ofNat 256 n <<< 5 + 32#256,
        m.load 64#256, BitVec.ofNat 256 n <<< 5 + 32#256, m.load 64#256 + 32#256, bad, cur,
        off + m.load (st + 32#256), dst, m.load 64#256 + BitVec.ofNat 256 (32 * n + 32),
        v18, v19, 0, 0, 0, 0, 0, 0, 0] ∧ k ≤ n ∧
      cur.toNat = off.toNat + (m.load (st + 32#256)).toNat + 4 * k ∧
      dst.toNat = (m.load 64#256).toNat + 32 + 32 * k ∧
      KRel m1 (m.load st) s ∧ Step m m1 (m.load st) ∧
      Held m1 (m.load st) (free m) (free m + 32 + 32 * n) ∧
      m1.load (m.load 64#256) = BitVec.ofNat 256 n ∧
      (bad = 0 → ∀ j, j < k → u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j) < P) ∧
      ∀ j, j < k → m1.load (m.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
        BitVec.ofNat 256 (u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * j)))
    ⟨0, _, _, _, _, _, rfl, Nat.zero_le _, ecur, e16, hK0, hS0, hH0, hF.len,
      fun _ j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩ ?_
  rintro l m1 ⟨k, bad, cur, dst, v18, v19, rfl, hk, hcur, hdst, hr1, hst1, hh1, hn1', hbad, hel⟩
  have hst' : m1.load st = m.load st :=
    load_kept fun i h1 h2 => (hheld.step hst1).2 i h1 (by omega)
  yul_run using henv
  · yul_vars
    rename_i hx h20 hne h13
    subst h13
    subst h20
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hdst, e17] at hx
    have hkn : k = n := by omega
    rw [hkn] at hcur hbad hel
    have hv20 : off + m.load (st + 32#256) - cur + 32#256 = BitVec.ofNat 256 (32 - 4 * n) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub, ecur, hcur,
        show (32#256 : Word).toNat = 32 from rfl, toNat_ofNat_small (by omega)]
      omega
    rw [hv20] at hne ⊢
    have hn7 : n < 8 := by
      by_contra hge
      exact hne (by rw [show 32 - 4 * n = 0 from by omega]; rfl)
    have hsh : (256#256 - BitVec.ofNat 256 (32 - 4 * n) <<< 3).toNat = 32 * n := by
      rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        toNat_ofNat_small (by omega), show (256#256 : Word).toNat = 256 from rfl]
      omega
    rw [hsh]
    refine readBaseTail_spec henv hn8 hst' hr1 fun hb0 m' l' hK hS hl3 => ?_
    obtain ⟨hb, hW⟩ := BitVec.or_eq_zero_iff.mp hb0
    have hW' : (wordOfBytes (readBytes env.calldata cur.toNat 32)).toNat < 2 ^ (32 * n) := by
      have e := congrArg BitVec.toNat hW
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
      exact (Nat.div_eq_zero_iff.mp e).resolve_left (by positivity)
    have zz : ∀ x, off.toNat + (m.load (st + 32#256)).toNat + 4 * n ≤ x →
        x < off.toNat + (m.load (st + 32#256)).toNat + 32 → byteAt env.calldata x = 0 := fun x h1 h2 => by
      have := pad_zero hW' (i := x - cur.toNat) (by omega)
      rwa [show cur.toNat + (x - cur.toNat) = x from by omega] at this
    rw [hl3]
    exact fin m1 hr1 hst1 hh1 hn1' (hbad hb) (fun j h1 h2 => u32le_zero
      (zz _ (by omega) (by omega)) (zz _ (by omega) (by omega)) (zz _ (by omega) (by omega))
      (zz _ (by omega) (by omega))) hel m' hK hS
  · yul_vars
    rename_i hx h20 hz20
    subst h20
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hdst, e17] at hx
    have hkn : k = n := by omega
    rw [hkn] at hcur hbad hel
    have hn8' : n = 8 := by
      have e := congrArg BitVec.toNat hz20
      rw [BitVec.toNat_add, BitVec.toNat_sub, ecur, hcur,
        show (32#256 : Word).toNat = 32 from rfl, show (0 : Word).toNat = 0 from rfl] at e
      omega
    refine readBaseTail_spec henv hn8 hst' hr1 fun hb0 m' l' hK hS hl3 => ?_
    rw [hl3]
    exact fin m1 hr1 hst1 hh1 hn1' (hbad hb0) (fun j h1 h2 => absurd h2 (by omega)) hel m' hK hS
  · yul_vars
    rename_i hx h18 h19 h13 tdst hd hcu
    subst hcu
    subst hd
    subst h13
    subst h19
    subst h18
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hdst, e17] at hx
    have hkn : k < n := by omega
    have h19 : (top4le (wordOfBytes (readBytes env.calldata cur.toNat 32))).toNat =
        u32le env.calldata (off.toNat + (m.load (st + 32#256)).toNat + 4 * k) := by rw [top4le_calldata, hcur]
    obtain ⟨hK3, hH3, hS3⟩ := Held.store (q := dst)
      (v := top4le (wordOfBytes (readBytes env.calldata cur.toNat 32))) hr1 hh1 (by omega)
      (by omega) hst1 (Nat.le_refl _)
    have hdk : dst = m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256 :=
      BitVec.eq_of_toNat_eq (by rw [hdst, elem_toNat (by omega)]; omega)
    refine fun _ => ⟨k + 1, _, _, _, _, _, rfl, by omega, ?_, ?_, hK3, hS3, hH3, ?_,
      fun hb0 j hj => ?_, fun j hj => ?_⟩
    · rw [toNat_addLit (by omega), hcur]; omega
    · rw [toNat_addLit (by omega), hdst]; omega
    · refine (Machine.load_store_ne _ _ ?_).trans hn1'
      omega
    · obtain ⟨hb, hfl⟩ := BitVec.or_eq_zero_iff.mp hb0
      replace hfl : Evm.bool _ = 0 := hfl
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
        BitVec.lt_def] at hfl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact hbad hb j hj'
      · rw [← h19]; exact hfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · have hqj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
        refine (Machine.load_store_ne _ _ ?_).trans (hel j hj')
        omega
      · rw [← hdk, Machine.load_store]
        exact BitVec.eq_of_toNat_eq
          (h19.trans (toNat_ofNat_small (le_of_lt (u32le_lt _ _))).symm)

/-- `readBase`: eight elements of the proof, read into a new array and absorbed. -/
theorem fun_readBase_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st off len : Word} {s : KState} {Q : List Word → Machine → Prop} (ht : TRel m st s)
    (hp : Tr env.calldata off len s.transcript)
    (h : ∀ m' xs s', runK (readBase 8) s = some (xs, s') → xs.length = 8 → TRel m' st s' →
      TStep m m' st → Arr m' (m.load 64#256) (xs.map fun x => BitVec.ofNat 256 x.val) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * 8) → Q [m.load 64#256] m') :
    SCall R env fun_readBase [st, off, len] m Q := by
  rw [fun_readBase_eq]
  exact readBaseCode_spec henv hcd (by decide) (by decide) ht hp h

/-- `readBase` of one element, as the proof of work reads it: the seven after it are zero. -/
theorem fun_readBase_b_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st off len : Word} {s : KState} {Q : List Word → Machine → Prop} (ht : TRel m st s)
    (hp : Tr env.calldata off len s.transcript)
    (h : ∀ m' xs s', runK (readBase 1) s = some (xs, s') → xs.length = 1 → TRel m' st s' →
      TStep m m' st → Arr m' (m.load 64#256) (xs.map fun x => BitVec.ofNat 256 x.val) →
      Held m' (m.load st) (free m) (free m + 32 + 32 * 1) → Q [m.load 64#256] m') :
    SCall R env fun_readBase_b [st, off, len] m Q := by
  rw [fun_readBase_b_eq]
  exact readBaseCode_spec henv hcd (by decide) (by decide) ht hp h

end ZkEvm
