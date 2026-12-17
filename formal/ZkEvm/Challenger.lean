module

public import ZkEvm.Field
public import ZkLeanVM.Evm.Memory

@[expose] public section

/-!
# The contracts' transcript, in the memory

The transcript occupies four words holding the input buffer pointer, the input length,
the digest being read and its remaining byte count. `Chal` locates both the state and
buffer below the free pointer, allowing the empty buffer at the zero slot.
`fun_ensureCapacity_spec` shows that resizing preserves the input and other live memory.

The draw inlined in `sampleBitsUnchecked` reads four bytes off the digest. When none
remain, a fresh digest of the input becomes both the new input and the source of the
draw. `fun_sampleBitsUnchecked_u32_spec` recovers the full four-byte result from the actual call
with the mask width set to 32.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The free memory pointer. -/
def free (m : Machine) : Nat := (m.load 64#256).toNat

theorem tooFar_iff {p n : Word} : tooFar p n = false ↔ p.toNat + n.toNat ≤ 2 ^ 32 := by
  rw [tooFar, decide_eq_false_iff_not, Nat.not_lt]; rfl

theorem toNat_addLit {a : Word} {k : Nat} (h : a.toNat + k < 2 ^ 256) :
    (a + BitVec.ofNat 256 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The transcript's state in the memory at `self`: the bytes absorbed, the digest being read
and the number of its bytes left. -/
structure Chal (m : Machine) (st : Word) (input : List UInt8) (out idx : Word) : Prop where
  lo : 128 ≤ st.toNat
  hi : st.toNat + 128 ≤ free m
  len : (m.load (st + 32#256)).toNat = input.length
  block : m.load (st + 64#256) = out
  left : m.load (st + 96#256) = idx
  cap : input.length ≤ (m.load (m.load st)).toNat
  bytes : readBytes m.memory ((m.load st).toNat + 32) input.length = input
  top : (m.load st).toNat + 32 + input.length ≤ 2 ^ 32
  buf : (m.load st).toNat = 96 ∧ (m.load (m.load st)).toNat = 0 ∨
    128 ≤ (m.load st).toNat ∧ (m.load st).toNat + 32 + (m.load (m.load st)).toNat ≤ free m ∧
      ((m.load st).toNat + 32 + (m.load (m.load st)).toNat ≤ st.toNat ∨
        st.toNat + 128 ≤ (m.load st).toNat)

theorem tooFar32 {p : Word} (h : tooFar p 32 = false) : p.toNat + 32 ≤ 2 ^ 32 := tooFar_iff.mp h

/-- A size rounded up to whole words. -/
theorem round32 {n : Word} (h : n.toNat ≤ 2 ^ 65) :
    ((n + 63#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = (n.toNat + 63) / 32 * 32 := by
  have e : ((n + 63#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = (n + 63#256).toNat &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904 := by
    rw [BitVec.toNat_and]; rfl
  rw [e, toNat_addLit (by omega), and_split 5, show 115792089237316195423570985008687907853269984665640564039457584007913129639904 % 2 ^ 5 = 0 from by norm_num,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639904 / 2 ^ 5 = 2 ^ 251 - 1 from by norm_num, Nat.and_zero,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Whether a byte is of the state's buffer: its length word and its capacity. -/
def inBuf (m : Machine) (st : Word) (i : Nat) : Prop :=
  (m.load st).toNat ≤ i ∧ i < (m.load st).toNat + 32 + (m.load (m.load st)).toNat

/-- What the transcript's functions leave of the memory: the free pointer no lower; the bytes
below it but for the state, its buffer and the free pointer; the buffer where it was or above
the old free pointer. So what a caller holds below the free pointer and apart from the state and
its buffer, it still holds, and apart from them, after any number of such calls (`Step.trans`). -/
structure Step (m m' : Machine) (st : Word) : Prop where
  free : free m ≤ free m'
  kept : ∀ i, i < ZkEvm.free m → ¬(st.toNat ≤ i ∧ i < st.toNat + 128) → ¬(64 ≤ i ∧ i < 96) →
    ¬inBuf m st i → m'.byte i = m.byte i
  moved : ∀ i, inBuf m' st i → inBuf m st i ∨ ZkEvm.free m ≤ i

theorem Step.refl (m : Machine) (st : Word) : Step m m st :=
  ⟨Nat.le_refl _, fun _ _ _ _ _ => rfl, fun _ h => Or.inl h⟩

theorem Step.trans {m m' m'' : Machine} {st : Word} (h1 : Step m m' st) (h2 : Step m' m'' st) :
    Step m m'' st := by
  refine ⟨h1.free.trans h2.free, fun i hi hs hf hb => ?_, fun i hi => ?_⟩
  · rw [← h1.kept i hi hs hf hb]
    refine h2.kept i (lt_of_lt_of_le hi h1.free) hs hf fun hb' => ?_
    rcases h1.moved i hb' with h | h
    · exact hb h
    · omega
  · rcases h2.moved i hi with h | h
    · exact h1.moved i h
    · exact Or.inr (h1.free.trans h)

/-- The buffer is where it was when the state's pointer to it and its length word are. -/
theorem moved_of_kept {m m' : Machine} {st : Word}
    (hk : ∀ i, (st.toNat ≤ i ∧ i < st.toNat + 32) ∨
      ((m.load st).toNat ≤ i ∧ i < (m.load st).toNat + 32) → m'.byte i = m.byte i)
    (i : Nat) (hi : inBuf m' st i) : inBuf m st i := by
  have e0 : m'.load st = m.load st := Machine.load_congr fun j hj => hk _ (Or.inl ⟨by omega, by omega⟩)
  have e1 : m'.load (m.load st) = m.load (m.load st) :=
    Machine.load_congr fun j hj => hk _ (Or.inr ⟨by omega, by omega⟩)
  rw [inBuf, e0, e1] at hi
  exact hi

/-- What a call that may have moved the buffer leaves: the state, and the memory below the free
pointer but for the state's pointer to the buffer and the free pointer itself. -/
structure Grown (m m' : Machine) (st minCap : Word) (input : List UInt8) (out idx : Word) :
    Prop where
  chal : Chal m' st input out idx
  cap : minCap.toNat ≤ (m'.load (m'.load st)).toNat
  free : free m ≤ free m'
  kept : ∀ i, i < ZkEvm.free m → ¬(st.toNat ≤ i ∧ i < st.toNat + 32) → ¬(64 ≤ i ∧ i < 96) →
    m'.byte i = m.byte i
  moved : ∀ i, inBuf m' st i → inBuf m st i ∨ ZkEvm.free m ≤ i

/-- If the buffer already fits, the optimized append skips the grow call. -/
theorem Grown.refl {self n : Word} {input : List UInt8} {out idx : Word}
    (hc : Chal m self input out idx) (h : Evm.bool (decide (m.load (m.load self) < n)) = 0) :
    Grown m m self n input out idx := by
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at h
  exact ⟨hc, h, Nat.le_refl _, fun _ _ _ _ => rfl, fun _ hi => Or.inl hi⟩

theorem Grown.step {m m' : Machine} {st minCap : Word} {input : List UInt8} {out idx : Word}
    (h : Grown m m' st minCap input out idx) : Step m m' st :=
  ⟨h.free, fun i hi hs hf _ => h.kept i hi (fun hh => hs ⟨hh.1, by omega⟩) hf, h.moved⟩

theorem ensure_final {m3 : Machine} {self minCap nc fp : Word} {input : List UInt8}
    {out idx : Word} (hc : Chal m self input out idx)
    (h1 : ∀ i, i < (m.load 64#256).toNat → ¬(64 ≤ i ∧ i < 96) → m3.byte i = m.byte i)
    (h2 : m3.load (m.load 64#256) = nc) (h3 : m3.load 64#256 = fp)
    (h4 : readBytes m3.memory ((m.load 64#256).toNat + 32) input.length = input)
    (h5 : (m.load 64#256).toNat + 32 + input.length ≤ 2 ^ 32) (hlen : input.length ≤ nc.toNat)
    (hmin : minCap.toNat ≤ nc.toNat) (hfp : (m.load 64#256).toNat + 32 + nc.toNat ≤ fp.toNat) :
    Grown m (m3.store self (m.load 64#256)) self minCap input out idx := by
  have hlo := hc.lo
  have hhi : self.toNat + 128 ≤ (m.load 64#256).toNat := hc.hi
  have hF := (m.load 64#256).isLt
  have hfm : free m = (m.load 64#256).toNat := rfl
  generalize m.load 64#256 = nb at *
  have a32 : (self + 32#256).toNat = self.toNat + 32 := toNat_addLit (by omega)
  have a64 : (self + 64#256).toNat = self.toNat + 64 := toNat_addLit (by omega)
  have a96 : (self + 96#256).toNat = self.toNat + 96 := toNat_addLit (by omega)
  have l0 : (m3.store self nb).load self = nb := Machine.load_store _ _ _
  have l1 : (m3.store self nb).load nb = nc := by
    rw [Machine.load_store_ne _ _ (by omega), h2]
  have l2 : (m3.store self nb).load 64#256 = fp := by
    rw [Machine.load_store_ne _ _ (by show (64#256 : Word).toNat + 32 ≤ self.toNat ∨ _; left; exact hlo.trans' (by decide)), h3]
  have field : ∀ q : Word, self.toNat + 32 ≤ q.toNat → q.toNat + 32 ≤ self.toNat + 128 →
      (m3.store self nb).load q = m.load q := by
    intro q q1 q2
    rw [Machine.load_store_ne _ _ (by omega)]
    refine Machine.load_congr fun i hi => ?_
    exact h1 (q.toNat + i) (by omega) (by omega)
  refine ⟨⟨hlo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show self.toNat + 128 ≤ ((m3.store self nb).load 64#256).toNat
    rw [l2]; omega
  · rw [field _ (by omega) (by omega)]; exact hc.len
  · rw [field _ (by omega) (by omega)]; exact hc.block
  · rw [field _ (by omega) (by omega)]; exact hc.left
  · rw [l0, l1]; exact hlen
  · rw [l0]
    refine Eq.trans (Machine.read_congr fun i hi => ?_) h4
    exact Machine.byte_store_ne _ _ (by omega)
  · rw [l0]; exact h5
  · rw [l0, l1]
    refine Or.inr ⟨by omega, ?_, Or.inr (by omega)⟩
    show _ ≤ ((m3.store self nb).load 64#256).toNat
    rw [l2]; exact hfp
  · rw [l0, l1]; exact hmin
  · show free m ≤ ((m3.store self nb).load 64#256).toNat
    rw [l2, hfm]; omega
  · intro i hi hs hf
    rw [hfm] at hi
    rw [Machine.byte_store_ne _ _ (by omega)]
    exact h1 i hi hf
  · intro i hi
    have h0 := hi.1
    rw [l0] at h0
    exact Or.inr (by omega)

/-- The compiler emits the alignment mask as a literal or a bitwise complement. -/
def AlignMask (e : Expr) : Prop :=
  ∀ {R : Array UInt8 → Prop} {env : Env} {l : List Word} {m : Machine} {Q : Word → Machine → Prop},
    Q 115792089237316195423570985008687907853269984665640564039457584007913129639904#256 m → SEval1 R env e l m Q

theorem alignMaskLit : AlignMask (.lit 115792089237316195423570985008687907853269984665640564039457584007913129639904) := by
  intro R env l m Q h
  exact SEval1.lit h

theorem alignMaskNot : AlignMask (.op .not [.lit 31]) := by
  intro R env l m Q h
  yul_run
  exact h

theorem ensure_tail {mask : Expr} (hm : AlignMask mask) {self minCap buf cap x4 x5 nc0 : Word} {input : List UInt8} {out idx : Word}
    {Q : List Word → Machine → Prop}
    (hc : Chal m self input out idx) (hbuf : buf = m.load self) (hcap : cap = m.load buf)
    (hlt : cap < minCap) (h0 : nc0 = cap ∨ nc0 = 64#256)
    (h : ∀ m', (minCap.toNat ≤ 2 ^ 64 → Grown m m' self minCap input out idx) → Q [] m') :
    SExecs R env
    [Stmt.loop (Expr.op Op.lt [Expr.var 6, Expr.var 1]) [] [Stmt.set [6] (Expr.op Op.shl [Expr.lit 1, Expr.var 6])],
      Stmt.set [7] (Expr.op Op.mload [Expr.op Op.add [Expr.var 0, Expr.lit 32]]),
      Stmt.set [8] (Expr.op Op.mload [Expr.lit 64]), Stmt.expr (Expr.op Op.mstore [Expr.var 8, Expr.var 6]),
      Stmt.expr
        (Expr.op Op.mstore
          [Expr.lit 64,
            Expr.op Op.add
              [Expr.var 8,
                Expr.op Op.and
                  [Expr.op Op.add [Expr.var 6, Expr.lit 63],
                    mask]]]),
      Stmt.ite (Expr.var 7)
        [Stmt.expr
            (Expr.op Op.mcopy
              [Expr.op Op.add [Expr.var 8, Expr.lit 32], Expr.op Op.add [Expr.var 2, Expr.lit 32], Expr.var 7])]
        [],
      Stmt.expr (Expr.op Op.mstore [Expr.var 0, Expr.var 8])]
    [self, minCap, buf, cap, x4, x5, nc0, 0, 0] m fun _ _ m' => Q [] m' := by
  have hlt' : cap.toNat < minCap.toNat := BitVec.lt_def.mp hlt
  refine SExecs.loop ?_
  refine STurns.inv (fun l m_ => m_ = m ∧ ∃ nc : Word, l = [self, minCap, buf, cap, x4, x5, nc, 0, 0] ∧
    (minCap.toNat ≤ 2 ^ 64 → nc.toNat ≤ 2 ^ 65)) ⟨rfl, nc0, rfl, ?_⟩ ?_
  · intro hm
    rcases h0 with rfl | rfl
    · omega
    · decide
  rintro l m_ ⟨rfl, nc, rfl, hn⟩
  yul_run
  all_goals try (refine hm ?_; yul_run)
  all_goals yul_vars
  all_goals subst_vars
  · -- the buffer's bytes are copied
    have hz : Evm.bool (decide (nc < minCap)) = 0 := by assumption
    have tnb : tooFar (m_.load 64#256) 32 = false := by assumption
    have hu : m_.load (self + 32#256) ≠ 0 := by assumption
    have tdst : tooFar (m_.load 64#256 + 32#256) (m_.load (self + 32#256)) = false := by
      assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hz
    refine h _ fun hm => ?_
    have hnc := hn hm
    have hnb := tooFar32 tnb
    have hdst := tooFar_iff.mp tdst
    have hlen := hc.len
    have htop := hc.top
    have hcap := hc.cap
    have hF : free m_ = (m_.load 64#256).toNat := rfl
    have hfree := hc.hi
    have a1 : (m_.load 64#256 + 32#256).toNat = (m_.load 64#256).toNat + 32 :=
      toNat_addLit (by omega)
    have a2 : (m_.load self + 32#256).toNat = (m_.load self).toNat + 32 := toNat_addLit (by omega)
    have hne : input.length ≠ 0 := by
      intro h0
      apply hu
      apply BitVec.eq_of_toNat_eq
      rw [hlen, h0]; rfl
    have hb := hc.buf
    rw [a1, a2, hlen]
    refine ensure_final (fp := m_.load 64#256 + (nc + 63#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)) hc ?_ ?_ ?_ ?_
      (by omega) (by omega) hz ?_
    · intro i hi hf
      rw [Machine.byte_write_ne _ _ (by omega), Machine.byte_store_ne _ _ (by
        show i < (64#256 : Word).toNat ∨ (64#256 : Word).toNat + 32 ≤ i
        have : (64#256 : Word).toNat = 64 := rfl
        omega), Machine.byte_store_ne _ _ (by omega)]
    · rw [Machine.load_write_ne _ _ (by omega), Machine.load_store_ne _ _ (by
        show (m_.load 64#256).toNat + 32 ≤ (64#256 : Word).toNat ∨ (64#256 : Word).toNat + 32 ≤ _
        have : (64#256 : Word).toNat = 64 := rfl
        omega), Machine.load_store]
    · rw [Machine.load_write_ne _ _ (by
        show (64#256 : Word).toNat + 32 ≤ _ ∨ _
        have : (64#256 : Word).toNat = 64 := rfl
        omega), Machine.load_store]
    · have e := Machine.read_write ((m_.store (m_.load 64#256) nc).store (64#256)
        (m_.load 64#256 + (nc + 63#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256))) ((m_.load 64#256).toNat + 32)
        (readBytes ((m_.store (m_.load 64#256) nc).store (64#256)
          (m_.load 64#256 + (nc + 63#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256))).memory ((m_.load self).toNat + 32)
          input.length)
      rw [readBytes_length] at e
      rw [e]
      refine Eq.trans (Machine.read_congr fun i hi => ?_) hc.bytes
      rw [Machine.byte_store_ne _ _ (by
        show _ < (64#256 : Word).toNat ∨ (64#256 : Word).toNat + 32 ≤ _
        have : (64#256 : Word).toNat = 64 := rfl
        omega), Machine.byte_store_ne _ _ (by omega)]
    · rw [BitVec.toNat_add, round32 hnc]
      omega
  · -- nothing was absorbed: nothing is copied
    have hz : Evm.bool (decide (nc < minCap)) = 0 := by assumption
    have tnb : tooFar (m_.load 64#256) 32 = false := by assumption
    have hu : m_.load (self + 32#256) = 0 := by assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hz
    refine h _ fun hm => ?_
    have hnc := hn hm
    have hnb := tooFar32 tnb
    have hlen := hc.len
    have hcap := hc.cap
    have hfree := hc.hi
    have hF : free m_ = (m_.load 64#256).toNat := rfl
    have h0 : input.length = 0 := by rw [← hlen, hu]; rfl
    refine ensure_final (fp := m_.load 64#256 + (nc + 63#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)) hc ?_ ?_ ?_ ?_
      (by omega) (by omega) hz ?_
    · intro i hi hf
      rw [Machine.byte_store_ne _ _ (by
        show i < (64#256 : Word).toNat ∨ (64#256 : Word).toNat + 32 ≤ i
        have : (64#256 : Word).toNat = 64 := rfl
        omega), Machine.byte_store_ne _ _ (by omega)]
    · rw [Machine.load_store_ne _ _ (by
        show (m_.load 64#256).toNat + 32 ≤ (64#256 : Word).toNat ∨ (64#256 : Word).toNat + 32 ≤ _
        have : (64#256 : Word).toNat = 64 := rfl
        omega), Machine.load_store]
    · rw [Machine.load_store]
    · rw [h0, List.length_eq_zero_iff.mp h0]; rfl
    · rw [BitVec.toNat_add, round32 hnc]
      omega
  · -- a turn doubles the size
    rename_i hz
    rw [bool_ne_zero, decide_eq_true_eq, BitVec.lt_def] at hz
    refine fun _ => ⟨trivial, _, rfl, fun hm => ?_⟩
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega

/-- `_ensureCapacity` leaves the state as it is read, in a buffer of the size asked. -/
theorem fun_ensureCapacity_wide_spec {self minCap : Word} {input : List UInt8} {out idx : Word}
    {Q : List Word → Machine → Prop} (hc : Chal m self input out idx)
    (h : ∀ m', (minCap.toNat ≤ 2 ^ 64 → Grown m m' self minCap input out idx) → Q [] m') :
    SCall R env fun_ensureCapacity [self, minCap] m Q := by
  refine SCall.intro ?_
  simp only [fun_ensureCapacity, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  · rename_i hz
    simp only [bool_ne_zero, bool_eq_zero, decide_eq_true_eq, decide_eq_false_iff_not,
      BitVec.lt_def, Nat.not_lt] at hz
    exact h m fun _ => ⟨hc, hz, Nat.le_refl _, fun _ _ _ _ => rfl, fun _ hi => Or.inl hi⟩
  · rename_i hz _
    simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
    exact ensure_tail alignMaskLit hc rfl rfl hz (Or.inl rfl) h
  · rename_i hz _
    simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
    exact ensure_tail alignMaskLit hc rfl rfl hz (Or.inr rfl) h

/-- `_ensureCapacity` leaves the state as it is read, in a buffer of the size asked. -/
theorem fun_ensureCapacity_b_wide_spec {self minCap : Word} {input : List UInt8} {out idx : Word}
    {Q : List Word → Machine → Prop} (hc : Chal m self input out idx)
    (h : ∀ m', (minCap.toNat ≤ 2 ^ 64 → Grown m m' self minCap input out idx) → Q [] m') :
    SCall R env fun_ensureCapacity_b [self, minCap] m Q := by
  refine SCall.intro ?_
  simp only [fun_ensureCapacity_b, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  all_goals yul_vars
  all_goals subst_vars
  · rename_i hz
    simp only [bool_ne_zero, bool_eq_zero, decide_eq_true_eq, decide_eq_false_iff_not,
      BitVec.lt_def, Nat.not_lt] at hz
    exact h m fun _ => ⟨hc, hz, Nat.le_refl _, fun _ _ _ _ => rfl, fun _ hi => Or.inl hi⟩
  · rename_i hz _
    simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
    exact ensure_tail alignMaskNot hc rfl rfl hz (Or.inl rfl) h
  · rename_i hz _
    simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
    exact ensure_tail alignMaskNot hc rfl rfl hz (Or.inr rfl) h

theorem fun_ensureCapacity_b_spec {self minCap : Word} {input : List UInt8} {out idx : Word}
    {Q : List Word → Machine → Prop} (hc : Chal m self input out idx)
    (h : ∀ m', (minCap.toNat ≤ 2 ^ 40 → Grown m m' self minCap input out idx) → Q [] m') :
    SCall R env fun_ensureCapacity_b [self, minCap] m Q :=
  fun_ensureCapacity_b_wide_spec hc fun m' hG => h m' fun hsmall => hG (by omega)

theorem fun_ensureCapacity_spec {self minCap : Word} {input : List UInt8} {out idx : Word}
    {Q : List Word → Machine → Prop} (hc : Chal m self input out idx)
    (h : ∀ m', (minCap.toNat ≤ 2 ^ 40 → Grown m m' self minCap input out idx) → Q [] m') :
    SCall R env fun_ensureCapacity [self, minCap] m Q :=
  fun_ensureCapacity_wide_spec hc fun m' hG => h m' fun hsmall => hG (by omega)

/-- Bytes folded to a number: below the bytes' range, and each byte a digit of it. -/
theorem fold_digits (bs : List UInt8) :
    bs.foldl (fun acc b => 256 * acc + b.toNat) 0 < 256 ^ bs.length ∧
      ∀ i (h : i < bs.length),
        bs.foldl (fun acc b => 256 * acc + b.toNat) 0 / 256 ^ (bs.length - 1 - i) % 256 =
          bs[i].toNat := by
  induction bs using List.reverseRecOn with
  | nil => exact ⟨by decide, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | append_singleton bs b ih =>
    obtain ⟨h1, h2⟩ := ih
    have hb := b.toNat_lt
    have hl : (bs ++ [b]).length = bs.length + 1 := by
      rw [List.length_append]; rfl
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hl, Nat.pow_succ]; omega
    · rw [hl]
      by_cases hlast : i = bs.length
      · subst hlast
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero, Nat.add_sub_cancel, Nat.pow_zero,
          Nat.div_one]
        omega
      · have hi' : i < bs.length := by omega
        rw [List.getElem_append_left hi', ← h2 i hi',
          show bs.length + 1 - 1 - i = (bs.length - 1 - i) + 1 by omega, Nat.pow_succ,
          Nat.mul_comm (256 ^ _) 256, ← Nat.div_div_eq_div_mul]
        congr 2
        omega

/-- A word of 32 bytes has those bytes. -/
theorem bytesOfWord_wordOfBytes {bs : List UInt8} (h : bs.length = 32) :
    bytesOfWord (wordOfBytes bs) = bs := by
  obtain ⟨h1, h2⟩ := fold_digits bs
  rw [h] at h1
  apply List.ext_getElem
  · rw [bytesOfWord_length, h]
  · intro i hi hi'
    have e := getD_bytesOfWord (wordOfBytes bs) i (by rwa [bytesOfWord_length] at hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at e
    rw [e]
    apply UInt8.toNat_inj.mp
    have h3 := h2 i hi'
    rw [h] at h3
    have hW : (wordOfBytes bs).toNat = bs.foldl (fun acc b => 256 * acc + b.toNat) 0 := by
      rw [wordOfBytes, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_eq h1 (by norm_num))
    rw [UInt8.toNat_ofNat', hW, Nat.shiftRight_eq_div_pow, ← h3,
      show (256 : ℕ) ^ (32 - 1 - i) = 2 ^ (8 * (31 - i)) by
        rw [show 32 - 1 - i = 31 - i by omega, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]]

theorem keccak256_length (input : List UInt8) : (Terminal.keccak256 input).length = 32 := by
  simp only [Terminal.keccak256, List.length_flatMap, Terminal.bytesOfLane, List.length_map,
    List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]

/-- `finalize_allocation` moves the free memory pointer past what was taken. -/
theorem finalize_allocation_spec {p size : Word} {Q : List Word → Machine → Prop}
    (h : (p + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat ≤ 18446744073709551615 →
      p.toNat ≤ (p + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat →
      Q [] (m.store 64#256 (p + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)))) :
    SCall R env finalize_allocation [p, size] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  exact h z1 z2

/-- `finalize_allocation_b` moves the free memory pointer past what was taken. -/
theorem finalize_allocation_b_spec {p size : Word} {Q : List Word → Machine → Prop}
    (h : (p + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat ≤ 18446744073709551615 →
      p.toNat ≤ (p + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat →
      Q [] (m.store 64#256 (p + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)))) :
    SCall R env finalize_allocation_b [p, size] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_b, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  exact h z1 z2

/-- The free memory pointer moved 96 bytes past a place. -/
theorem finalize_allocation_44528_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 96#256).toNat = p.toNat + 96 → p.toNat + 96 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 96#256))) :
    SCall R env finalize_allocation_44528 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_44528, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (p + 96#256).toNat = p.toNat + 96 := by
    have := p.isLt
    rw [BitVec.toNat_add, show (96#256 : Word).toNat = 96 from rfl] at z2 ⊢
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-- The free memory pointer moved 64 bytes past a place. -/
theorem finalize_allocation_44534_spec {p : Word} {Q : List Word → Machine → Prop}
    (h : (p + 64#256).toNat = p.toNat + 64 → p.toNat + 64 < 2 ^ 64 →
      Q [] (m.store 64#256 (p + 64#256))) :
    SCall R env finalize_allocation_44534 [p] m Q := by
  refine SCall.intro ?_
  simp only [finalize_allocation_44534, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  have e : (p + 64#256).toNat = p.toNat + 64 := by
    have := p.isLt
    rw [BitVec.toNat_add, show (64#256 : Word).toNat = 64 from rfl] at z2 ⊢
    omega
  rw [show (18446744073709551615#256 : Word).toNat = 18446744073709551615 from rfl] at z1
  exact h e (by omega)

/-- Memory taken at the free memory pointer, its size rounded up to whole words. -/
theorem allocate_memory_spec {size : Word} {Q : List Word → Machine → Prop}
    (h : (m.load 64#256 + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat ≤ 18446744073709551615 →
      free m ≤ (m.load 64#256 + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat →
      Q [m.load 64#256] (m.store 64#256 (m.load 64#256 + ((size + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)))) :
    SCall R env allocate_memory [size] m Q := by
  refine SCall.intro ?_
  simp only [allocate_memory, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  obtain ⟨z1, z2⟩ := BitVec.or_eq_zero_iff.mp hz
  rw [show (0#256 : Word) = 0 from rfl, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    Nat.not_lt] at z1 z2
  exact h z1 z2


/-- A word read is the same where the memory's bytes are. -/
theorem load_kept {m m' : Machine} {q : Word}
    (h : ∀ i, q.toNat ≤ i → i < q.toNat + 32 → m'.byte i = m.byte i) : m'.load q = m.load q :=
  Machine.load_congr fun i hi => h _ (Nat.le_add_right _ _) (by omega)

/-- The state read from another memory: one that has the bytes of the buffer and of the state's
first two words, whatever digest and count it has. -/
theorem Chal.update {m m' : Machine} {self : Word} {input : List UInt8} {out idx out' idx' : Word}
    (hc : Chal m self input out idx)
    (hk : ∀ i, (self.toNat ≤ i ∧ i < self.toNat + 64) ∨ ((m.load self).toNat ≤ i ∧
      i < (m.load self).toNat + 32 + (m.load (m.load self)).toNat) → m'.byte i = m.byte i)
    (hout : m'.load (self + 64#256) = out') (hidx : m'.load (self + 96#256) = idx')
    (hf : free m ≤ free m') : Chal m' self input out' idx' := by
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have a32 : (self + 32#256).toNat = self.toNat + 32 := toNat_addLit (by omega)
  have e0 : m'.load self = m.load self := load_kept fun i h1 h2 => hk i (Or.inl ⟨h1, by omega⟩)
  have e1 : m'.load (self + 32#256) = m.load (self + 32#256) :=
    load_kept fun i h1 h2 => hk i (Or.inl ⟨by omega, by omega⟩)
  have e2 : m'.load (m.load self) = m.load (m.load self) :=
    load_kept fun i h1 h2 => hk i (Or.inr ⟨h1, by omega⟩)
  have hcap := hc.cap
  refine ⟨hlo, by omega, ?_, hout, hidx, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact hc.len
  · rw [e0, e2]; exact hcap
  · rw [e0]
    refine Eq.trans (Machine.read_congr fun i hi => ?_) hc.bytes
    exact hk _ (Or.inr ⟨by omega, by omega⟩)
  · rw [e0]; exact hc.top
  · rw [e0, e2]
    rcases hc.buf with hb | ⟨hb1, hb2, hb3⟩
    · exact Or.inl hb
    · exact Or.inr ⟨hb1, by omega, hb3⟩

theorem c64 : (64#256 : Word).toNat = 64 := rfl

/-- The count of the digest's bytes left, set. -/
theorem Chal.setLeft {m : Machine} {self : Word} {input : List UInt8} {out idx : Word}
    (hc : Chal m self input out idx) (v : Word) :
    Chal (m.store (self + 96#256) v) self input out v ∧
      free (m.store (self + 96#256) v) = free m := by
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have a64 : (self + 64#256).toNat = self.toNat + 64 := toNat_addLit (by omega)
  have a96 : (self + 96#256).toNat = self.toNat + 96 := toNat_addLit (by omega)
  have hfree : free (m.store (self + 96#256) v) = free m := by
    show ((m.store (self + 96#256) v).load 64#256).toNat = _
    rw [Machine.load_store_ne _ _ (by have := c64; omega)]
    rfl
  refine ⟨hc.update (fun i hi => ?_) ?_ (Machine.load_store _ _ _) (by omega), hfree⟩
  · have hb := hc.buf
    exact Machine.byte_store_ne _ _ (by omega)
  · rw [Machine.load_store_ne _ _ (by omega)]
    exact hc.block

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

/-- Where the shift of the digest comes from: the count of its bytes left. -/
theorem shift_left {idx : Word} (h0 : idx ≠ 0) (h4 : idx.toNat % 4 = 0) (h32 : idx.toNat ≤ 32) :
    ((32#256 - idx) <<< 3 &&& 2040#256).toNat = (32 - idx.toNat) * 8 := by
  have hne : idx.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have hcases : idx.toNat = 4 ∨ idx.toNat = 8 ∨ idx.toNat = 12 ∨ idx.toNat = 16 ∨
      idx.toNat = 20 ∨ idx.toNat = 24 ∨ idx.toNat = 28 ∨ idx.toNat = 32 := by omega
  have e : idx = BitVec.ofNat 256 idx.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt idx.isLt).symm)
  rcases hcases with h | h | h | h | h | h | h | h <;> (rw [h] at e; subst e; rfl)

/-- The digest written to a buffer that holds it, and the state set to read it. -/
theorem flush_final {m : Machine} {self dw : Word} (hlo : 128 ≤ self.toNat)
    (hhi : self.toNat + 128 ≤ free m) (hb : 128 ≤ (m.load self).toNat)
    (hbf : (m.load self).toNat + 32 + (m.load (m.load self)).toNat ≤ free m)
    (hcap : 32 ≤ (m.load (m.load self)).toNat)
    (hd : (m.load self).toNat + 32 + (m.load (m.load self)).toNat ≤ self.toNat ∨
      self.toNat + 128 ≤ (m.load self).toNat)
    (htop : (m.load self).toNat + 64 ≤ 2 ^ 32) :
    Chal ((((m.store (m.load self + 32#256) dw).store (self + 32#256) 32#256).store
      (self + 64#256) dw).store (self + 96#256) 32#256) self (bytesOfWord dw) dw 32#256 ∧
    free ((((m.store (m.load self + 32#256) dw).store (self + 32#256) 32#256).store
      (self + 64#256) dw).store (self + 96#256) 32#256) = free m ∧
    ∀ i, ¬(self.toNat + 32 ≤ i ∧ i < self.toNat + 128) →
      ¬((m.load self).toNat + 32 ≤ i ∧ i < (m.load self).toNat + 64) →
      ((((m.store (m.load self + 32#256) dw).store (self + 32#256) 32#256).store
        (self + 64#256) dw).store (self + 96#256) 32#256).byte i = m.byte i := by
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have a32 : (self + 32#256).toNat = self.toNat + 32 := toNat_addLit (by omega)
  have a64 : (self + 64#256).toNat = self.toNat + 64 := toNat_addLit (by omega)
  have a96 : (self + 96#256).toNat = self.toNat + 96 := toNat_addLit (by omega)
  have b32 : (m.load self + 32#256).toNat = (m.load self).toNat + 32 := toNat_addLit (by omega)
  generalize hm' : (((m.store (m.load self + 32#256) dw).store (self + 32#256) 32#256).store
      (self + 64#256) dw).store (self + 96#256) 32#256 = m'
  have kept : ∀ i, ¬(self.toNat + 32 ≤ i ∧ i < self.toNat + 128) →
      ¬((m.load self).toNat + 32 ≤ i ∧ i < (m.load self).toNat + 64) → m'.byte i = m.byte i := by
    intro i h1 h2
    rw [← hm', Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
  have e0 : m'.load self = m.load self := load_kept fun i h1 h2 => kept i (by omega) (by omega)
  have e1 : m'.load (m.load self) = m.load (m.load self) :=
    load_kept fun i h1 h2 => kept i (by omega) (by omega)
  have ef : free m' = free m := by
    show (m'.load 64#256).toNat = (m.load 64#256).toNat
    rw [load_kept fun i h1 h2 => kept i (by have := c64; omega) (by have := c64; omega)]
  refine ⟨⟨hlo, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ef, kept⟩
  · rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store, bytesOfWord_length]
    rfl
  · rw [← hm', Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [← hm', Machine.load_store]
  · rw [e0, e1, bytesOfWord_length]; exact hcap
  · rw [e0, bytesOfWord_length, ← Machine.read_store m (m.load self + 32#256) dw, b32]
    refine Machine.read_congr fun i hi => ?_
    rw [← hm', Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]
  · rw [e0, bytesOfWord_length]; omega
  · rw [e0, e1, ef]
    exact Or.inr ⟨hb, hbf, hd⟩

theorem add_neg4 (x : Word) : x + ~~~3#256 = x - 4#256 := by bv_omega

/-- The four bytes read off the digest when `idx` of its bytes are left. -/
def drawW (out idx : Word) : Word :=
  out >>> ((32#256 - idx) <<< 3 &&& 2040#256).toNat &&& 4294967295#256

/-- What a draw leaves: the state, and of the memory what `Step` says. -/
structure Drawn (m m' : Machine) (st : Word) (input : List UInt8) (out idx : Word) : Prop where
  chal : Chal m' st input out idx
  step : Step m m' st

/-- A draw from a digest that has bytes left. -/
theorem draw_keep {m : Machine} {self : Word} {input : List UInt8} {out idx : Word}
    (hc : Chal m self input out idx) (v : Word) :
    Drawn m (m.store (self + 96#256) v) self input out v := by
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have a96 : (self + 96#256).toNat = self.toNat + 96 := toNat_addLit (by omega)
  have hb := hc.buf
  obtain ⟨h1, h2⟩ := hc.setLeft v
  exact ⟨h1, by omega, fun i _ hs _ _ => Machine.byte_store_ne _ _ (by omega),
    fun i hi => Or.inl (moved_of_kept (fun j hj => Machine.byte_store_ne _ _ (by omega)) i hi)⟩

/-- The digest written, the state set to read it, and its first four bytes taken. -/
theorem draw_flush {m : Machine} {self dw : Word} (hlo : 128 ≤ self.toNat)
    (hhi : self.toNat + 128 ≤ free m) (hb : 128 ≤ (m.load self).toNat)
    (hbf : (m.load self).toNat + 32 + (m.load (m.load self)).toNat ≤ free m)
    (hcap : 32 ≤ (m.load (m.load self)).toNat)
    (hd : (m.load self).toNat + 32 + (m.load (m.load self)).toNat ≤ self.toNat ∨
      self.toNat + 128 ≤ (m.load self).toNat)
    (htop : (m.load self).toNat + 64 ≤ 2 ^ 32) :
    Chal (((((m.store (m.load self + 32#256) dw).store (self + 32#256) 32#256).store
      (self + 64#256) dw).store (self + 96#256) 32#256).store (self + 96#256) 28#256) self
      (bytesOfWord dw) dw 28#256 ∧
    free (((((m.store (m.load self + 32#256) dw).store (self + 32#256) 32#256).store
      (self + 64#256) dw).store (self + 96#256) 32#256).store (self + 96#256) 28#256) = free m ∧
    ∀ i, ¬(self.toNat + 32 ≤ i ∧ i < self.toNat + 128) →
      ¬((m.load self).toNat + 32 ≤ i ∧ i < (m.load self).toNat + 64) →
      (((((m.store (m.load self + 32#256) dw).store (self + 32#256) 32#256).store
        (self + 64#256) dw).store (self + 96#256) 32#256).store (self + 96#256) 28#256).byte i =
        m.byte i := by
  obtain ⟨h1, h2, h3⟩ := flush_final (dw := dw) hlo hhi hb hbf hcap hd htop
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have a96 : (self + 96#256).toNat = self.toNat + 96 := toNat_addLit (by omega)
  obtain ⟨k1, k2⟩ := h1.setLeft 28#256
  refine ⟨k1, k2.trans h2, fun i hs hb' => ?_⟩
  rw [Machine.byte_store_ne _ _ (by omega)]
  exact h3 i hs hb'

/-- `draw_flush` with the buffer named. -/
theorem draw_flush' {m : Machine} {self b dw : Word} (hb0 : m.load self = b)
    (hlo : 128 ≤ self.toNat) (hhi : self.toNat + 128 ≤ free m) (hb : 128 ≤ b.toNat)
    (hbf : b.toNat + 32 + (m.load b).toNat ≤ free m) (hcap : 32 ≤ (m.load b).toNat)
    (hd : b.toNat + 32 + (m.load b).toNat ≤ self.toNat ∨ self.toNat + 128 ≤ b.toNat)
    (htop : b.toNat + 64 ≤ 2 ^ 32) :
    Chal (((((m.store (b + 32#256) dw).store (self + 32#256) 32#256).store
      (self + 64#256) dw).store (self + 96#256) 32#256).store (self + 96#256) 28#256) self
      (bytesOfWord dw) dw 28#256 ∧
    free (((((m.store (b + 32#256) dw).store (self + 32#256) 32#256).store
      (self + 64#256) dw).store (self + 96#256) 32#256).store (self + 96#256) 28#256) = free m ∧
    ∀ i, ¬(self.toNat + 32 ≤ i ∧ i < self.toNat + 128) →
      ¬(b.toNat + 32 ≤ i ∧ i < b.toNat + 64) →
      (((((m.store (b + 32#256) dw).store (self + 32#256) 32#256).store
        (self + 64#256) dw).store (self + 96#256) 32#256).store (self + 96#256) 28#256).byte i =
        m.byte i := by
  subst hb0
  exact draw_flush hlo hhi hb hbf hcap hd htop

/-- A buffer of 64 bytes taken at the free memory pointer. -/
theorem flush_alloc {m : Machine} {self : Word} (zs : List UInt8) (hlo : 128 ≤ self.toNat)
    (hhi : self.toNat + 128 ≤ free m)
    (hB : (m.load 64#256).toNat ≤ (m.load 64#256 + 96#256).toNat) :
    ∃ m0, m0 = (((m.store (64#256) (m.load 64#256 + 96#256)).store (m.load 64#256) 64#256).write
        (m.load 64#256 + 32#256).toNat zs).store self (m.load 64#256) ∧
      m0.load self = m.load 64#256 ∧ m0.load (m.load 64#256) = 64#256 ∧
      free m0 = free m + 96 ∧ (m.load 64#256 + 32#256).toNat = free m + 32 ∧
      ∀ i, i < free m → ¬(self.toNat ≤ i ∧ i < self.toNat + 32) → ¬(64 ≤ i ∧ i < 96) →
        m0.byte i = m.byte i := by
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hF := (m.load 64#256).isLt
  have c64 := c64
  have e96 : (m.load 64#256 + 96#256).toNat = (m.load 64#256).toNat + 96 := by
    have := BitVec.toNat_add (m.load 64#256) 96#256
    have c96 : (96#256 : Word).toNat = 96 := rfl
    omega
  have e32 : (m.load 64#256 + 32#256).toNat = (m.load 64#256).toNat + 32 :=
    toNat_addLit (by omega)
  rw [hfm] at hhi ⊢
  generalize m.load 64#256 = nb at *
  refine ⟨_, rfl, Machine.load_store _ _ _, ?_, ?_, e32, fun i hi hs hf => ?_⟩
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_write_ne _ _ (by omega),
      Machine.load_store]
  · show (((((m.store (64#256) (nb + 96#256)).store nb 64#256).write (nb + 32#256).toNat
      zs).store self nb).load 64#256).toNat = _
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_write_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store, e96]
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_write_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-! The three ways of `sampleUint32`, by the memory and the value the code leaves: so that the
copies of it the compiler inlined are read by the same lemmas. -/

/-- Bytes of the digest are left. -/
theorem branch_keep {self : Word} {input : List UInt8} {out idx : Word}
    (hc : Chal m self input out idx) :
    Drawn m (m.store (self + 96#256) (m.load (self + 96#256) + ~~~3#256)) self input out (idx - 4#256) ∧
    ((m.store (self + 96#256) (m.load (self + 96#256) + ~~~3#256)).load (self + 64#256) >>> ((32#256 - m.load (self + 96#256)) <<< 3 &&& 2040#256).toNat &&& 4294967295#256) = drawW out idx := by
  rw [hc.left, add_neg4]
  have hD := draw_keep hc (idx - 4#256)
  exact ⟨hD, by rw [hD.chal.block]; rfl⟩

/-- None is left, and the buffer holds a digest. -/
theorem branch_flush {self : Word} {input : List UInt8} {out idx : Word}
    (hc : Chal m self input out idx) (hc32 : ¬m.load (m.load self) < 32#256)
    (t1 : tooFar (m.load self + 32#256) 32 = false) :
    Drawn m ((((((m).store (m.load self + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).store (self + 96#256) ((((((m).store (m.load self + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).load (self + 96#256) + ~~~3#256)) self (Terminal.keccak256 input) (wordOfBytes (Terminal.keccak256 input)) 28#256 ∧
    (((((((m).store (m.load self + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).store (self + 96#256) ((((((m).store (m.load self + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).load (self + 96#256) + ~~~3#256)).load (self + 64#256) >>> ((32#256 - (((((m).store (m.load self + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).load (self + 96#256)) <<< 3 &&& 2040#256).toNat &&& 4294967295#256) = drawW (wordOfBytes (Terminal.keccak256 input)) 32#256 := by
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have htop := hc.top
  have hcap := hc.cap
  have hbuf := hc.buf
  have b32 : (m.load self + 32#256).toNat = (m.load self).toNat + 32 := toNat_addLit (by omega)
  have c32 : (32#256 : Word).toNat = 32 := rfl
  rw [BitVec.lt_def, Nat.not_lt] at hc32
  have t1' := tooFar32 t1
  rw [b32, hc.len, hc.bytes, Machine.load_store,
    show (32#256 : Word) + ~~~3#256 = 28#256 from rfl]
  obtain ⟨hC, hf, hk⟩ := draw_flush (m := m) (self := self)
    (dw := wordOfBytes (Terminal.keccak256 input)) hlo hhi (by omega) (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨?_, by rw [hC.block]; rfl⟩
  rw [bytesOfWord_wordOfBytes (keccak256_length input)] at hC
  refine ⟨hC, by omega, fun i _ hs _ hb => hk i (by omega) fun hb' => hb ?_,
    fun i hi => Or.inl (moved_of_kept (fun j hj => hk j (by omega) (by omega)) i hi)⟩
  exact ⟨by omega, by omega⟩

/-- None is left, and the buffer is too small for a digest: a new one. -/
theorem branch_alloc {self : Word} {input : List UInt8} {out idx : Word} (zs : List UInt8)
    (hc : Chal m self input out idx)
    (hB : (m.load 64#256).toNat ≤
      (m.load 64#256 + 96#256).toNat)
    (t1 : tooFar (m.load 64#256 + 32#256) 32 = false) :
    Drawn m ((((((((((m.store (64#256) (m.load 64#256 + 96#256)).store (m.load 64#256) 64#256).write (m.load 64#256 + 32#256).toNat zs).store self (m.load 64#256))).store (m.load 64#256 + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).store (self + 96#256) ((((((((((m.store (64#256) (m.load 64#256 + 96#256)).store (m.load 64#256) 64#256).write (m.load 64#256 + 32#256).toNat zs).store self (m.load 64#256))).store (m.load 64#256 + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).load (self + 96#256) + ~~~3#256)) self (Terminal.keccak256 input) (wordOfBytes (Terminal.keccak256 input)) 28#256 ∧
    (((((((((((m.store (64#256) (m.load 64#256 + 96#256)).store (m.load 64#256) 64#256).write (m.load 64#256 + 32#256).toNat zs).store self (m.load 64#256))).store (m.load 64#256 + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).store (self + 96#256) ((((((((((m.store (64#256) (m.load 64#256 + 96#256)).store (m.load 64#256) 64#256).write (m.load 64#256 + 32#256).toNat zs).store self (m.load 64#256))).store (m.load 64#256 + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).load (self + 96#256) + ~~~3#256)).load (self + 64#256) >>> ((32#256 - (((((((((m.store (64#256) (m.load 64#256 + 96#256)).store (m.load 64#256) 64#256).write (m.load 64#256 + 32#256).toNat zs).store self (m.load 64#256))).store (m.load 64#256 + 32#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 32#256) 32#256).store (self + 64#256) (wordOfBytes (Terminal.keccak256 (readBytes m.memory (m.load self + 32#256).toNat (m.load (self + 32#256)).toNat)))).store (self + 96#256) 32#256).load (self + 96#256)) <<< 3 &&& 2040#256).toNat &&& 4294967295#256) = drawW (wordOfBytes (Terminal.keccak256 input)) 32#256 := by
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have htop := hc.top
  have hcap := hc.cap
  have hbuf := hc.buf
  have b32 : (m.load self + 32#256).toNat = (m.load self).toNat + 32 := toNat_addLit (by omega)
  have c32 : (32#256 : Word).toNat = 32 := rfl
  have t1' := tooFar32 t1
  obtain ⟨m0, e0, f1, f2, f3, f4, f5⟩ := flush_alloc zs hlo hhi hB
  have hfm : free m = (m.load 64#256).toNat := rfl
  rw [← e0, b32, hc.len, hc.bytes, Machine.load_store,
    show (32#256 : Word) + ~~~3#256 = 28#256 from rfl]
  obtain ⟨hC, hf, hk⟩ := draw_flush' (m := m0) (self := self)
    (dw := wordOfBytes (Terminal.keccak256 input)) f1 hlo (by omega) (by omega)
    (by rw [f2]; have := c64; omega) (by rw [f2]; exact (by decide : 32 ≤ 64))
    (Or.inr (by omega)) (by omega)
  refine ⟨?_, by rw [hC.block]; rfl⟩
  rw [bytesOfWord_wordOfBytes (keccak256_length input)] at hC
  refine ⟨hC, by omega, fun i hi hs h64 _ => ?_, fun i hi => Or.inr ?_⟩
  · rw [hk i (by omega) (by omega)]
    exact f5 i hi (by omega) h64
  · have h0 := hi.1
    rw [load_kept (m := m0) (q := self) fun j j1 j2 => hk j (by omega) (by omega), f1] at h0
    omega

/-- The low bits selected from a draw. -/
def lowBits (x bits : Word) : Word :=
  x &&& (1#256 <<< bits.toNat + ~~~0#256) &&& 4294967295#256

theorem drawW_mask (out idx bits : Word) :
    out >>> ((32#256 - idx) <<< 3 &&& 2040#256).toNat &&&
        (1#256 <<< bits.toNat + ~~~0#256) &&& 4294967295#256 =
      lowBits (drawW out idx) bits := by
  unfold lowBits drawW
  rw [BitVec.and_assoc, BitVec.and_assoc, BitVec.and_assoc,
    BitVec.and_comm 4294967295#256, BitVec.and_assoc, BitVec.and_self]

/-- Local 8 counts remaining bytes before the draw and local 9 contains the digest. The
optimizer fuses the final 32-bit truncation with the caller's mask in local 2. -/
def sampleUint32Block (R : Array UInt8 → Prop) (env : Env) (self bits : Word) (m : Machine)
    (Q : Word → List Word → Machine → Prop) : Prop :=
  SExecs R env (fun_sampleBitsUnchecked.body.drop 1) [self, bits, 0, 0, 0, 0, 0, 0, 0, 0] m
    fun _ l m' => Q (drawW (l.getD 9 0) (l.getD 8 0)) [l.getD 2 0] m'

/-- The fused block retains enough information to recover both the whole draw
and the masked value returned to the caller. -/
theorem sampleUint32Block_spec (henv : env.self.funs = funs) {self bits : Word} {input : List UInt8}
    {out idx : Word} {Q : Word → List Word → Machine → Prop} (hc : Chal m self input out idx)
    (hkeep : idx ≠ 0 → ∀ m', Drawn m m' self input out (idx - 4#256) →
      Q (drawW out idx) [lowBits (drawW out idx) bits] m')
    (hnew : idx = 0 → ∀ m', Drawn m m' self (Terminal.keccak256 input)
        (wordOfBytes (Terminal.keccak256 input)) 28#256 →
      Q (drawW (wordOfBytes (Terminal.keccak256 input)) 32#256)
        [lowBits (drawW (wordOfBytes (Terminal.keccak256 input)) 32#256) bits] m') :
    sampleUint32Block R env self bits m Q := by
  simp only [sampleUint32Block, fun_sampleBitsUnchecked, List.drop_succ_cons, List.drop_zero]
  yul_run using henv
  · yul_vars
    subst_vars
    refine finalize_allocation_44528_spec fun hfp _ => ?_
    have hB : (m.load 64#256).toNat ≤ (m.load 64#256 + 96#256).toNat := by omega
    yul_run using henv
    yul_vars
    subst_vars
    have hz : Evm.bool (decide (m.load (self + 96#256) = 0)) ≠ 0 := by
      with_reducible assumption
    have t1 : tooFar (m.load 64#256 + 32#256) 32 = false := by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, hc.left] at hz
    generalize readBytes env.calldata _ _ = zs
    obtain ⟨hD, hv⟩ := branch_alloc zs hc hB t1
    rw [drawW_mask, drawW, hv]
    exact hnew hz _ hD
  · yul_vars
    subst_vars
    have hz : Evm.bool (decide (m.load (self + 96#256) = 0)) ≠ 0 := by
      with_reducible assumption
    have hc32 : Evm.bool (decide (m.load (m.load self) < 32#256)) = 0 := by
      with_reducible assumption
    have t1 : tooFar (m.load self + 32#256) 32 = false := by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, hc.left] at hz
    rw [bool_eq_zero, decide_eq_false_iff_not] at hc32
    obtain ⟨hD, hv⟩ := branch_flush hc hc32 t1
    rw [drawW_mask, drawW, hv]
    exact hnew hz _ hD
  · yul_vars
    subst_vars
    have hz : Evm.bool (decide (m.load (self + 96#256) = 0)) = 0 := by with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, hc.left] at hz
    obtain ⟨hD, hv⟩ := branch_keep hc
    rw [drawW_mask, drawW, hv]
    exact hkeep hz _ hD

/-- A zero-bit request returns before the fused draw block. -/
theorem sampleUint32Block.call {self bits : Word} {Q : List Word → Machine → Prop}
    (h0 : bits = 0 → Q [0#256] m)
    (h : bits ≠ 0 → sampleUint32Block R env self bits m (fun _ rs m' => Q rs m')) :
    SCall R env fun_sampleBitsUnchecked [self, bits] m Q := by
  refine SCall.intro ?_
  simp only [fun_sampleBitsUnchecked, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  refine SExecs.ite ?_
  refine SEval1.pure1 (fun _ => rfl) (SEval1.var ⟨fun h0' => ?_, fun hne => ?_⟩)
  · yul_run
    yul_vars
    subst_vars
    rw [bool_ne_zero, decide_eq_true_iff] at h0'
    exact h0 h0'
  · refine SExecs.nil ?_
    yul_end
    yul_vars
    rw [bool_eq_zero, decide_eq_false_iff_not] at hne
    exact h hne

theorem lowBits_draw32 (out idx : Word) :
    lowBits (drawW out idx) 32#256 = drawW out idx := by
  rw [lowBits, show 1#256 <<< (32#256).toNat + ~~~0#256 = 4294967295#256 by decide,
    drawW, BitVec.and_assoc, BitVec.and_self, BitVec.and_assoc, BitVec.and_self]

/-- With the full mask the deployed function returns the four-byte draw itself.
The memory effects include both digest refresh and existing-buffer paths. -/
theorem fun_sampleBitsUnchecked_u32_spec (henv : env.self.funs = funs) {self : Word} {input : List UInt8}
    {out idx : Word} {Q : List Word → Machine → Prop} (hc : Chal m self input out idx)
    (hkeep : idx ≠ 0 → ∀ m', Drawn m m' self input out (idx - 4#256) → Q [drawW out idx] m')
    (hnew : idx = 0 → ∀ m', Drawn m m' self (Terminal.keccak256 input)
        (wordOfBytes (Terminal.keccak256 input)) 28#256 →
      Q [drawW (wordOfBytes (Terminal.keccak256 input)) 32#256] m') :
    SCall R env fun_sampleBitsUnchecked [self, 32#256] m Q := by
  refine sampleUint32Block.call (fun hz => False.elim (by contradiction)) ?_
  intro _
  refine sampleUint32Block_spec henv hc ?_ ?_
  · simp only [lowBits_draw32]
    exact hkeep
  · simp only [lowBits_draw32]
    exact hnew

end ZkEvm
