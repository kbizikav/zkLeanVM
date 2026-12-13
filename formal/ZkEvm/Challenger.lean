module

public import ZkEvm.Field
public import ZkLeanVM.Evm.Memory

@[expose] public section

/-!
# The contracts' transcript, in the memory

The transcript's state is four words at a pointer: the buffer of the bytes absorbed, their
number, the digest being read, the number of its bytes left. `Chal` says what the memory holds
when the state is of given bytes and digest: where the state and its buffer lie (below the free
memory pointer, apart from each other, the buffer possibly the empty one at the zero slot) and
that the buffer holds the bytes. Here: `_ensureCapacity` moves the buffer to a larger one when
it must, and leaves the state as it is read and the rest of the memory (`fun_ensureCapacity_spec`).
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
theorem round32 {n : Word} (h : n.toNat ≤ 2 ^ 41) :
    ((n + 63#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = (n.toNat + 63) / 32 * 32 := by
  have e : ((n + 63#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = (n + 63#256).toNat &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904 := by
    rw [BitVec.toNat_and]; rfl
  rw [e, toNat_addLit (by omega), and_split 5, show 115792089237316195423570985008687907853269984665640564039457584007913129639904 % 2 ^ 5 = 0 from by norm_num,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639904 / 2 ^ 5 = 2 ^ 251 - 1 from by norm_num, Nat.and_zero,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- What a call that may have moved the buffer leaves: the state, and the memory below the free
pointer but for the state's pointer to the buffer and the free pointer itself. -/
structure Grown (m m' : Machine) (st minCap : Word) (input : List UInt8) (out idx : Word) :
    Prop where
  chal : Chal m' st input out idx
  cap : minCap.toNat ≤ (m'.load (m'.load st)).toNat
  free : free m ≤ free m'
  kept : ∀ i, i < ZkEvm.free m → ¬(st.toNat ≤ i ∧ i < st.toNat + 32) → ¬(64 ≤ i ∧ i < 96) →
    m'.byte i = m.byte i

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
  refine ⟨⟨hlo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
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

theorem ensure_tail {self minCap buf cap x4 x5 nc0 : Word} {input : List UInt8} {out idx : Word}
    {Q : List Word → Machine → Prop}
    (hc : Chal m self input out idx) (hbuf : buf = m.load self) (hcap : cap = m.load buf)
    (hlt : cap < minCap) (h0 : nc0 = cap ∨ nc0 = 64#256)
    (h : ∀ m', (minCap.toNat ≤ 2 ^ 40 → Grown m m' self minCap input out idx) → Q [] m') :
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
                    Expr.lit 115792089237316195423570985008687907853269984665640564039457584007913129639904]]]),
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
    (minCap.toNat ≤ 2 ^ 40 → nc.toNat ≤ 2 ^ 41)) ⟨rfl, nc0, rfl, ?_⟩ ?_
  · intro hm
    rcases h0 with rfl | rfl
    · omega
    · decide
  rintro l m_ ⟨rfl, nc, rfl, hn⟩
  yul_run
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
theorem fun_ensureCapacity_spec {self minCap : Word} {input : List UInt8} {out idx : Word}
    {Q : List Word → Machine → Prop} (hc : Chal m self input out idx)
    (h : ∀ m', (minCap.toNat ≤ 2 ^ 40 → Grown m m' self minCap input out idx) → Q [] m') :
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
    exact h m fun _ => ⟨hc, hz, Nat.le_refl _, fun _ _ _ _ => rfl⟩
  · rename_i hz _
    simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
    exact ensure_tail hc rfl rfl hz (Or.inl rfl) h
  · rename_i hz _
    simp only [bool_eq_zero, decide_eq_false_iff_not, not_not] at hz
    exact ensure_tail hc rfl rfl hz (Or.inr rfl) h

end ZkEvm
