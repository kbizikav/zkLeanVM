module

public import ZkEvm.Sampling
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Arrays in the contracts' memory

A `uint256[]` is a word of length and the elements after it (`Arr`).
`allocate_and_zero_memory_array` takes one of zeros at the free memory pointer
(`allocate_zero_spec`, `Fresh`): it copies the zeros from past the calldata's end, and so the
calldata is assumed shorter than `2^256` bytes.

The transcript's state is read the same from a memory written elsewhere (`KRel.frame`): where
nothing is yet allocated (`KRel.above`, `Fresh.held`) and in a word the caller holds
(`Held.store`). With these `sampleMany` is the Lean verifier's draws, `5 n` elements one after
the other, in a new array of `n` extension elements (`fun_sampleMany_spec`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-! ## Arrays allocated and indexed -/

theorem arrayDataBytes_toNat {n : Word} (hn : n.toNat < 2 ^ 64) :
    (n <<< 5).toNat = 32 * n.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- The bytes of a `uint256[]` of `n` words, `n` below `2^64`. -/
theorem array_allocation_size_spec {n : Word} {Q : List Word → Machine → Prop}
    (h : n.toNat < 2 ^ 64 → Q [n <<< 5 + 32#256] m) :
    SCall R env array_allocation_size_array_struct_Round_dyn [n] m Q := by
  refine SCall.intro ?_
  simp only [array_allocation_size_array_struct_Round_dyn, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hz
  exact h (Nat.lt_succ_of_le hz)

/-- The place of a dynamic array's element, its index below the length. -/
theorem index_dyn_spec {p i : Word} {Q : List Word → Machine → Prop}
    (h : i.toNat < (m.load p).toNat → Q [p + i <<< 5 + 32#256] m) :
    SCall R env memory_array_index_access_struct_Statement_dyn [p, i] m Q := by
  refine SCall.intro ?_
  simp only [memory_array_index_access_struct_Statement_dyn, Nat.reduceSub, List.reduceReplicate,
    List.cons_append, List.nil_append]
  yul_run
  yul_vars
  subst_vars
  rename_i hz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at hz
  exact h hz

/-- No byte is past the calldata's end. -/
theorem byteAt_ge {a : Array UInt8} {k : ℕ} (h : a.size ≤ k) : byteAt a k = 0 := by
  simp [byteAt, Array.getD, Nat.not_lt.mpr h]

/-- A word of zero bytes is zero. -/
theorem load_zero {m : Machine} {q : Word} (h : ∀ i, i < 32 → m.byte (q.toNat + i) = 0) :
    m.load q = 0#256 := by
  have e : readBytes m.memory q.toNat 32 = (List.range 32).map fun _ => (0 : UInt8) :=
    List.map_congr_left fun i hi => h i (List.mem_range.mp hi)
  rw [Machine.load, e]
  rfl

/-- A size rounded up to whole words. -/
theorem round31 {n : Word} (h : n.toNat ≤ 2 ^ 80) :
    ((n + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = (n.toNat + 31) / 32 * 32 := by
  have e : ((n + 31#256) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = (n + 31#256).toNat &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904 := by
    rw [BitVec.toNat_and]; rfl
  rw [e, toNat_addLit (by omega), and_split 5, show 115792089237316195423570985008687907853269984665640564039457584007913129639904 % 2 ^ 5 = 0 from by norm_num,
    show 115792089237316195423570985008687907853269984665640564039457584007913129639904 / 2 ^ 5 = 2 ^ 251 - 1 from by norm_num, Nat.and_zero,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A new array of zeros at the old free pointer: what its allocation leaves. -/
structure Fresh (m m' : Machine) (n : Word) : Prop where
  len : m'.load (m.load 64#256) = n
  zero : ∀ i, free m + 32 ≤ i → i < free m + 32 + 32 * n.toNat → m'.byte i = 0
  free : free m' = free m + 32 + 32 * n.toNat
  kept : ∀ i, i < ZkEvm.free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i

/-- The memory `allocate_and_zero_memory_array` leaves holds a new array of zeros. -/
private theorem allocation_sizes {n : Word} (hn : n.toNat < 2 ^ 64) :
    (n <<< 5 + 32#256).toNat = 32 * n.toNat + 32 ∧
    (n <<< 5 + 32#256 + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = 32 * n.toNat := by
  have hsz : (n <<< 5 + 32#256).toNat = 32 * n.toNat + 32 := by
    have e : (n <<< 5).toNat = 32 * n.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [toNat_addLit (by omega), e]
  have hz : (n <<< 5 + 32#256 + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = 32 * n.toNat := by
    have e := BitVec.toNat_add (n <<< 5 + 32#256) 115792089237316195423570985008687907853269984665640564039457584007913129639904#256
    rw [hsz, show (115792089237316195423570985008687907853269984665640564039457584007913129639904#256 : Word).toNat = 2 ^ 256 - 32 from rfl] at e
    omega
  exact ⟨hsz, hz⟩

theorem alloc_fresh {m : Machine} {n : Word} {cd : Array UInt8} (hcd : cd.size < 2 ^ 256)
    (hf : 128 ≤ free m) (hn : n.toNat < 2 ^ 64)
    (hA : (m.load 64#256 + (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat < 2 ^ 64)
    (hB : (m.load 64#256).toNat ≤ (m.load 64#256 + (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat) :
    Fresh m (((m.store (64#256) (m.load 64#256 + (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256))).store (m.load 64#256) n).write (m.load 64#256 + 32#256).toNat (readBytes cd (BitVec.ofNat 256 cd.size).toNat (n <<< 5 + 32#256 + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat)) n ∧
    free m + 32 + 32 * n.toNat < 2 ^ 64 := by
  have hfm : free m = (m.load 64#256).toNat := rfl
  have c64 := c64
  rw [hfm] at hf
  obtain ⟨hsz, hz⟩ := allocation_sizes hn
  have hr : (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = 32 * n.toNat + 32 := by
    rw [round31 (by omega), hsz]; omega
  have hnf : (m.load 64#256 + (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat = (m.load 64#256).toNat + 32 * n.toNat + 32 := by
    have e := BitVec.toNat_add (m.load 64#256) (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)
    rw [hr] at e
    omega
  have e32 : (m.load 64#256 + 32#256).toNat = (m.load 64#256).toNat + 32 :=
    toNat_addLit (by omega)
  rw [hz]
  generalize (m.load 64#256 + (n <<< 5 + 32#256 + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256)) = nf at *
  refine ⟨⟨?_, fun i h1 h2 => ?_, ?_, fun i hi hf' => ?_⟩, by omega⟩
  · rw [Machine.load_write_ne _ _ (Or.inl (by omega)), Machine.load_store]
  · rw [hfm] at h1 h2
    rw [Machine.byte_write, ite_eq_left ⟨by omega, by rw [readBytes_length]; omega⟩,
      getD_readBytes]
    split
    · exact byteAt_ge (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcd]; omega)
    · rfl
  · show ((((m.store (64#256) nf).store (m.load 64#256) n).write (m.load 64#256 + 32#256).toNat
      (readBytes cd (BitVec.ofNat 256 cd.size).toNat (32 * n.toNat))).load 64#256).toNat = _
    rw [Machine.load_write_ne _ _ (Or.inl (by omega)), Machine.load_store_ne _ _ (by omega),
      Machine.load_store, hnf, hfm]
    omega
  · rw [hfm] at hi
    rw [Machine.byte_write_ne _ _ (Or.inl (by omega)), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]

/-- An array of `n` zeros, taken at the free memory pointer. -/
theorem allocate_zero_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {n : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Fresh m m' n → free m' < 2 ^ 64 → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_array_array_uint256_dyn [n] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_array_array_uint256_dyn, Nat.reduceSub,
    List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine array_allocation_size_spec fun hn => ?_
  intro w hw
  subst hw
  yul_run using henv
  yul_vars
  refine finalize_allocation_spec fun hA hB => ?_
  replace hA : _ < 2 ^ 64 := Nat.lt_succ_of_le hA
  yul_run using henv
  yul_vars
  refine array_allocation_size_spec fun _ => ?_
  yul_run using henv
  yul_vars
  rename_i p hp q tp hq _ tz
  subst hq
  subst hp
  obtain ⟨hF, hlt⟩ := alloc_fresh hcd hf hn hA hB
  exact h _ hF (lt_of_eq_of_lt hF.free hlt)

/-- An array of `n` zeros, taken at the free memory pointer. -/
theorem allocate_zero_b_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {n : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Fresh m m' n → free m' < 2 ^ 64 → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_array_array_uint256_dyn_b [n] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_array_array_uint256_dyn_b, Nat.reduceSub,
    List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine array_allocation_size_spec fun hn => ?_
  refine allocate_memory_spec fun hA hB => ?_
  replace hA : _ < 2 ^ 64 := Nat.lt_succ_of_le hA
  yul_run using henv
  yul_vars
  refine array_allocation_size_spec fun _ => ?_
  yul_run using henv
  yul_vars
  rename_i p hp q tp hq _ tz
  subst hq
  subst hp
  obtain ⟨hF, hlt⟩ := alloc_fresh hcd hf hn hA hB
  exact h _ hF (lt_of_eq_of_lt hF.free hlt)

/-- An array of `n` zeros, taken at the free memory pointer. -/
theorem allocate_zero_d_limit (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {n : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Fresh m m' n → free m' ≤ 2 ^ 32 → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_array_array_uint256_dyn_d [n] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_array_array_uint256_dyn_d, Nat.reduceSub,
    List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  refine array_allocation_size_spec fun hn => ?_
  intro w hw
  subst hw
  yul_run using henv
  yul_vars
  refine finalize_allocation_b_spec fun hA hB => ?_
  replace hA : _ < 2 ^ 64 := Nat.lt_succ_of_le hA
  yul_run using henv
  yul_vars
  refine array_allocation_size_spec fun _ => ?_
  yul_run using henv
  yul_vars
  rename_i p hp q tp hq _ tz
  subst hq
  subst hp
  obtain ⟨hF, hlt⟩ := alloc_fresh hcd hf hn hA hB
  refine h _ hF ?_
  refine le_of_eq_of_le hF.free ?_
  have orig : (m.load 64#256).toNat = free m := rfl
  rw [tooFar_iff, toNat_addLit (by omega),
    show ~~~31#256 = 115792089237316195423570985008687907853269984665640564039457584007913129639904#256 by decide, (allocation_sizes hn).2] at tz
  omega

theorem allocate_zero_d_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {n : Word} {Q : List Word → Machine → Prop}
    (h : ∀ m', Fresh m m' n → free m' < 2 ^ 64 → Q [m.load 64#256] m') :
    SCall R env allocate_and_zero_memory_array_array_uint256_dyn_d [n] m Q := by
  exact allocate_zero_d_limit henv hcd hf fun M fresh lim => h M fresh (by omega)

/-! ## The transcript's state under writes elsewhere -/

/-- The buffer is below the free memory pointer. -/
theorem Chal.inBuf_lt {st : Word} {input : List UInt8} {out idx : Word}
    (hc : Chal m st input out idx) {i : Nat} (hi : inBuf m st i) : i < free m := by
  have hlo := hc.lo
  have hhi := hc.hi
  obtain ⟨h1, h2⟩ := hi
  rcases hc.buf with ⟨a, b⟩ | ⟨a, b, c⟩ <;> omega

/-- The buffer is not below the scratch space's end. -/
theorem Chal.inBuf_ge {st : Word} {input : List UInt8} {out idx : Word}
    (hc : Chal m st input out idx) {i : Nat} (hi : inBuf m st i) : 96 ≤ i := by
  obtain ⟨h1, h2⟩ := hi
  rcases hc.buf with ⟨a, b⟩ | ⟨a, b, c⟩ <;> omega

/-- The state read from a memory that has its bytes and its buffer's. -/
theorem KRel.frame {m' : Machine} {ch : Word} {s : KState} (hr : KRel m ch s)
    (hk : ∀ i, (ch.toNat ≤ i ∧ i < ch.toNat + 128) ∨ inBuf m ch i → m'.byte i = m.byte i)
    (hf : free m ≤ free m') : KRel m' ch s ∧ ∀ i, inBuf m' ch i ↔ inBuf m ch i := by
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have a64 : (ch + 64#256).toNat = ch.toNat + 64 := toNat_addLit (by omega)
  have a96 : (ch + 96#256).toNat = ch.toNat + 96 := toNat_addLit (by omega)
  have e0 : m'.load ch = m.load ch := load_kept fun i h1 h2 => hk i (Or.inl ⟨h1, by omega⟩)
  have e1 : m'.load (m.load ch) = m.load (m.load ch) :=
    load_kept fun i h1 h2 => hk i (Or.inr ⟨h1, by omega⟩)
  refine ⟨⟨Chal.update hc (fun i h => hk i (h.imp (fun a => ⟨a.1, by omega⟩) id)) ?_ ?_ hf,
    hr.rem4, hr.rem32, hr.out32⟩, fun i => by rw [inBuf, inBuf, e0, e1]⟩
  · rw [load_kept fun i h1 h2 => hk i (Or.inl ⟨by omega, by omega⟩)]
    exact hc.block
  · rw [load_kept fun i h1 h2 => hk i (Or.inl ⟨by omega, by omega⟩)]
    exact hc.left

/-- A memory changed only in the free memory pointer, raised, and above where it pointed. -/
theorem KRel.above {m' : Machine} {ch : Word} {s : KState} (hr : KRel m ch s)
    (hk : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i)
    (hf : free m ≤ free m') :
    KRel m' ch s ∧ Step m m' ch ∧ ∀ i, inBuf m' ch i → i < free m := by
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  obtain ⟨hK, hI⟩ := hr.frame (m' := m') (fun i hi => hk i
    (hi.elim (fun a => by omega) hc.inBuf_lt)
    (hi.elim (fun a => by omega) fun a => by have := hc.inBuf_ge a; omega)) hf
  exact ⟨hK, ⟨hf, fun i hi _ hp _ => hk i hi hp, fun i hi => Or.inl ((hI i).mp hi)⟩,
    fun i hi => hc.inBuf_lt ((hI i).mp hi)⟩

/-- A word held is written: the state is as it was, and so are the free memory pointer and the
buffer's place. -/
theorem KRel.store_held {ch q : Word} (v : Word) {s : KState} {lo hi : Nat} (hr : KRel m ch s)
    (hh : Held m ch lo hi) (hq : lo ≤ q.toNat) (hq' : q.toNat + 32 ≤ hi) :
    KRel (m.store q v) ch s ∧ free (m.store q v) = free m ∧
      ∀ i, inBuf (m.store q v) ch i ↔ inBuf m ch i := by
  have hne : ∀ i, (ch.toNat ≤ i ∧ i < ch.toNat + 128) ∨ (64 ≤ i ∧ i < 96) ∨ inBuf m ch i →
      (m.store q v).byte i = m.byte i := fun i hi => by
    refine Machine.byte_store_ne _ _ ?_
    by_contra hin
    obtain ⟨a, b, c⟩ := hh.2 i (by omega) (by omega)
    tauto
  have c64 := c64
  have hfree : free (m.store q v) = free m :=
    congrArg BitVec.toNat (load_kept (q := 64#256) fun i h1 h2 =>
      hne i (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  obtain ⟨hK, hI⟩ := hr.frame (m' := m.store q v)
    (fun i hi => hne i (hi.elim Or.inl fun a => Or.inr (Or.inr a))) (le_of_eq hfree.symm)
  exact ⟨hK, hfree, hI⟩

/-- What is held is held in a memory with the same free memory pointer and buffer. -/
theorem Held.same {m' : Machine} {ch : Word} {lo hi : Nat} (hh : Held m ch lo hi)
    (hf : free m' = free m) (hI : ∀ i, inBuf m' ch i ↔ inBuf m ch i) : Held m' ch lo hi :=
  ⟨hh.1.trans (le_of_eq hf.symm), fun i h1 h2 =>
    ⟨(hh.2 i h1 h2).1, (hh.2 i h1 h2).2.1, fun hb => (hh.2 i h1 h2).2.2 ((hI i).mp hb)⟩⟩

/-- A word held above what a run of the transcript's functions started with is written: the
state is as it was, and so is what is held. -/
theorem Held.store {m0 : Machine} {ch q v : Word} {s : KState} {lo hi : Nat} (hr : KRel m ch s)
    (hh : Held m ch lo hi) (hq : lo ≤ q.toNat) (hq' : q.toNat + 32 ≤ hi) (hs : Step m0 m ch)
    (h0 : free m0 ≤ lo) :
    KRel (m.store q v) ch s ∧ Held (m.store q v) ch lo hi ∧ Step m0 (m.store q v) ch := by
  obtain ⟨hK, hfree, hI⟩ := hr.store_held v hh hq hq'
  refine ⟨hK, hh.same hfree hI, hs.free.trans (le_of_eq hfree.symm), fun i hi a b c => ?_,
    fun i hi => hs.moved i ((hI i).mp hi)⟩
  rw [Machine.byte_store_ne _ _ (Or.inl (by omega))]
  exact hs.kept i hi a b c

/-- The new array is held, and the transcript's state is as it was. -/
theorem Fresh.held {m' : Machine} {ch n : Word} {s : KState} (hr : KRel m ch s)
    (hF : Fresh m m' n) :
    KRel m' ch s ∧ Step m m' ch ∧
      Held m' ch (ZkEvm.free m) (ZkEvm.free m + 32 + 32 * n.toNat) := by
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  obtain ⟨hK, hS, hI⟩ := hr.above hF.kept (by rw [hF.free]; omega)
  exact ⟨hK, hS, le_of_eq hF.free.symm, fun i h1 h2 => ⟨by omega, by omega, fun hb => by
    have := hI i hb; omega⟩⟩

/-! ## Arrays -/

/-- The words of a `uint256[]` in the memory, after its length. -/
def Elems (m : Machine) (p : Word) (ws : List Word) : Prop :=
  ∀ j, j < ws.length → m.load (p + BitVec.ofNat 256 j <<< 5 + 32#256) = ws.getD j 0

/-- A `uint256[]` in the memory. -/
def Arr (m : Machine) (p : Word) (ws : List Word) : Prop :=
  (m.load p).toNat = ws.length ∧ p.toNat + 32 + 32 * ws.length < 2 ^ 64 ∧ Elems m p ws

/-- Where an element is. -/
theorem elem_toNat {p : Word} {j : Nat} (h : p.toNat + 32 * j + 32 < 2 ^ 64) :
    (p + BitVec.ofNat 256 j <<< 5 + 32#256).toNat = p.toNat + 32 * j + 32 := by
  have e : (BitVec.ofNat 256 j <<< 5).toNat = 32 * j := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have e2 : (p + BitVec.ofNat 256 j <<< 5).toNat = p.toNat + 32 * j := by
    rw [BitVec.toNat_add, e]; omega
  rw [toNat_addLit (by omega), e2]

/-! ## Many extension elements -/

/-- An element's five coefficients. -/
def coeffs (e : EF) : List F := [e.c0, e.c1, e.c2, e.c3, e.c4]

/-- `sampleMany`: a new array of `n` extension elements, each five elements drawn. -/
theorem fun_sampleMany_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {st ch n : Word} {s : KState} {Q : List Word → Machine → Prop} (hch : m.load st = ch)
    (hr : KRel m ch s) (hh : Held m ch st.toNat (st.toNat + 32))
    (h : ∀ m' fuel (es : List EF) s', es.length = n.toNat →
      runK (drawBases fuel (5 * n.toNat)) s = some (es.flatMap coeffs, s') → KRel m' ch s' →
      Step m m' ch → Arr m' (m.load 64#256) (es.map packed) →
      Held m' ch (free m) (free m + 32 + 32 * n.toNat) → Q [m.load 64#256] m') :
    SCall R env fun_sampleMany [st, n] m Q := by
  refine SCall.intro ?_
  simp only [fun_sampleMany, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  have hc := hr.chal
  have hlo := hc.lo
  have hhi := hc.hi
  refine allocate_zero_b_spec henv hcd (by omega) fun m0 hF hF64 => ?_
  obtain ⟨hK0, hS0, hH0⟩ := Fresh.held hr hF
  yul_run using henv
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (fuel : ℕ) (es : List EF) (s1 : KState),
      l = [st, n, m.load 64#256, BitVec.ofNat 256 es.length] ∧ es.length ≤ n.toNat ∧
      runK (drawBases fuel (5 * es.length)) s = some (es.flatMap coeffs, s1) ∧
      KRel m1 (m.load st) s1 ∧ Step m m1 (m.load st) ∧
      Held m1 (m.load st) (free m) (free m + 32 + 32 * n.toNat) ∧
      m1.load (m.load 64#256) = n ∧ Elems m1 (m.load 64#256) (es.map packed)) ?_ ?_
  · exact ⟨0, [], s, rfl, Nat.zero_le _, rfl, hK0, hS0, hH0, hF.len,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  rintro l m1 ⟨fuel, es, s1, rfl, hi, hrun, hr1, hst1, hh1, hn1, hel1⟩
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hFf := hF.free
  have hnlt := n.isLt
  yul_run using henv
  · yul_vars
    have hz : Evm.bool (decide (BitVec.ofNat 256 es.length < n)) = 0 := by
      with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at hz
    have hlen : es.length = n.toNat := by omega
    rw [hlen] at hrun
    refine h m1 fuel es s1 hlen hrun hr1 hst1 ⟨?_, ?_, hel1⟩ hh1
    · rw [hn1, List.length_map, hlen]
    · rw [List.length_map, hlen]; omega
  · yul_vars
    have hlt : Evm.bool (decide (BitVec.ofNat 256 es.length < n)) ≠ 0 := by
      with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at hlt
    rw [Held.load hh hst1]
    refine fun_sampleExt5Packed_b_spec hr1
      fun m2 fuel2 x0 x1 x2 x3 x4 s2 hrun2 hr2 hst2 => ?_
    yul_run
    yul_vars
    rename_i w hw
    subst hw
    obtain ⟨hh2, hb2⟩ := hh1.step hst2
    have hq := elem_toNat (p := m.load 64#256) (j := es.length) (by omega)
    obtain ⟨hK3, hH3, hS3⟩ := Held.store
      (q := m.load 64#256 + BitVec.ofNat 256 es.length <<< 5 + 32#256)
      (v := packed ⟨x0, x1, x2, x3, x4⟩) hr2 hh2 (by omega) (by omega) (hst1.trans hst2)
      (Nat.le_refl _)
    have hrun3 := drawBases_add (drawBases_le (Nat.le_max_left fuel fuel2) _ hrun) 5
      (drawBases_le (Nat.le_max_right fuel fuel2) 5 hrun2)
    refine fun _ => ⟨max fuel fuel2, es ++ [⟨x0, x1, x2, x3, x4⟩], s2,
      by rw [List.length_append, List.length_singleton, BitVec.ofNat_add],
      by rw [List.length_append, List.length_singleton]; exact Nat.succ_le_of_lt hlt, ?_, hK3,
      hS3, hH3, ?_, fun j hj => ?_⟩
    · rw [List.flatMap_append, List.length_append, List.length_singleton]
      exact hrun3
    · refine (Machine.load_store_ne _ _ ?_).trans
        ((load_kept fun j h1 h2 => hb2 j ?_ ?_).trans hn1)
      all_goals omega
    · rw [List.length_map, List.length_append, List.length_singleton] at hj
      have hqj := elem_toNat (p := m.load 64#256) (j := j) (by omega)
      rw [List.map_append]
      by_cases hji : j = es.length
      · rw [hji, Machine.load_store,
          List.getD_append_right (List.map packed es) _ 0 es.length (by rw [List.length_map]),
          List.length_map, Nat.sub_self]
        rfl
      · rw [List.getD_append _ _ _ _ (by rw [List.length_map]; omega),
          ← hel1 j (by rw [List.length_map]; omega)]
        refine (Machine.load_store_ne _ _ ?_).trans (load_kept fun k h1 h2 => hb2 k ?_ ?_)
        all_goals omega

end ZkEvm
