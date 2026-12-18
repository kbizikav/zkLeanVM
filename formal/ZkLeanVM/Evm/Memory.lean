module

public import ZkLeanVM.Evm.Logic

@[expose] public section

/-!
# The memory, byte by byte

What a write changes and what it leaves: the bytes written, and no others. A word stored is the
word read back, and a word read is of the 32 bytes at its place, so that two memories that agree
there give the same word.
-/

namespace ZkLeanVM.Evm

/-- A byte of the memory: zero past its end. -/
def byteAt (a : Array UInt8) (i : Nat) : UInt8 := a.getD i 0

theorem readBytes_length (a : Array UInt8) (p n : Nat) : (readBytes a p n).length = n := by
  simp only [readBytes, List.length_map, List.length_range]

theorem readBytes_add (a : Array UInt8) (p n1 n2 : Nat) :
    readBytes a p (n1 + n2) = readBytes a p n1 ++ readBytes a (p + n1) n2 := by
  simp only [readBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.add_assoc]

theorem readBytes_take (a : Array UInt8) (p : Nat) {k n : Nat} (h : k ≤ n) :
    (readBytes a p n).take k = readBytes a p k := by
  rw [readBytes, ← List.map_take, List.take_range, Nat.min_eq_left h]
  rfl

theorem getD_readBytes (a : Array UInt8) (p n i : Nat) :
    (readBytes a p n).getD i 0 = if i < n then byteAt a (p + i) else 0 := by
  by_cases h : i < n
  · simp only [readBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
      Option.map_some, Option.getD_some, h, ite_true, byteAt]
  · simp only [readBytes, List.getD_eq_getElem?_getD, List.getElem?_map, h, ite_false]
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]
    rfl

/-- Bytes read are of the memory's bytes there. -/
theorem readBytes_congr {a b : Array UInt8} {p q n : Nat}
    (h : ∀ i, i < n → byteAt a (p + i) = byteAt b (q + i)) : readBytes a p n = readBytes b q n := by
  refine List.map_congr_left fun i hi => ?_
  exact h i (List.mem_range.mp hi)

theorem foldl_set {f : Array UInt8 → UInt8 × Nat → Array UInt8} (p : Nat)
    (hf : ∀ a b i, f a (b, i) = a.setIfInBounds (p + i) b) :
    ∀ (bs : List UInt8) (k : Nat) (a : Array UInt8), p + k + bs.length ≤ a.size → ∀ i,
      byteAt ((bs.zipIdx k).foldl f a) i =
        if p + k ≤ i ∧ i < p + k + bs.length then bs.getD (i - (p + k)) 0 else byteAt a i := by
  intro bs
  induction bs with
  | nil =>
    intro k a _ i
    have : ¬ (p + k ≤ i ∧ i < p + k + 0) := by omega
    simp only [List.zipIdx_nil, List.foldl_nil, List.length_nil, this, ite_false]
  | cons b bs ih =>
    intro k a ha i
    simp only [List.length_cons] at ha
    rw [List.zipIdx_cons, List.foldl_cons, hf, ih (k + 1) _ (by rw [Array.size_setIfInBounds]; omega)]
    by_cases h1 : i = p + k
    · subst h1
      have c1 : ¬ (p + (k + 1) ≤ p + k ∧ p + k < p + (k + 1) + bs.length) := by omega
      have c2 : p + k ≤ p + k ∧ p + k < p + k + (b :: bs).length := by
        simp only [List.length_cons]; omega
      simp only [c1, ite_false, Nat.sub_self, List.getD_cons_zero, byteAt,
        Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_self_of_lt (show p + k < a.size by omega), Option.getD_some]
      exact (ite_eq_left c2).symm
    · have e : byteAt (a.setIfInBounds (p + k) b) i = byteAt a i := by
        simp only [byteAt, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (fun h => h1 h.symm)]
      rw [e]
      by_cases h2 : p + (k + 1) ≤ i ∧ i < p + (k + 1) + bs.length
      · have c2 : p + k ≤ i ∧ i < p + k + (b :: bs).length := by
          simp only [List.length_cons]; omega
        rw [ite_eq_left h2, ite_eq_left c2, show i - (p + k) = (i - (p + (k + 1))) + 1 by omega,
          List.getD_cons_succ]
      · have c2 : ¬ (p + k ≤ i ∧ i < p + k + (b :: bs).length) := by
          simp only [List.length_cons]; omega
        rw [ite_eq_right h2, ite_eq_right c2]

/-- The memory grown with zeros has the bytes it had. -/
theorem byteAt_grow (a : Array UInt8) (n i : Nat) :
    byteAt (if a.size < n then a ++ Array.replicate (n - a.size) 0 else a) i = byteAt a i := by
  split
  · simp only [byteAt, Array.getD_eq_getD_getElem?, Array.getElem?_append]
    by_cases h : i < a.size
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, Array.getElem?_eq_none (Nat.le_of_not_lt h), Array.getElem?_replicate]
      split <;> rfl
  · rfl

theorem size_grow (a : Array UInt8) (n : Nat) :
    n ≤ (if a.size < n then a ++ Array.replicate (n - a.size) 0 else a).size := by
  split
  · rw [Array.size_append, Array.size_replicate]; omega
  · omega

/-- A write changes the bytes written, and no others. -/
theorem byteAt_writeBytes (a : Array UInt8) (p : Nat) (bs : List UInt8) (i : Nat) :
    byteAt (writeBytes a p bs) i =
      if p ≤ i ∧ i < p + bs.length then bs.getD (i - p) 0 else byteAt a i := by
  have h := foldl_set (f := fun a (x : UInt8 × Nat) => a.setIfInBounds (p + x.2) x.1) p
    (fun _ _ _ => rfl) bs 0 _ (size_grow a (p + 0 + bs.length)) i
  rw [byteAt_grow] at h
  exact h

/-! ## Words -/

theorem bytesOfWord_length (w : Word) : (bytesOfWord w).length = 32 := by
  simp only [bytesOfWord, List.length_map, List.length_range]

/-- The bytes of a number, the first `k` of 32, folded: the number without its last bytes. -/
theorem fold_bytes (n : Nat) : ∀ k, k ≤ 32 →
    ((List.range k).map fun i => UInt8.ofNat (n >>> (8 * (31 - i)))).foldl
      (fun acc b => 256 * acc + b.toNat) 0 = n / 2 ^ (8 * (32 - k)) % 2 ^ (8 * k) := by
  intro k
  induction k with
  | zero => intro _; simp only [List.range_zero, List.map_nil, List.foldl_nil]; omega
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, UInt8.toNat_ofNat',
      Nat.shiftRight_eq_div_pow]
    rw [show 8 * (32 - k) = 8 * (31 - k) + 8 by omega, show 32 - (k + 1) = 31 - k by omega,
      show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.pow_add (m := 8), Nat.mod_mul]
    omega

theorem wordOfBytes_bytesOfWord (w : Word) : wordOfBytes (bytesOfWord w) = w := by
  apply BitVec.eq_of_toNat_eq
  have h := fold_bytes w.toNat 32 (Nat.le_refl _)
  have hw := w.isLt
  simp only [wordOfBytes, bytesOfWord, BitVec.toNat_ofNat, h]
  omega

/-! ## The machine's memory -/

/-- A byte of the machine's memory. -/
def Machine.byte (m : Machine) (i : Nat) : UInt8 := byteAt m.memory i

theorem Machine.byte_write (m : Machine) (p : Nat) (bs : List UInt8) (i : Nat) :
    (m.write p bs).byte i = if p ≤ i ∧ i < p + bs.length then bs.getD (i - p) 0 else m.byte i :=
  byteAt_writeBytes m.memory p bs i

/-- A word read is of the bytes at its place. -/
theorem Machine.load_congr {m m' : Machine} {p q : Word}
    (h : ∀ i, i < 32 → m.byte (p.toNat + i) = m'.byte (q.toNat + i)) : m.load p = m'.load q :=
  congrArg wordOfBytes (readBytes_congr h)

theorem getD_bytesOfWord (w : Word) (i : Nat) (h : i < 32) :
    (bytesOfWord w).getD i 0 = UInt8.ofNat (w.toNat >>> (8 * (31 - i))) := by
  simp only [bytesOfWord, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some]

theorem Machine.byte_write_ne (m : Machine) {p i : Nat} (bs : List UInt8)
    (h : i < p ∨ p + bs.length ≤ i) : (m.write p bs).byte i = m.byte i := by
  rw [Machine.byte_write, ite_eq_right (by omega)]

theorem Machine.byte_store_ne (m : Machine) {p : Word} {i : Nat} (v : Word)
    (h : i < p.toNat ∨ p.toNat + 32 ≤ i) : (m.store p v).byte i = m.byte i :=
  Machine.byte_write_ne m _ (by rw [bytesOfWord_length]; exact h)

/-- Bytes written, read. -/
theorem Machine.read_write (m : Machine) (p : Nat) (bs : List UInt8) :
    readBytes (m.write p bs).memory p bs.length = bs := by
  apply List.ext_getElem
  · rw [readBytes_length]
  · intro i h1 h2
    rw [readBytes_length] at h1
    have e := getD_readBytes (m.write p bs).memory p bs.length i
    rw [ite_eq_left h1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rwa [readBytes_length]), Option.getD_some] at e
    rw [e]
    have e2 := Machine.byte_write m p bs (p + i)
    rw [ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e2
    exact e2

/-- The bytes of a stored word, read. -/
theorem Machine.read_store (m : Machine) (p v : Word) :
    readBytes (m.store p v).memory p.toNat 32 = bytesOfWord v := by
  have h := Machine.read_write m p.toNat (bytesOfWord v)
  rwa [bytesOfWord_length] at h

/-- Bytes read are of the memory's bytes there. -/
theorem Machine.read_congr {m m' : Machine} {p q n : Nat}
    (h : ∀ i, i < n → m.byte (p + i) = m'.byte (q + i)) :
    readBytes m.memory p n = readBytes m'.memory q n :=
  readBytes_congr h

/-- A word stored is the word read back. -/
theorem Machine.load_store (m : Machine) (p v : Word) : (m.store p v).load p = v := by
  rw [Machine.load, Machine.read_store, wordOfBytes_bytesOfWord]

/-- A word stored leaves the words that do not meet it. -/
theorem Machine.load_store_ne (m : Machine) {p q : Word} (v : Word)
    (h : q.toNat + 32 ≤ p.toNat ∨ p.toNat + 32 ≤ q.toNat) : (m.store p v).load q = m.load q := by
  refine Machine.load_congr fun i hi => ?_
  have e := Machine.byte_write m p.toNat (bytesOfWord v) (q.toNat + i)
  rw [ite_eq_right (by rw [bytesOfWord_length]; omega)] at e
  exact e

/-- A write leaves the words that do not meet it. -/
theorem Machine.load_write_ne (m : Machine) {p : Nat} {q : Word} (bs : List UInt8)
    (h : q.toNat + 32 ≤ p ∨ p + bs.length ≤ q.toNat) : (m.write p bs).load q = m.load q := by
  refine Machine.load_congr fun i hi => ?_
  have e := Machine.byte_write m p bs (q.toNat + i)
  rw [ite_eq_right (by omega)] at e
  exact e

namespace ByteCodec

/-- Bytes folded to a number: below the bytes' range, and each byte a digit of it. -/
theorem fold_digits (bs : List UInt8) :
    bs.foldl (fun acc b => 256 * acc + b.toNat) 0 < 256 ^ bs.length ∧
      ∀ i (h : i < bs.length),
        bs.foldl (fun acc b => 256 * acc + b.toNat) 0 / 256 ^ (bs.length - 1 - i) % 256 =
          bs[i].toNat := by
  rw [← List.reverse_reverse bs]
  generalize bs.reverse = rev
  induction rev with
  | nil => exact ⟨by decide, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | cons b rev ih =>
    rw [List.reverse_cons]
    generalize rev.reverse = bs at ih ⊢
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
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq h1 (by decide))
    rw [UInt8.toNat_ofNat', hW, Nat.shiftRight_eq_div_pow, ← h3,
      show (256 : Nat) ^ (32 - 1 - i) = 2 ^ (8 * (31 - i)) by
        rw [show 32 - 1 - i = 31 - i by omega, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]

end ByteCodec

end ZkLeanVM.Evm
