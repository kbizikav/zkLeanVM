module

public import ZkLeanVM.Guest.Logic

@[expose] public section

/-!
# The guest's range checks

A guest has no comparison: `a < k` is that `a` and `k - 1 - a` are both addresses of the memory,
which has at most `2^26` cells (`lt_of_in`). A value's bits are read from a hint the same way:
two chunks of twelve bits and seven top bits (`val_chunks`, `assert_trailing_bits_are_zeros` of
fiat_shamir.py).
-/

namespace ZkLeanVM.Guest

open ZkStatement

variable (m : Memory)

/-- A guest's `a < k`: `a` and what it lacks of `k - 1` are both addresses of the memory, which
has at most `2^26` cells. -/
theorem lt_of_in {a b l : F} {k : ℕ} (hm : m.size ≤ 2 ^ 26) (ha : In m a) (hb : In m b)
    (hl : l = a + b) (hk : natToF k = l + 1) (hk' : k < 2 ^ 27) : a.val < k := by
  have h1 : l.val = (a.val + b.val) % P := (congrArg Fin.val hl).trans (Fin.val_add a b)
  have h2 : k % P = (l.val + 1) % P := (congrArg Fin.val hk).trans (Fin.val_add l 1)
  unfold In at ha hb
  unfold P at h1 h2
  omega

/-- A constant times a small value is their product in `ℕ`. -/
theorem val_scaled {x q : F} {s k : ℕ} (hq : q.val < k) (hx : x = natToF s * q)
    (hs : s * k < P) : x.val = s * q.val := by
  have hs' : s < P := lt_of_le_of_lt (Nat.le_mul_of_pos_right s (Nat.zero_lt_of_lt hq)) hs
  have h : x.val = s % P * q.val % P := (congrArg Fin.val hx).trans (Fin.val_mul (natToF s) q)
  rw [h, Nat.mod_eq_of_lt hs', Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left s hq.le) hs

/-- **A value by its bits**: two chunks of twelve bits and seven top bits, the hint the guest
checks. `2^24 · 127 = -1` in the field, so `t = 127 (ps - v)` is `v = ps + 2^24 t`; and no
value has its top bits all one and others nonzero, which the guest asks apart. -/
theorem val_chunks {v c0 c1 t d w ps : F} (h0 : c0.val < 4096) (h1 : c1.val < 4096)
    (ht : t.val < 128) (hw : w = 4096 * c1) (hps : ps = c0 + w) (hd : ps = d + v)
    (hd' : t = 127 * d) (h127 : t = 127 → ps = 0) :
    v.val = c0.val + 4096 * c1.val + 16777216 * t.val := by
  subst hw hps
  have key : (16777216 * 127 + 1 : F) = 0 := by decide
  have e : v = c0 + 4096 * c1 + 16777216 * t := by
    linear_combination -hd - 16777216 * hd' - d * key
  have hv := congrArg Fin.val e
  rw [Fin.val_add, Fin.val_add, Fin.val_mul, Fin.val_mul] at hv
  change v.val = ((c0.val + 4096 * c1.val % P) % P + 16777216 * t.val % P) % P at hv
  have hz : t.val = 127 → (c0.val + 4096 * c1.val % P) % P = 0 := fun h => by
    have h3 := congrArg Fin.val (h127 (Fin.ext h))
    rw [Fin.val_add, Fin.val_mul] at h3
    exact h3
  unfold P at hv hz
  rcases Nat.lt_or_ge t.val 127 with h | h
  · omega
  · have := hz (by omega)
    omega

/-! ## A small value by its bits -/

/-- The field element of bits, the most significant first. -/
def bitsVal : List F → F
  | [] => 0
  | b :: bs => natToF (2 ^ bs.length) * b + bitsVal bs

/-- **A value decomposed** (`checked_decompose_bits_small_value_const` of utils.py): `bs` are
bits, the most significant first, and `s` is the element they are of. -/
def Dec (bs : List F) (s : F) : Prop := (∀ b ∈ bs, b = 0 ∨ b = 1) ∧ s = bitsVal bs

/-- A guest's `b * (1 - b) == 0`. -/
theorem bit_of {b a : F} (h1 : 1 = a + b) (h2 : 0 = b * a) : b = 0 ∨ b = 1 := by
  have h : b * (b - 1) = 0 := by linear_combination h2 - b * h1
  rcases mul_eq_zero.mp h with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.mp h)

theorem Dec.one {b a : F} (h1 : 1 = a + b) (h2 : 0 = b * a) : Dec [b] b :=
  ⟨fun c hc => by rw [List.mem_singleton.mp hc]; exact bit_of h1 h2,
    by show b = natToF 1 * b + 0; rw [show natToF 1 = 1 from rfl, one_mul, add_zero]⟩

theorem Dec.of_eq {bs : List F} {s v : F} (h : Dec bs s) (e : s = v) : Dec bs v := e ▸ h

/-- One more bit, above those there are: the guest's `sum += b * 2**i`. (The count of bits is
given as a number: a power of two by the length of a list is not computed in binary.) -/
theorem Dec.cons {bs : List F} {s b a w s' : F} (k : ℕ) (h : Dec bs s) (hk : bs.length = k)
    (h1 : 1 = a + b) (h2 : 0 = b * a) (hw : w = natToF (2 ^ k) * b) (hs : s' = s + w) :
    Dec (b :: bs) s' := by
  subst hk
  exact ⟨fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact bit_of h1 h2
      · exact h.1 c hc,
    by rw [hs, hw, h.2, add_comm]; rfl⟩

/-- **A value of at most thirty bits is below their power of two**: nothing wraps. -/
theorem Dec.lt : ∀ {bs : List F} {s : F}, Dec bs s → bs.length < 31 → s.val < 2 ^ bs.length
  | [], s, h, _ => by rw [h.2]; decide
  | b :: bs, s, h, hl => by
    rw [List.length_cons] at hl
    have ih := Dec.lt (bs := bs) (s := bitsVal bs)
      ⟨fun c hc => h.1 c (List.mem_cons_of_mem b hc), rfl⟩ (by omega)
    have hp : 2 ^ bs.length * 2 ≤ 2 ^ 30 := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hv : s.val = (2 ^ bs.length % P * b.val % P + (bitsVal bs).val) % P := by
      rw [h.2]
      exact (Fin.val_add _ _).trans (by rw [Fin.val_mul]; rfl)
    rw [List.length_cons, pow_succ]
    generalize 2 ^ bs.length = A at *
    unfold P at hv
    rcases h.1 b List.mem_cons_self with rfl | rfl
    · rw [show (0 : F).val = 0 from rfl, Nat.mul_zero, Nat.zero_mod, Nat.zero_add] at hv
      omega
    · rw [show (1 : F).val = 1 from rfl, Nat.mul_one, Nat.mod_mod] at hv
      omega

/-- A guest's `log2 == ceil(log2(n))` (`_verify_log2_ceil` of utils.py): `n - 2^j - 1` is a
value of `j` bits, so `2^j < n ≤ 2^(j+1)`. -/
theorem log2_ceil_of {n t r : F} {bs : List F} (j : ℕ) (h : Dec bs r) (hj : bs.length = j)
    (hj' : j < 30) (h1 : n = t + natToF (2 ^ j)) (h2 : t = r + 1) :
    2 ^ j < n.val ∧ n.val ≤ 2 ^ (j + 1) := by
  subst hj
  have hr := h.lt (by omega)
  have hp : 2 ^ bs.length * 2 ≤ 2 ^ 30 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hv : n.val = ((r.val + 1) % P + 2 ^ bs.length % P) % P := by
    rw [h1, h2]
    exact (Fin.val_add _ _).trans (by rw [Fin.val_add]; rfl)
  rw [pow_succ]
  generalize 2 ^ bs.length = A at *
  unfold P at hv
  omega

/-- **`log2_ceil_runtime`**: `l` is the count of bits `n - 1` takes, between two and thirty. -/
def Log2Ceil (n l : F) : Prop :=
  ∃ k, l = natToF k ∧ 2 ≤ k ∧ k < 31 ∧ 2 ^ (k - 1) < n.val ∧ n.val ≤ 2 ^ k

end ZkLeanVM.Guest
