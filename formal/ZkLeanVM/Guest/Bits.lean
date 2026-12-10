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

end ZkLeanVM.Guest
