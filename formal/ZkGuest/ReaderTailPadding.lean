module

public import ZkGuest.ReaderPrefix

@[expose] public section

/-! After the last bus section every unused denominator is one. The guest visits the bits in reverse order. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {base bits p buf v fp : F} {n : ℕ}

theorem zeros_eval (start : ef m (cell m buf) = 1) (dec : Dec (cells m bits n) v)
    (bound : n ≤ 30) (aligned : bits = base + (31 - natToF n))
    (turn : ∀ i < n, ZerosLoop.Turn m base (natToF n) p buf (natToF i)) :
    ef m (cell m (buf + natToF n)) = mleOfZerosThenOnes v.val (efs m p n) := by
  induction n generalizing bits p v with
  | zero =>
    have hv : v.val = 0 := ZkGuest.Dec.val dec (by simp [cells])
    rw [hv, natToF_zero, add_zero, start, mleOfZerosThenOnes_zero]
  | succ n ih =>
    obtain ⟨t, tail, small, value, bit⟩ := split_bits dec bound
    have step := turn n (by omega)
    have ns : natToF (n + 1) = natToF n + 1 := by rw [natToF_add]; rfl
    rw [ns] at aligned step turn
    have rest := ih (p := p + 5) tail (by omega) (by rw [aligned]; ring) (by
      intro i hi
      have h := turn i (by omega)
      unfold ZerosLoop.Turn at h ⊢
      rw [show p + 5 + 5 * (natToF n - 1 - natToF i) =
        p + 5 * (natToF n + 1 - 1 - natToF i) by ring]
      exact h)
    unfold ZerosLoop.Turn at step
    rw [add_sub_cancel_right, sub_self, mul_zero, add_zero, rest,
      show base + (30 - natToF n) = bits by rw [aligned, show (31 : F) = 30 + 1 from rfl]; ring] at step
    have len : (efs m (p + 5) n).length = n := by simp [efs]
    rw [ns, ← add_assoc, step, first_ef, mleOfZerosThenOnes, len, value]
    rcases bit with h | h
    · rw [h, show (0 : F).val = 0 from rfl, Nat.mul_zero, Nat.zero_add]
      simp only [ite_true, ite_eq_right (show ¬ 2 * 2 ^ n ≤ t.val by omega), ite_eq_left small]
      split
      · next ht => rw [ht, mleOfZerosThenOnes_zero]; ring
      · rfl
    · rw [h, show (1 : F).val = 1 from rfl, Nat.mul_one]
      simp only [one_ne_zero, ite_false, Nat.add_sub_cancel_left,
        ite_eq_right (show ¬ 2 ^ n + t.val = 0 by omega),
        ite_eq_right (show ¬ 2 * 2 ^ n ≤ 2 ^ n + t.val by omega),
        ite_eq_right (show ¬ 2 ^ n + t.val < 2 ^ n by omega)]

theorem layout_bits {g : F} (spec : Bits.Spec m g) (count : cell m (g + 2) = 4734976) :
    ∃ v, Dec (cells m (g + 12 + 1) 23) v ∧ v.val = 4734976 := by
  obtain ⟨_, _, lo, hi, _, bits, total⟩ := spec
  rw [count, show (4734976 : F).val = 4734976 from rfl] at total
  have small : lo.val = 4734976 := by omega
  have low : Dec (cells m (g + 12) (23 + 1)) lo := by
    simpa only [cells, natToF_add, ← add_assoc, show natToF 12 = 12 from rfl] using bits
  obtain ⟨v, dec, _, value, _⟩ := split_bits low (by decide)
  exact ⟨v, dec, by omega⟩

theorem layout_value {frame : F}
    (point : cell m (frame + 2) = cell m (fp + 73)) (count : cell m (frame + 3) = 4734976)
    (dim : cell m (frame + 4) = 23) (spec : Zeros.Spec m frame) :
    ef m (cell m (frame + 5)) = mleOfZerosThenOnes 4734976 (busClaims m fp).2.1 := by
  obtain ⟨n, hn, nv, cases⟩ := spec
  have vars : n = 23 := natToF_inj (by unfold P; omega) (by decide) (nv.symm.trans dim)
  subst n
  rcases cases with ⟨h, _⟩ | ⟨_, h, _⟩ |
    ⟨_, _, g, gl, scratch, bits, eq, start, ⟨k, len, body⟩, zero, atBits, width, fromPt, buf, out⟩
  · contradiction
  · rw [count] at h
    exact absurd h (by decide)
  obtain ⟨v, dec, hv⟩ := layout_bits bits (eq.trans count)
  rw [width, zero, zero_add] at len
  have steps := le_of_natToF (by decide) len.symm
  have turns (i : ℕ) (hi : i < 23) :
      ZerosLoop.Turn m (g + 5) (natToF 23) (cell m (fp + 73)) scratch (natToF i) := by
    have t := body i (by omega)
    rwa [atBits, width, fromPt, point, buf, zero, zero_add] at t
  rw [out, ← hv]
  exact zeros_eval start dec (by decide) (by rw [add_assoc, add_assoc]; rfl) turns

end ZkGuest.Reader
