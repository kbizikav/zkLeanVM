module

public import ZkEvm.Field
public import ZkLeanVM.ExtField

@[expose] public section

/-!
# Lane arithmetic for dot products

The AIR matrix and WHIR table use different lane widths. Both recover the same
five field coefficients by masking, shifting and summing each lane separately.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM

/-- A field of a number, by a mask of ones at its place. -/
theorem and_field (x k w : ℕ) : x &&& ((2 ^ w - 1) * 2 ^ k) = x / 2 ^ k % 2 ^ w * 2 ^ k := by
  rw [and_split k, Nat.mul_mod_left, Nat.and_zero, Nat.mul_div_cancel _ (Nat.two_pow_pos k),
    Nat.and_two_pow_sub_one_eq_mod, Nat.zero_add, Nat.mul_comm]

theorem or_add (a b k : ℕ) (ha : a < 2 ^ k) : a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.lor_comm, Nat.mul_comm, or_disj k b a ha, Nat.add_comm]

theorem or_regroup (a b c d e : Word) : a ||| b ||| c ||| (d ||| e) = a ||| b ||| (c ||| d) ||| e := by
  simp only [BitVec.or_assoc]

theorem sum_c0 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c0 = ∑ j ∈ Finset.range n, (f j).c0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

theorem sum_c1 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c1 = ∑ j ∈ Finset.range n, (f j).c1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

theorem sum_c2 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c2 = ∑ j ∈ Finset.range n, (f j).c2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

theorem sum_c3 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c3 = ∑ j ∈ Finset.range n, (f j).c3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

theorem sum_c4 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c4 = ∑ j ∈ Finset.range n, (f j).c4 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

end ZkEvm
