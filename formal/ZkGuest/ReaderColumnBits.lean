module

public import ZkGuest.ReaderPrefix

@[expose] public section

/-! Column ranges use a common leading selector until their low bits wrap. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a : F} {n k : ℕ}

private theorem bits_append (xs ys : List F) :
    bitsNat (xs ++ ys) = bitsNat xs * 2 ^ ys.length + bitsNat ys := by
  induction xs with
  | nil => simp [bitsNat]
  | cons b bs ih => rw [List.cons_append, bitsNat, bitsNat, List.length_append, ih, pow_add]; ring

private theorem low_bits (m : Memory) (a : F) (n k : ℕ) :
    Columns.lowVal m a (natToF (n + k)) k = bitsVal (cells m (a + natToF n) k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Columns.lowVal, show n + (k + 1) = n + 1 + k by omega, ih (n + 1),
      first_cell, bitsVal, length_cells, natToF_add (n + 1), natToF_add n 1, show natToF 1 = 1 from rfl,
      show natToF n + 1 + natToF k - 1 - natToF k = natToF n by ring, add_assoc, add_comm]

theorem column_bits {off : F} (bits : Dec (cells m a (n + k)) off) (small : n + k ≤ 30) :
    Dec (cells m a n) (bitsVal (cells m a n)) ∧
    (bitsVal (cells m a n)).val = off.val / 2 ^ k ∧
    Columns.lowVal m a (natToF (n + k)) k = natToF (off.val % 2 ^ k) := by
  have val := ZkGuest.Dec.val bits (by rw [length_cells]; omega)
  rw [cells_add] at bits val
  have left : Dec (cells m a n) (bitsVal (cells m a n)) :=
    ⟨fun b hb => bits.1 b (List.mem_append_left _ hb), rfl⟩
  have right : Dec (cells m (a + natToF n) k) (bitsVal (cells m (a + natToF n) k)) :=
    ⟨fun b hb => bits.1 b (List.mem_append_right _ hb), rfl⟩
  have lt := Dec.lt right (by rw [length_cells]; omega)
  rw [length_cells] at lt
  rw [bits_append, length_cells, ← ZkGuest.Dec.val left (by rw [length_cells]; omega),
    ← ZkGuest.Dec.val right (by rw [length_cells]; omega)] at val
  refine ⟨left, ?_, ?_⟩
  · rw [val, Nat.mul_comm _ (2 ^ k), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt lt, Nat.add_zero]
  · rw [val, Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt lt, natToF_val_self, low_bits]

end ZkGuest.Reader
