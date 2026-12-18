module

public import ZkGuest.ReaderSelector

@[expose] public section

/-! Both halves of the guest's column table are needed when the range crosses a power of two. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {frame p out : F} {n k cols off : ℕ}

def Selectors (m : Memory) (out : F) (q : List EF) (off width cols : ℕ) : Prop :=
  ∀ i ≤ cols, ef m (out + natToF (5 * i)) = eqAtIndex q (off + i) width

private theorem upper_block {d i : ℕ} (hi : i ≤ cols) (hc : cols < d)
    (wrap : d ≤ off % d + i) : (off + cols) / d = off / d + 1 := by
  have lt := Nat.mod_lt off (show 0 < d by omega)
  have eq : off + cols = (off / d + 1) * d + (off % d + cols - d) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (off / d)]
    have := Nat.div_add_mod off d
    omega
  rw [eq, Nat.mul_comm, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (show off % d + cols - d < d by omega), Nat.add_zero]

theorem column_range (dim off n k cols : ℕ) (small : off + cols < P) (narrow : cols < 2 ^ k)
    (width : n + k ≤ dim ∧ dim ≤ 30) (index : cell m (frame + 2) = natToF off)
    (size : cell m (frame + 3) = natToF (n + k))
    (point : cell m (frame + 4) = p) (post : Columns.Spec m k (natToF cols) frame)
    (output : cell m (frame + 5) = out) :
    Selectors m out (efs m p dim) off (n + k) cols := by
  obtain ⟨nv, low, first, last, lo, high, base, _, hn, count, tab, dec, top, l, u, vals, addr⟩ := post
  have e := natToF_inj (a := nv) (b := n + k) (by unfold P; omega) (by unfold P; omega)
    (count.symm.trans size)
  subst nv
  rw [index] at dec top
  rw [← natToF_add] at top
  obtain ⟨firstDec, firstVal, bits⟩ := column_bits dec hn
  obtain ⟨lastDec, lastVal, _⟩ := column_bits top hn
  rw [val_natToF (show off < P by omega)] at firstVal bits
  rw [val_natToF small] at lastVal
  rw [output, size, bits] at addr
  rw [point, Nat.add_sub_cancel] at tab l u
  let r := dim - (n + k)
  have full : n + k + r = dim := Nat.add_sub_of_le width.1
  rw [prefix_eval firstDec (by omega) (k + r), firstVal, ← Nat.add_assoc] at l
  rw [prefix_eval lastDec (by omega) (k + r), lastVal, ← Nat.add_assoc] at u
  intro i hi
  rw [addr, natToF_mul, show natToF 5 = 5 from rfl, add_assoc, ← mul_add, ← natToF_add,
    ← show natToF 5 = 5 from rfl, ← natToF_mul, ← full]
  have split : off + i = off / 2 ^ k * 2 ^ k + (off % 2 ^ k + i) := by
    rw [Nat.mul_comm, ← Nat.add_assoc, Nat.div_add_mod]
  by_cases left : off % 2 ^ k + i < 2 ^ k
  · rw [(vals _ left).1, l, selector_entry tab left, split, selector_split m p n k r _ left]
  · have lastBlock := upper_block hi narrow (le_of_not_gt left)
    let w := off % 2 ^ k + i - 2 ^ k
    have lt : w < 2 ^ k := by
      have := Nat.mod_lt off (Nat.two_pow_pos k)
      unfold w
      omega
    have across : off % 2 ^ k + i = 2 ^ k + w := by unfold w; omega
    have split' : off + i = (off / 2 ^ k + 1) * 2 ^ k + w := by
      rw [split, across, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [across, (vals w lt).2, u, lastBlock, selector_entry tab lt, split',
      selector_split m p n k r _ lt]

end ZkGuest.Reader
