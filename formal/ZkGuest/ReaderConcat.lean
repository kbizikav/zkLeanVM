module

public import ZkGuest.ReaderLastPost

@[expose] public section

/-! Concatenating each fold in order and then the last three coordinates gives the stored 24-variable challenge. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a : Arrays} {starts gc gl fp : F}

theorem efs_equal {p q : F} {n : ℕ} (h : ∀ j < n,
    ef m (p + 5 * natToF j) = ef m (q + 5 * natToF j)) :
    efs m p n = efs m q n := by
  refine List.map_congr_left fun j hj => ?_
  rw [natToF_mul, show natToF 5 = 5 from rfl, h j (List.mem_range.mp hj)]

private def moved (i : ℕ) := ((List.range i).map factorAt).sum

private theorem concat_blocks (a : Arrays) (len : Listed m liftShape.folds (cell m (gc + 4)))
    (copy : ∀ i < 5, Concat.Part m a.rands (cell m (gc + 4)) starts (natToF i))
    (n : ℕ) (small : n ≤ 5) :
    challenges m a n = efs m (cell m starts) (moved n) ∧
    cell m (starts + natToF n) = cell m starts + natToF (5 * moved n) := by
  induction n with
  | zero =>
    exact ⟨rfl, by simp [moved, natToF_zero]⟩
  | succ i ih =>
    obtain ⟨values, addr⟩ := ih (by omega)
    obtain ⟨⟨k, hk, eq⟩, step⟩ := copy i small
    have fi : cell m (cell m (gc + 4) + natToF i) = natToF (factorAt i) := by
      have r : i < 5 := small
      rw [len i r]
      interval_cases i <;> rfl
    have limit : factorAt i ≤ k := le_of_natToF (by
      have r : i < 5 := small
      interval_cases i <;> decide) (hk.symm.trans fi)
    have part := efs_equal (n := factorAt i) (m := m)
      (p := cell m (starts + natToF i)) (q := cell m (a.rands + natToF i))
      (fun j hj => eq j (lt_of_lt_of_le hj limit))
    have plus : moved (i + 1) = moved i + factorAt i := by
      simp only [moved, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
    constructor
    · rw [challenges, List.range_succ, List.flatMap_append, List.flatMap_singleton, plus, efs_add,
        ← addr, part, ← values]
      rfl
    · rw [natToF_add, show natToF 1 = 1 from rfl, ← add_assoc, step, fi, addr, plus, Nat.mul_add,
        natToF_add, add_assoc, natToF_mul 5 (factorAt i)]
      rfl

theorem full_point (a : Arrays)
    (h : Open.Concatenation m liftShape fp a.rands starts gc gl) :
    finalChallenges m a = efs m (cell m (fp + 10)) 24 := by
  obtain ⟨origin, z, r, widths, dest, count, ⟨n, hn, copy⟩,
    z', r', rows, last, target, k, hk, tail⟩ := h
  rw [z, zero_add, count] at hn
  rw [z', zero_add, rows] at hk
  have enough : 5 ≤ n := le_of_natToF (by decide) hn.symm
  have extra : 3 ≤ k := le_of_natToF (by decide) hk.symm
  have part (i : ℕ) (hi : i < 5) := copy i (lt_of_lt_of_le hi enough)
  simp only [z, zero_add, r, dest] at part
  obtain ⟨values, addr⟩ := concat_blocks a widths part 5 le_rfl
  have endPart (i : ℕ) (hi : i < 3) := tail i (lt_of_lt_of_le hi extra)
  simp only [Last.At, z', zero_add, r', last, target] at endPart
  have eq := efs_equal endPart
  rw [add_assoc starts] at eq
  change efs m (cell m (starts + natToF 5)) 3 = efs m (cell m (a.rands + 4 + 1)) 3 at eq
  rw [finalChallenges, values, ← eq, addr, ← efs_add, origin]
  rfl

end ZkGuest.Reader
