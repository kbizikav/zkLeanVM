module

public import ZkLeanVM.Guest.Logic
public import ZkLeanVM.Guest.Tiny.Code

@[expose] public section

/-!
# A small program, read from its bytecode

`tiny.py` sums an array of four cells through a function, asserts the sum is ten, and asserts in
a loop that no cell is five. Here: a valid execution of its bytecode has such an array. The
proof reads the compiled code only: a call, a return, a loop as a function that calls itself, a
test for zero through a hinted inverse, a panic.
-/

namespace ZkLeanVM.Guest.Tiny

open ZkStatement

variable (permute : List F → List F) (m : Memory)

theorem size_le : program.code.size ≤ P := by
  rw [size_eq]
  decide

/-- `sum4(a)`: returns to its caller with the sum of the four cells at `a`. -/
theorem sum4_spec {n d : ℕ} {fp : F} (h : After permute program m n d ⟨12, fp⟩) :
    After permute program m n (d + 8) ⟨cell m fp, cell m (fp + 1)⟩
      ∧ cell m (fp + 3) = cell m (cell m (fp + 2)) + cell m (cell m (fp + 2) + 1)
        + cell m (cell m (fp + 2) + 2) + cell m (cell m (fp + 2) + 3) := by
  have s := sem_of_after' permute program m size_le h 8
  sem_simp at s
  obtain ⟨⟨-, -, -, e0⟩, ⟨-, -, -, e1⟩, ⟨-, -, -, e6⟩, ⟨-, -, -, e2⟩, ⟨-, -, -, e3⟩, ⟨-, -, -, e9⟩,
    ⟨-, -, -, e⟩, -, hret⟩ := s
  refine ⟨hret, ?_⟩
  rw [e, e6, e9, e0, e1, e2, e3]
  ring

/-- The loop `for i in range(k, 4): assert a[i] != 5`, a function that calls itself with `k + 1`:
it returns to its caller, and the cells from `k` on are not five. `j` counts the rounds left. -/
theorem loop_spec {n : ℕ} : ∀ (j k : ℕ), k + j = 4 → ∀ {fp : F} {d : ℕ},
    cell m (fp + 2) = natToF k → After permute program m n d ⟨6, fp⟩ →
    (∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩)
      ∧ ∀ i, k ≤ i → i < 4 → cell m (cell m (fp + 3) + natToF i) ≠ 5
  | 0, k, hk, fp, d, hi, h => by
    obtain rfl : k = 4 := by omega
    have s := sem_of_after' permute program m size_le h 5
    sem_simp at s
    obtain ⟨⟨-, -, -, e2⟩, ⟨-, -, -, e6⟩, -, -, -, s⟩ := s
    have h4 : cell m (fp + 4) = 0 := by
      rw [hi] at e2
      exact left_eq_add.mp e2
    rw [h4, zero_mul] at e6
    rcases s with ⟨-, s⟩ | ⟨e, -⟩
    · have s := sem_of_after permute program m size_le n 2 _ _ _ s
      sem_simp at s
      exact ⟨⟨_, s.2.2⟩, fun i h1 h2 => by omega⟩
    · rw [e6] at e
      exact absurd e zero_ne_one
  | j + 1, k, hk, fp, d, hi, h => by
    have s := sem_of_after' permute program m size_le h 5
    sem_simp at s
    obtain ⟨⟨-, -, -, e2⟩, ⟨-, -, -, e6⟩, ⟨-, -, -, e7⟩, ⟨-, -, -, e74⟩, -, s⟩ := s
    have h4 : cell m (fp + 4) ≠ 0 := by
      intro h4
      rw [hi, h4, add_zero] at e2
      have : k = 4 := by
        have := congrArg Fin.val e2
        rw [show (natToF k).val = k from
          Nat.mod_eq_of_lt (lt_of_le_of_lt (show k ≤ 4 by omega) (by decide))] at this
        exact this
      omega
    have h7 : cell m (fp + 7) = 0 := (mul_eq_zero.mp e74.symm).resolve_right h4
    rw [h7, zero_add] at e7
    rcases s with ⟨e, -⟩ | ⟨-, s⟩
    · rw [← e7] at e
      exact absurd e one_ne_zero
    have s := sem_of_after permute program m size_le n 7 _ _ _ s
    sem_simp at s
    obtain ⟨⟨-, -, -, e8⟩, ⟨-, -, -, e9⟩, ⟨-, -, -, e10⟩, ⟨-, -, -, e12⟩, -, -, -, s⟩ := s
    rcases s with ⟨-, s⟩ | ⟨e, s⟩
    · have s := sem_of_after permute program m size_le n 2 _ _ _ s
      sem_simp at s
      obtain ⟨-, ⟨-, -, -, e31⟩, -⟩ := s
      simp at e31
    have s := sem_of_after permute program m size_le n 7 _ _ _ s
    sem_simp at s
    obtain ⟨-, ⟨-, -, -, e14⟩, ⟨-, -, -, f0⟩, ⟨-, -, -, f1⟩, ⟨-, -, -, f2⟩, ⟨-, -, -, f3⟩, -, s⟩ :=
      s
    obtain ⟨hret, hrest⟩ := loop_spec j (k + 1) (by omega)
      (by rw [f2, e14, hi, ← natToF_succ, add_comm]) s
    rw [f0, f1] at hret
    refine ⟨hret, fun i h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rw [← hi, ← e8, e9]
      intro h5
      rw [h5] at e10
      have : cell m (fp + 10) = 0 := by linear_combination -e10
      rw [this, zero_mul] at e12
      rw [e12] at e
      exact absurd e zero_ne_one
    · rw [← f3]
      exact hrest i h1 h2

/-- **A valid execution of the program has an array of four cells whose sum is ten and of which
none is five**, at its first frame. -/
theorem sound {publicInput : List F} {e : Execution} (h : e.Valid permute program publicInput) :
    cell e.memory (e.fp + 3) + cell e.memory (e.fp + 3 + 1) + cell e.memory (e.fp + 3 + 2)
        + cell e.memory (e.fp + 3 + 3) = 10
      ∧ ∀ i, i < 4 → cell e.memory (e.fp + 3 + natToF i) ≠ 5 := by
  have s := sem_of_after permute program e.memory size_le _ 6 _ _ _
    (after_of_valid permute program h)
  sem_simp at s
  obtain ⟨-, ⟨-, -, -, e2⟩, ⟨-, -, -, c0⟩, ⟨-, -, -, c1⟩, ⟨-, -, -, c2⟩, -, s⟩ := s
  obtain ⟨s, hsum⟩ := sum4_spec permute e.memory s
  rw [c0, c1] at s
  rw [c2, e2, add_comm 3 e.fp] at hsum
  have s := sem_of_after' permute program e.memory size_le s 7
  sem_simp at s
  obtain ⟨⟨-, -, -, e8⟩, ⟨-, -, -, e10⟩, ⟨-, -, -, l0⟩, ⟨-, -, -, l1⟩, ⟨-, -, -, l2⟩,
    ⟨-, -, -, l3⟩, -, s⟩ := s
  refine ⟨by rw [← hsum, e8, ← e10], ?_⟩
  obtain ⟨-, hloop⟩ := loop_spec permute e.memory 4 0 rfl (by rw [l2]; rfl) s
  rw [l3, e2, add_comm 3 e.fp] at hloop
  exact fun i hi => hloop i (Nat.zero_le i) hi

end ZkLeanVM.Guest.Tiny
