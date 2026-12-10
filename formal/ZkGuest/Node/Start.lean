module

public import ZkGuest.Node.Code

@[expose] public section

/-!
# The node's program: its first steps

The terminal node's program as the Rust compiled it (`Code.lean`, written by
`./check-all.sh guest`; `2^17` instructions), read by `Guest.Sem`. Here its first frame: the
constants `main` lays down, and its first call, for the address of the node's region
(`start`).
-/

namespace ZkGuest.Node

open ZkStatement ZkLeanVM ZkLeanVM.Guest

variable (permute : List F → List F) (m : Memory)

theorem size_le : program.code.size ≤ P := by
  rw [size_eq]
  decide

/-- `terminal_node_info_address()`: returns to its caller with `4096`. -/
theorem info_address_spec {n d : ℕ} {fp : F} (h : After permute program m n d ⟨40635, fp⟩) :
    After permute program m n (d + 2) ⟨cell m fp, cell m (fp + 1)⟩ ∧ cell m (fp + 2) = 4096 := by
  have s := sem_of_after' permute program m size_le h 2
  sem_simp at s
  exact ⟨s.2.2, s.1.2.2.2.symm⟩

/-- **A valid execution's first frame**: `main` lays down its constants and calls for the address
of the node's region, which is `4096`; the run goes on in `main`'s frame. -/
theorem start {publicInput : List F} {e : Execution} (h : e.Valid permute program publicInput) :
    (∃ d, After permute program e.memory e.steps d ⟨45289, e.fp⟩)
      ∧ cell e.memory (cell e.memory (e.fp + 6) + 2) = 4096 := by
  have s := sem_of_after permute program e.memory size_le _ 69 _ _ _
    (after_of_valid permute program h)
  sem_simp at s
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, ⟨-, -, e66⟩, ⟨-, -, e67⟩, -, s⟩ := s
  obtain ⟨s, e2⟩ := info_address_spec permute e.memory s
  rw [e66.2, e67.2] at s
  exact ⟨⟨_, s⟩, e2⟩

end ZkGuest.Node
