module

public import Guest.Node.Code
public import LeanVM.Guest.Precompile

@[expose] public section

/-!
# The node's program: its first steps

The terminal node's program as the Rust compiled it (`Code.lean`, written by
`./check-all.sh guest`; `2^17` instructions), read by `Guest.Sem`. Here its first frame: the
constants `main` lays down, and its first call, for the address of the node's region
(`start`).
-/

namespace Guest.Node

open LeanVMStatement LeanVM LeanVM.Guest

variable (permute : List F → List F) (m : Memory) {k : Caps}

theorem size_le : (program k).code.size ≤ P := by
  rw [size_eq]
  decide

/-- `terminal_node_info_address()`: returns to its caller with `4096`. -/
theorem info_address_spec {n d : ℕ} {fp : F} (h : After permute (program k) m n d ⟨40635, fp⟩) :
    After permute (program k) m n (d + 2) ⟨cell m fp, cell m (fp + 1)⟩ ∧ cell m (fp + 2) = 4096 := by
  have s := sem_of_after' permute (program k) m size_le h 2
  sem_simp at s
  sem_split s
  exact ⟨s, e0.symm⟩

/-- **`main`'s first frame**: it lays down the constants, of which zero and one as extension
elements at `8` and `32` and thirty-two ones from `37`, and calls for the address of the node's
region, `4096`. -/
theorem start {publicInput : List F} {e : Execution} (h : e.Valid permute (program k) publicInput) :
    (∃ d, After permute (program k) e.memory e.steps d ⟨45289, e.fp⟩)
      ∧ cell e.memory (cell e.memory (e.fp + 6) + 2) = 4096
      ∧ ef e.memory 8 = 0 ∧ ef e.memory 32 = 1
      ∧ ∀ i < 32, cell e.memory (37 + natToF i) = 1 := by
  have s := sem_of_after permute (program k) e.memory size_le _ 69 _ _ _
    (after_of_valid permute (program k) h)
  sem_simp at s
  sem_split s
  obtain ⟨s, e4096⟩ := info_address_spec permute e.memory s
  rw [e66, e67] at s
  rw [← e1] at e2 e3 e4 e5 e6
  rw [← e27] at e28 e29 e30 e31 e32
  rw [← e33] at e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 e54 e55 e56 e57 e58 e59 e60 e61 e62 e63 e64 e65
  refine ⟨⟨_, s⟩, e4096, ?_, ?_, ?_⟩
  · simp only [ef, e2, e3, e4, e5, e6]
    rfl
  · simp only [ef, e28, e29, e30, e31, e32]
    rfl
  · intro i hi
    interval_cases i
    exacts [e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e62, e63, e64, e65]

end Guest.Node
