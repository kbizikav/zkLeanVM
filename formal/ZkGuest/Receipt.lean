module

public import ZkLeanVM.Guest.Precompile

@[expose] public section

/-!
# The addresses read by the compiled transcript operations

An equality of `cells` alone would also refer to the unconstrained part
of a memory. Each permutation checks the addresses of the next chunk.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM.Guest

variable {π : List F → List F} {m : Memory}

theorem inN_append {a : F} {n k : ℕ} (left : InN m a n)
    (right : InN m (a + natToF n) k) : InN m a (n + k) := by
  intro i hi
  by_cases h : i < n
  · exact left i h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [natToF_add, ← add_assoc]
  exact right j (by omega)

theorem absorbed_in_bounds {k : ℕ} {s tp c : F}
    (h : Absorbs π m k s tp c) : InN m tp (8 * k) := by
  induction k generalizing s tp c with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact inN_append h.1.2.2.1 (ih h.2)

def Receipt (π : List F → List F) (m : Memory) (k : ℕ) (fs new tp : F) : Prop :=
  Received π m k fs new tp ∧ InN m tp (8 * k)

def CommitmentRead (π : List F → List F) (m : Memory) (k : ℕ)
    (fs new root points evals : F) : Prop :=
  Committed π m k fs new root points evals ∧ InN m root 8 ∧ InN m evals (8 * ((5 * k + 7) / 8))

end ZkGuest
