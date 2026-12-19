module

public import ZkGuest.ReaderLeaf

@[expose] public section

/-! Memory supplies the leaf and sibling digests in verifier order. The low bits select both the path and the query point. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {a root leaf point w : F} {H n : ℕ}

private def compressLevel (acc : List F × ℕ) (sib : List F) : VerifierM Id (List F × ℕ) := do
  let next ← if acc.2 % 2 = 0 then Verifier.compress Poseidon.permute acc.1 sib
    else Verifier.compress Poseidon.permute sib acc.1
  pure (next, acc.2 / 2)

private theorem path_fold (xs : List (List F)) (start : List F × ℕ) :
    xs.foldlM compressLevel start = pure (xs.foldl (level Poseidon.permute) start) := by
  have level_eq (acc : List F × ℕ) (sib : List F) :
      compressLevel acc sib = pure (level Poseidon.permute acc sib) := by
    unfold compressLevel level
    split <;> rfl
  rw [show compressLevel = fun acc sib => pure (level Poseidon.permute acc sib)
      from funext fun a => funext (level_eq a), List.foldlM_pure]

theorem merkle_path {index : ℕ} {digest path : F} (positive : 0 < n)
    (h : Leaf Poseidon.permute m n (natToF (8 * n) :: List.replicate 7 0) leaf digest)
    (climb : Climbed Poseidon.permute m H index digest path root) :
    merkleVerifyPath (m := Id) Poseidon.permute (cells m root 8) H index
      ⟨cells m leaf (8 * n), siblings m path H⟩ = pure () := by
  have sizes : (siblings m path H).all (·.length == 8) = true := by simp [siblings, length_cells]
  have up := climb.2 0
  rw [Nat.mul_zero, Nat.add_zero] at up
  simp only [merkleVerifyPath, length_siblings, beq_self_eq_true, sizes, leaf_hash positive h,
    show (require true : VerifierM Id Unit) = pure () from rfl, pure_bind]
  erw [path_fold _ (cells m digest 8, index)]
  rw [pure_bind, ← up, beq_self_eq_true]
  rfl

def readOpening (m : Memory) (leaf : F) (width height : ℕ) : MerkleOpening :=
  ⟨cells m leaf width, siblings m (siblingStart leaf width) height⟩

theorem opened_path (positive : 0 < n) (gen : w = twoAdicGenerator H)
    (h : Opened Poseidon.permute m H n w (natToF (8 * n) :: List.replicate 7 0)
      root a leaf point) :
    point = (twoAdicGenerator H).pow (a.val % 2 ^ H) ∧
    merkleVerifyPath (m := Id) Poseidon.permute (cells m root 8) H (a.val % 2 ^ H)
      (readOpening m leaf (8 * n) H) = pure () := by
  obtain ⟨digest, hv, climb, val⟩ := h
  refine ⟨by rw [val, gen, F_pow_eq], ?_⟩
  exact merkle_path positive hv climb

end ZkGuest.Reader
