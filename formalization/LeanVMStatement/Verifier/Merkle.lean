module

public import LeanVMStatement.Verifier.Transcript

@[expose] public section

/-!
# Merkle paths (Poseidon)

A leaf is hashed by the overwrite sponge, its chunks of 8 taken last to first; two digests are
compressed by one permutation with the input added (`merkle_verify_path`, `sponge_hash`,
`poseidon16_compress` in the Python reference; `hash_slice_rtl`, `compress` in
`leanvm/crates/backend/symetric`).
-/

namespace LeanVMStatement.Verifier

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

/-- The chunks of 8 of a list. -/
def chunks8 (xs : List F) : List (List F) :=
  if _h : xs.length ≤ rate then (if xs.isEmpty then [] else [xs])
  else xs.take rate :: chunks8 (xs.drop rate)
termination_by xs.length
decreasing_by simp [rate] at *; omega

/-- Traverse each bytecode cell once. Computing the length of every remaining
suffix would make chunking quadratic on the compiled reader programs. -/
def chunks8.reverseAux : List F → List (List F) → List (List F)
  | [], acc => acc.reverse
  | x :: xs, acc => chunks8.reverseAux (xs.drop (rate - 1)) ((x :: xs.take (rate - 1)) :: acc)
termination_by xs _ => xs.length
decreasing_by simp; omega

private theorem chunks8.reverseAux_eq (xs : List F) (acc : List (List F)) :
    chunks8.reverseAux xs acc = acc.reverse ++ chunks8 xs := by
  induction xs, acc using chunks8.reverseAux.induct with
  | case1 acc => rw [chunks8.reverseAux, chunks8]; simp [rate]
  | case2 x xs acc ih =>
    rw [chunks8.reverseAux, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    conv => rhs; rw [chunks8]
    split
    · rename_i small
      have le : xs.length ≤ rate - 1 := by simp only [List.length_cons] at small; omega
      rw [List.take_of_length_le le, List.drop_eq_nil_of_le le, chunks8]
      rfl
    · rfl

def chunks8TR (xs : List F) : List (List F) := chunks8.reverseAux xs []

@[csimp] theorem chunks8_eq_chunks8TR : chunks8 = chunks8TR := by
  funext xs
  exact (chunks8.reverseAux_eq xs []).symm

/-- The overwrite sponge on chunks of 8: the capacity starts as the number of elements. -/
def spongeHash (chunks : List (List F)) : VerifierM m (List F) := do
  let total := (chunks.map List.length).foldl (· + ·) 0
  require (total % rate == 0 && total > 0)
  let start := natToF total :: List.replicate (capacity - 1) 0 ++ List.replicate rate 0
  let full ← chunks.foldlM
    (fun (full : List F) chunk => (π (full.take capacity ++ chunk) : m (List F))) start
  pure (full.drop capacity)

/-- Two digests to one: the first 8 elements of the permutation of both, plus the input. -/
def compress (left right : List F) : VerifierM m (List F) := do
  let input := left ++ right
  let permuted ← (π input : m (List F))
  pure ((List.zipWith (· + ·) permuted input).take 8)

/-- Rejects unless `opening` opens the leaf at `index` of the tree of height `logHeight` with
root `root`. A sibling is a digest, 8 elements (an array of 8 in the Rust): a longer one would
push the digest it is compressed with out of the permutation's input. -/
def merkleVerifyPath (root : List F) (logHeight index : Nat) (opening : MerkleOpening) :
    VerifierM m Unit := do
  require (opening.path.length == logHeight)
  require (opening.path.all (·.length == 8))
  let leaf ← spongeHash π (chunks8 opening.leafData).reverse
  let (current, _) ← opening.path.foldlM
    (fun (acc : List F × Nat) sibling => do
      let (current, index) := acc
      let next ← if index % 2 = 0 then compress π current sibling else compress π sibling current
      pure (next, index / 2))
    (leaf, index)
  require (root == current)

end

end LeanVMStatement.Verifier
