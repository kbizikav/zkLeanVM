module

public import ZkLeanVM.Chain.Table

@[expose] public section

/-!
# The terminal error

`nodeError N bytecodeLog capLength Q` bounds acceptance without a Node witness for a
prover whose hash queries cost at most `Q`, the computation of the fixed tree included.
It is an upper bound, not a measurement of a prover.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM.Whir ZkLeanVM.Fs ZkLeanVM.Terminal

noncomputable def nodeError (N bytecodeLog capLength Q : ℕ) : ℚ :=
  let n := Q + nodeQV N bytecodeLog capLength nodeCW
  (n : ℚ) * (kfsDelta (1 / 2 ^ nodeBits) n + nodeT N bytecodeLog capLength nodeCW / 256 ^ 30)

/-- Only the terminal term of the bound. This interval is for the formula,
not for the success probability of any particular prover. -/
theorem nodeError_40 :
    1 / 2 ^ 62 < nodeError 23 17 8 (2 ^ 40) ∧ nodeError 23 17 8 (2 ^ 40) < 1 / 2 ^ 61 := by
  decide +kernel

end ZkLeanVM.Chain
