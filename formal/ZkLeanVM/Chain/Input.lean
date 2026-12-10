module

public import ZkLeanVM.Terminal.Grouped

@[expose] public section

/-!
# The terminal verifier's input for a node

What the terminal verifier is given for a terminal node, built from two claims and what the
node states (`rec_aggregation/src/binary_recursion.rs`:
`verify_terminal_binary_node_fixed_programs_inner`): the statements on the fixed commitment
(`nodeStatements`) and the public region (`nodeRegion`). `terminal-check` compares them with
what the Rust builds.
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

/-- A claim of a program: a point, and the value there of its bytecode's polynomial. -/
abbrev BClaim : Type := List EF × EF

/-- `SparseStatement::dense`. -/
def denseStatement (point : List EF) (value : EF) : SparseStatement :=
  { totalNumVariables := point.length, point := point, values := [(0, value)] }

/-- **The statements on the fixed commitment** (`terminal_c1_public_statements`): the claim of
the two step programs as one, at the first table, and the claim of the lift, at the second. -/
def nodeStatements (N : Nat) (spark lift : BClaim) : List SparseStatement :=
  [denseStatement (List.replicate (N - spark.1.length - 1) 0 ++ 0 :: spark.1) spark.2,
   denseStatement (List.replicate (N - lift.1.length - 2) 0 ++ 1 :: 0 :: lift.1) lift.2]

/-- A claim as cells (`flatten_bytecode_claim`), to a multiple of 8. -/
def flatClaim (c : BClaim) : List F :=
  let l := (c.1 ++ [c.2]).flatMap EF.toList
  l ++ List.replicate ((8 - l.length % 8) % 8) 0

/-- **The public region** (`terminal_binary_node_public_memory`): the node's domain, the
lift's claim, the capacity the lifts are read under, the claim of the two step programs, and
what the node states. -/
def nodeRegion (lift spark : BClaim) (cap root : List F) : Region :=
  ⟨4096, [0x4e4f4431, 2, 0, 0, 0, 0, 0, 0].map natToF ++ flatClaim lift ++ cap ++ flatClaim spark
    ++ root⟩

end ZkLeanVM.Chain
