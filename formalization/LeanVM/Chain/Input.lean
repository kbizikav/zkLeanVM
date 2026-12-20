module

public import LeanVM.Terminal.Grouped
public import LeanVMStatement.Encoding

@[expose] public section

/-!
# The terminal verifier's input for a node

What the terminal verifier is given for a terminal node, built from two claims and what the
node states (`rec_aggregation/src/binary_recursion.rs`:
`verify_terminal_binary_node_fixed_programs_inner`): the statements on the fixed commitment
(`nodeStatements`) and the public region (`nodeRegion`). `terminal-check` compares them with
what the Rust builds.
-/

namespace LeanVM.Chain

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Terminal

/-- A claim of a program: a point, and the value there of its bytecode's polynomial. -/
abbrev BClaim : Type := List EF × EF

/-- A program's table, in the extension. -/
def progTable (P : Program) : List EF := P.bytecode.map EF.ofBase

theorem length_progTable (P : Program) : (progTable P).length = P.bytecode.length := by
  simp [progTable]

/-- **A claim of a program is true**: its point is of the table's size, and its value is the
table's multilinear extension there. -/
def trueOf (P : Program) (c : BClaim) : Prop :=
  P.bytecode.length = 2 ^ c.1.length ∧ evalMultilinearByEvals (progTable P) c.1 = c.2

/-- A claim of a step program as one of the two as one: at 0 or 1, then its point. -/
def halfClaim (i : Fin 2) (c : BClaim) : BClaim := ((if i = 0 then 0 else 1) :: c.1, c.2)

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

end LeanVM.Chain
