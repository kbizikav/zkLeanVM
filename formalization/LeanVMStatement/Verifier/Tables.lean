module

public import LeanVMStatement.Poseidon
public import LeanVMStatement.Verifier.Logup
public import LeanVMStatement.Verifier.PoseidonAirConstants

@[expose] public section

/-!
# The three tables' AIR constraints

The constraints of the execution, extension-operation and Poseidon tables, in the order the Rust
asserts them (`leanvm/crates/lean_vm/src/tables/{execution/air.rs,extension_op/air.rs,
poseidon/mod.rs}`), as functions of the column evaluations. Each list starts with the precompile
bus's two virtual columns, its multiplicity and its tuple's fingerprint, which are no constraints:
the sumcheck's claim gives their sums. Transcribed from the Python reference
(`eval_air_execution_table`, `eval_air_extension_table`, `eval_air_poseidon16_table`).
-/

namespace LeanVMStatement.Verifier

/-- A natural number as an extension-field constant. -/
def const (n : Nat) : EF := EF.ofBase (natToF n)

/-- The precompile bus's virtual columns: the multiplicity, and the tuple's fingerprint. -/
def busColumns (multiplicity domainSep : EF) (data betaEq : List EF) : List EF :=
  [multiplicity, fingerPrint domainSep data betaEq]

/-- The execution table (20 columns; next-row values of `pc` and `fp`). -/
def executionConstraints (flat next betaEq : List EF) : List EF :=
  let col (i : Nat) := flat.getD i 0
  let pc := col 0
  let fp := col 1
  let addrA := col 2
  let addrB := col 3
  let addrC := col 4
  let valueA := col 5
  let valueB := col 6
  let valueC := col 7
  let operandA := col 8
  let operandB := col 9
  let operandC := col 10
  let flagA := col 11
  let flagB := col 12
  let flagC := col 13
  let flagCFp := col 14
  let flagAbFp := col 15
  let flagMul := col 16
  let flagJump := col 17
  let aux1 := col 18
  let aux2 := col 19
  let nextPc := next.getD 0 0
  let nextFp := next.getD 1 0
  -- nu = flag · operand + (1 - flag - flagFp) · value + flagFp · (fp + operand)
  let nfa := 1 - flagA - flagAbFp
  let nfb := 1 - flagB - flagAbFp
  let nfc := 1 - flagC - flagCFp
  let nuA := flagA * operandA + nfa * valueA + flagAbFp * (fp + operandA)
  let nuB := flagB * operandB + nfb * valueB + flagAbFp * (fp + operandB)
  let nuC := flagC * operandC + nfc * valueC + flagCFp * (fp + operandC)
  -- aux1 is 0, 1 (add) or 2 (deref); (P + 1) / 2 is the inverse of 2.
  let flagAdd := aux1 * const 2 - aux1 * aux1
  let flagDeref := aux1 * (aux1 - 1) * const ((P + 1) / 2)
  let flagPrecompile := 1 - flagAdd - flagMul - flagDeref - flagJump
  let jumping := flagJump * nuA
  let notJumping := 1 - jumping
  busColumns flagPrecompile aux2 [nuA, nuB, nuC] betaEq ++
  [ nfa * (addrA - (fp + operandA)),
    nfb * (addrB - (fp + operandB)),
    nfc * (addrC - (fp + operandC)),
    flagAdd * (nuB - (nuA + nuC)),
    flagMul * (nuB - nuA * nuC),
    flagDeref * (addrB - (valueA + operandB)),
    flagDeref * (valueB - nuC),
    jumping * (nuA - 1),
    jumping * (nextPc - nuB),
    jumping * (nextFp - nuC),
    notJumping * (nextPc - (pc + 1)),
    notJumping * (nextFp - fp) ]

/-- The product modulo `X^5 + X^2 - 1` of two elements given by coordinates that are themselves
field elements (the columns' evaluations). -/
def quinticMul (a b : List EF) : List EF :=
  let a (i : Nat) := a.getD i 0
  let b (i : Nat) := b.getD i 0
  let d0 := a 0 * b 0
  let d1 := a 0 * b 1 + a 1 * b 0
  let d2 := a 0 * b 2 + a 1 * b 1 + a 2 * b 0
  let d3 := a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0
  let d4 := a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0
  let d5 := a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1
  let d6 := a 2 * b 4 + a 3 * b 3 + a 4 * b 2
  let d7 := a 3 * b 4 + a 4 * b 3
  let d8 := a 4 * b 4
  [d0 + d5 - d8, d1 + d6, d2 - d5 + d7 + d8, d3 - d6 + d8, d4 - d7]

/-- The extension-operation table (29 columns; next-row values of the first 13). -/
def extensionConstraints (flat next betaEq : List EF) : List EF :=
  let col (i : Nat) := flat.getD i 0
  let slice (xs : List EF) (start : Nat) := (List.range 5).map fun k => xs.getD (start + k) 0
  let range5 := List.range 5
  let flagBe := col 0
  let flagStart := col 1
  let len := col 2
  let flagAdd := col 3
  let flagDot := col 4
  let flagEq := col 5
  let idxA := col 6
  let idxB := col 7
  let acc := slice flat 8
  let idxR := col 13
  let vA := slice flat 14
  let vB := slice flat 19
  let res := slice flat 24
  let flagBeNext := next.getD 0 0
  let flagStartNext := next.getD 1 0
  let lenNext := next.getD 2 0
  let flagAddNext := next.getD 3 0
  let flagDotNext := next.getD 4 0
  let flagEqNext := next.getD 5 0
  let idxANext := next.getD 6 0
  let idxBNext := next.getD 7 0
  let accNext := slice next 8
  let aux2 := flagBe * const 4 + flagAdd * const 8 + flagDot * const 16 + flagEq * const 32
    + len * const 64
  let isEe := 1 - flagBe
  let notStartNext := 1 - flagStartNext
  let vATilde := range5.map fun k => if k = 0 then vA.getD 0 0 else vA.getD k 0 * isEe
  let accTail := accNext.map (· * notStartNext)
  let vAvB := quinticMul vATilde vB
  let nth (xs : List EF) (k : Nat) := xs.getD k 0
  -- eq: acc = (2 vA vB - vA - vB + 1) · (the tail, or 1 at a group's end)
  let eEq := range5.map fun k =>
    nth vAvB k + nth vAvB k - nth vATilde k - nth vB k + (if k = 0 then 1 else 0)
  let accTailOrOne := range5.map fun k =>
    if k = 0 then nth accNext 0 * notStartNext + flagStartNext else nth accNext k * notStartNext
  let eqResult := quinticMul eEq accTailOrOne
  busColumns (flagStart * (flagAdd + flagDot + flagEq)) aux2 [idxA, idxB, idxR] betaEq ++
  [flagBe, flagStart, flagAdd, flagDot, flagEq].map (fun x => x * (1 - x)) ++
  range5.map (fun k => (nth acc k - (nth vATilde k + nth vB k + nth accTail k)) * flagAdd) ++
  range5.map (fun k => (nth acc k - (nth vAvB k + nth accTail k)) * flagDot) ++
  range5.map (fun k => (nth acc k - nth eqResult k) * flagEq) ++
  range5.map (fun k => (nth acc k - nth res k) * flagStart) ++
  [ notStartNext * (len - (lenNext + 1)),
    notStartNext * (flagBe - flagBeNext),
    notStartNext * (flagAdd - flagAddNext),
    notStartNext * (flagDot - flagDotNext),
    notStartNext * (flagEq - flagEqNext),
    notStartNext * (idxANext - idxA - (flagBe + isEe * const 5)),
    notStartNext * (idxBNext - idxB - const 5),
    flagStartNext * (len - 1) ]

namespace PoseidonAir

def cube (x : EF) : EF := x * x * x

def row (r : List Nat) : List EF := r.map const

/-- The circulant MDS matrix times a state. -/
def mds (s : List EF) : List EF :=
  (List.range 16).map fun i =>
    sum ((List.range 16).map fun j => const (Poseidon.mdsColumn[(i + 16 - j) % 16]!) * s.getD j 0)

/-- One full round with round `r`'s constants. -/
def fullRound (s : List EF) (r : Nat) : List EF :=
  mds ((List.range 16).map fun i => cube (s.getD i 0 + const (Poseidon.roundConstants[16 * r + i]!)))

end PoseidonAir

open PoseidonAir in
/-- The Poseidon table (110 columns, no next-row value): the flags, then the permutation by pairs
of full rounds, the partial rounds on the sparse factors, and the outputs gated by the flags. -/
def poseidonConstraints (flat _next betaEq : List EF) : List EF := Id.run do
  let col (i : Nat) := flat.getD i 0
  let slice (start n : Nat) := (List.range n).map fun i => col (start + i)
  let multiplicity := col 0
  let nuB := col 1
  let nuC := col 2
  let flagOut4 := col 3
  let flagOut8 := col 4
  let flagLeft := col 5
  let offsetLeft := col 6
  let addrLeftLo := col 7
  let addrLeftHi := col 8
  let flagPermute := col 9
  let inputs := slice 10 16
  let outLo := slice 94 8
  let outHi := slice 102 8
  let domainSep := const 3 + flagPermute * const 2 + flagOut8 * const 4 + flagLeft * const 8
    + flagLeft * offsetLeft * const 16
  let notFlagLeft := 1 - flagLeft
  let nuA := addrLeftHi - notFlagLeft * const 4
  let mut cs : List EF := busColumns multiplicity domainSep [nuA, nuB, nuC] betaEq
  cs := cs ++ [multiplicity, flagOut4, flagOut8, flagLeft, flagPermute].map fun x => x * (1 - x)
  cs := cs ++
    [ flagPermute * flagOut4,
      flagOut8 * flagOut4,
      (1 - flagPermute) * (1 - flagOut8) * (1 - flagOut4),
      flagLeft * (offsetLeft - addrLeftLo),
      notFlagLeft * (nuA - addrLeftLo) ]
  let mut state := inputs
  -- The first four full rounds, two by two.
  for r in [0:2] do
    state := fullRound (fullRound state (2 * r)) (2 * r + 1)
    let post := slice (26 + 16 * r) 16
    cs := cs ++ List.zipWith (· - ·) state post
    state := post
  -- The partial rounds, on the sparse factors.
  state := List.zipWith (· + ·) state (row sparseFirstRoundConstants)
  state := sparseMI.map fun r => dotProduct state (row r)
  for r in [0:20] do
    let cubed := col (58 + r)
    cs := cs ++ [cube (state.headD 0) - cubed]
    let first := if r < 19 then cubed + const (sparseScalarRoundConstants.getD r 0) else cubed
    let rest := state.drop 1
    let v := row (sparseV.getD r [])
    state := dotProduct (first :: rest) (row (sparseFirstRow.getD r []))
      :: List.zipWith (fun x vi => x + first * vi) rest v
  -- The last four full rounds: two checked against columns, two against the outputs.
  state := fullRound (fullRound state 24) 25
  let post := slice 78 16
  cs := cs ++ List.zipWith (· - ·) state post
  state := fullRound (fullRound post 26) 27
  let notPermute := 1 - flagPermute
  let gateLo := 1 - flagOut4
  let gateHi := 1 - flagOut8 - flagOut4
  for i in [0:8] do
    -- A compression adds the input; a permutation does not.
    let value := state.getD i 0 + notPermute * inputs.getD i 0
    let low := value - outLo.getD i 0
    cs := cs ++ [if i < 4 then low else gateLo * low, gateHi * (state.getD (i + 8) 0 - outHi.getD i 0)]
  pure cs

/-- The execution table: the precompile bus (pushed), the bytecode lookup of the 12 instruction
columns and `pc`, and the three memory lookups. -/
def executionTable : Table where
  name := "execution"
  nColumns := 20
  buses := [{}, { domainSep := 2, cols := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0] },
    { domainSep := 1, cols := [2, 5] }, { domainSep := 1, cols := [3, 6] },
    { domainSep := 1, cols := [4, 7] }]
  pushes := true
  airDegree := 5
  nConstraints := 14
  nShift := 2
  maxLogHeight := 26
  constraints := executionConstraints

/-- The extension-operation table: the precompile bus (pulled), and five memory cells at each of
the two operands and the result. -/
def extensionTable : Table where
  name := "extension"
  nColumns := 29
  buses := [{}, { domainSep := 1, cols := [6, 14], nTerms := 5 },
    { domainSep := 1, cols := [7, 19], nTerms := 5 }, { domainSep := 1, cols := [13, 24], nTerms := 5 }]
  pushes := false
  airDegree := 6
  nConstraints := 35
  nShift := 13
  maxLogHeight := 22
  constraints := extensionConstraints

/-- The Poseidon table: the precompile bus (pulled), the 4 + 4 + 8 input cells and the 16 cells
at the result. -/
def poseidonTable : Table where
  name := "poseidon"
  nColumns := 110
  buses := [{}, { domainSep := 1, cols := [7, 10], nTerms := 4 },
    { domainSep := 1, cols := [8, 14], nTerms := 4 }, { domainSep := 1, cols := [1, 18], nTerms := 8 },
    { domainSep := 1, cols := [2, 94], nTerms := 16 }]
  pushes := false
  airDegree := 10
  nConstraints := 96
  nShift := 0
  maxLogHeight := 22
  constraints := poseidonConstraints

/-- The tables, in the order the proof lists their heights. -/
def tables : List Table := [executionTable, extensionTable, poseidonTable]

end LeanVMStatement.Verifier
