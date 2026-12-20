module

public import LeanVMStatement.Verifier.Pads

@[expose] public section

/-!
# The LogUp argument, as the verifier checks it

One sum of fractions over every bus: the memory, the bytecode, and each table's lookups and
precompile bus. A GKR for sums of fractions reduces "the sum is zero" to the numerator and
denominator polynomials at one point, which the verifier rebuilds from column evaluations it
reads. Transcribed from the Python reference (`verify_gkr_quotient`, `verify_logup`); the Rust is
`leanvm/crates/sub_protocols/src/{quotient_gkr/mod.rs,logup.rs}`.
-/

namespace LeanVMStatement.Verifier

/-- A bus interaction of a table. With no column it is the table's precompile bus, whose
numerator and denominator the proof gives; otherwise `nTerms` lookups with multiplicity 1 of
`(cols[0] + i, cols[1] + i, ...)` under `domainSep`, the columns after the first shifted by `i`
(a lookup of consecutive memory cells). -/
structure Bus where
  domainSep : Nat := 0
  cols : List Nat := []
  nTerms : Nat := 1

/-- A table: its shape, its buses (the precompile bus first), and its AIR constraints as a
function of the column evaluations (`flat`), the next-row evaluations of the first `nShift`
columns (`next`), and the bus challenge's `eq` table. -/
structure Table where
  name : String
  nColumns : Nat
  buses : List Bus
  /-- Whether the precompile bus pushes (the execution table) or pulls. -/
  pushes : Bool
  airDegree : Nat
  nConstraints : Nat
  nShift : Nat
  maxLogHeight : Nat
  constraints : (flat next betaEq : List EF) → List EF

def Table.nBusInteractions (t : Table) : Nat := (t.buses.map (·.nTerms)).foldl (· + ·) 0

/-- A bus tuple's fingerprint: its entries and its domain separator against the `eq` table. -/
def fingerPrint (domainSep : EF) (data betaEq : List EF) : EF :=
  dotProduct betaEq data + betaEq.getLastD 0 * domainSep

/-- Tables with their log heights, tallest first, by name on ties. -/
def sortTablesByHeight (tables : List (Table × Nat)) : List (Table × Nat) :=
  tables.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1.name ≤ b.1.name)

/-- What the LogUp verifier hands on: the memory, memory-multiplicity and bytecode-multiplicity
evaluations, each table's precompile numerator and denominator, the point, and each table's column
evaluations at it (column index, value). The values are field elements, or forms over the pads. -/
structure LogupClaims (V : Type) where
  memoryEval : V
  memoryAccEval : V
  bytecodeAccEval : V
  precompileNums : List V
  precompileDens : List V
  gkrPoint : List EF
  columnEvals : List (List (Nat × V))

/-- The number of fractions summed, and of the GKR's variables (`compute_total_logup_log_size`). -/
def logupNVars (logMemory logBytecode : Nat) (tables : List (Table × Nat)) : Nat :=
  let tallest := (tables.map (·.2)).foldl max 0
  log2Ceil (2 ^ logMemory + max (2 ^ logBytecode) (2 ^ tallest)
    + (tables.map fun (t, h) => t.nBusInteractions * 2 ^ h).foldl (· + ·) 0)

/-- The columns a bus's lookup `i` reads. -/
def Bus.columnsAt (bus : Bus) (i : Nat) : List Nat :=
  match bus.cols with
  | [] => []
  | first :: rest => first :: rest.map (· + i)

/-- What the evaluations the prover sends (`next n` reads `n` of them) say the two GKR claims at
`gkrPoint` are: the claims handed on, then the numerators' and the denominators' value. Linear in
the evaluations, so it runs on values and on forms alike (`logup_claims`). `gamma` is the
denominators' challenge, `beta` the tuple challenge with `eq` table `betaEq`; `tables` come with
their log heights, in declaration order. -/
def logupClaims {V : Type} [LinearValue V] {n : Type → Type} [Monad n] [Alternative n]
    (next : Nat → n (List V)) (gamma : EF) (beta betaEq : List EF) (logMemory : Nat)
    (bytecode : List F) (tables : List (Table × Nat)) (gkrPoint : List EF) :
    n (LogupClaims V × V × V) := do
  let logInstr := 4
  let logBytecode := Nat.log2 bytecode.length - logInstr
  let sorted := sortTablesByHeight tables
  let tallest := (sorted.head?.map (·.2)).getD 0
  let nVars := logupNVars logMemory logBytecode tables
  let one : V := LinearValue.const 1
  let add := LinearValue.addScaled (V := V)
  let next1 : n V := do
    match ← next 1 with
    | [v] => pure v
    | _ => failure
  -- acc + pref · (gamma - fingerPrint domainSep data), each datum a constant plus a value
  let addDenominator (acc : V) (pref domainSep : EF) (data : List (EF × Option V)) : V :=
    (List.zip betaEq data).foldl
      (fun acc (b, (_, value)) => match value with
        | some value => add acc (0 - pref * b) value
        | none => acc)
      (add acc (pref * (gamma - fingerPrint domainSep (data.map (·.1)) betaEq)) one)
  let prefAt (offset logHeight : Nat) : EF :=
    eqAtIndex gkrPoint (offset >>> logHeight) (nVars - logHeight)
  let mut num : V := LinearValue.const 0
  let mut den : V := LinearValue.const 0
  -- The memory.
  let memoryPoint := lastN gkrPoint logMemory
  let memoryAccEval ← next1
  let memoryEval ← next1
  num := add num (0 - prefAt 0 logMemory) memoryAccEval
  den := addDenominator den (prefAt 0 logMemory) 1 [(mleOfIndex memoryPoint, none), (0, some memoryEval)]
  let mut offset := 2 ^ logMemory
  -- The bytecode, padded to the tallest table.
  let logBytecodePadded := max logBytecode tallest
  let bytecodePoint := lastN gkrPoint logBytecode
  let bytecodeAccEval ← next1
  let bytecodeEval := evalMultilinearByEvals (bytecode.map EF.ofBase)
    (bytecodePoint ++ lastN beta logInstr)
  let correction := prod ((beta.take (beta.length - logInstr)).map (1 - ·))
  let bytecodeFingerPrint := bytecodeEval * correction
    + mleOfIndex bytecodePoint * betaEq.getD 12 0 + betaEq.getLastD 0 * EF.ofBase 2
  num := add num (0 - prefAt offset logBytecode) bytecodeAccEval
  den := add den
    (prefAt offset logBytecode * (gamma - bytecodeFingerPrint)
      + prefAt offset logBytecodePadded
        * mleOfZerosThenOnes (2 ^ logBytecode) (lastN gkrPoint logBytecodePadded))
    one
  offset := offset + 2 ^ logBytecodePadded
  -- The tables: their sections are laid out tallest first.
  let mut tableOffsets : List (String × Nat) := []
  for (t, h) in sorted do
    tableOffsets := tableOffsets ++ [(t.name, offset)]
    offset := offset + t.nBusInteractions * 2 ^ h
  let finalOffset := offset
  let mut precompileNums : List V := []
  let mut precompileDens : List V := []
  let mut columnEvals : List (List (Nat × V)) := []
  for (t, h) in tables do
    offset := ((tableOffsets.find? (·.1 == t.name)).map (·.2)).getD 0
    let mut known : List (Nat × V) := []
    for bus in t.buses do
      if bus.cols.isEmpty then
        let numerator ← next1
        let denominator ← next1
        precompileNums := precompileNums ++ [numerator]
        precompileDens := precompileDens ++ [denominator]
        num := add num (prefAt offset h) numerator
        den := add den (prefAt offset h) denominator
        offset := offset + 2 ^ h
      else
        for i in [0:bus.nTerms] do
          -- the columns not yet read are read
          let cols := bus.columnsAt i
          let missing := cols.filter fun c => !(known.any (·.1 == c))
          let read ← next missing.length
          known := known ++ List.zip missing read
          let values := cols.map fun c => (known.find? (·.1 == c)).map (·.2)
          -- the address column is shifted by the lookup's index
          let data := values.zipIdx.map fun (value, k) =>
            (if k = 0 then EF.ofBase (natToF i) else 0, value)
          num := add num (prefAt offset h) one
          den := addDenominator den (prefAt offset h) (EF.ofBase (natToF bus.domainSep)) data
          offset := offset + 2 ^ h
    columnEvals := columnEvals ++ [known]
  den := add den (mleOfZerosThenOnes finalOffset gkrPoint) one
  pure ({ memoryEval, memoryAccEval, bytecodeAccEval, precompileNums, precompileDens, gkrPoint,
          columnEvals }, num, den)

/-- `Σ_i n_i Π_{j ≠ i} d_j`, of the numerators then the denominators: zero exactly when the
fractions sum to zero, for nonzero denominators (`top_numerator`). -/
def topNumerator (values : List EF) : EF :=
  let half := values.length / 2
  let nums := values.take half
  let dens := values.drop half
  sum (nums.zipIdx.map fun (numerator, i) =>
    numerator * prod (dens.zipIdx.filterMap fun (d, j) => if j = i then none else some d))

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

/-- The GKR for a sum of `2^nVars` fractions: the sum, the point, and the numerator and
denominator claims at it. The top layer (32 fractions) is read in full. -/
def verifyGkrQuotient (nVars : Nat) : VerifierM m (EF × List EF × EF × EF) := do
  require (nVars > 5)
  let nums ← nextEFs π 32
  let dens ← nextEFs π 32
  require (dens.all (· != 0))
  let quotient := sum (List.zipWith (fun n d => n * d.inv) nums dens)
  let mut point ← sampleEFs π 5
  let mut claimNum := evalMultilinearByEvals nums point
  let mut claimDen := evalMultilinearByEvals dens point
  for layerVars in [5:nVars] do
    duplex π
    let alpha ← sampleEF π
    let (scPoint, scValue) ← verifySumcheck π (claimNum + alpha * claimDen) layerVars 3 0
    let scPoint := scPoint.reverse
    match ← nextEFs π 4 with
    | [nl, nr, dl, dr] =>
      require (scValue == eqPoly point scPoint * (alpha * dl * dr + nl * dr + nr * dl))
      let beta ← sampleEF π
      claimNum := (1 - beta) * nl + beta * nr
      claimDen := (1 - beta) * dl + beta * dr
      point := scPoint ++ [beta]
    | _ => failure
  pure (quotient, point, claimNum, claimDen)

/-- Rejects unless the buses balance: the claims handed on. -/
def verifyLogup (gamma : EF) (beta betaEq : List EF) (logMemory : Nat) (bytecode : List F)
    (tables : List (Table × Nat)) : VerifierM m (LogupClaims EF) := do
  let nVars := logupNVars logMemory (Nat.log2 bytecode.length - 4) tables
  let (quotient, gkrPoint, claimNum, claimDen) ← verifyGkrQuotient π nVars
  require (quotient == 0)
  let (claims, num, den) ← logupClaims (nextEFs π) gamma beta betaEq logMemory bytecode tables gkrPoint
  require (num == claimNum && den == claimDen)
  pure claims

/-- The masked GKR (`verify_gkr_quotient_zk`): the form of the top layer's numerator, the point,
and the forms of the two claims there. The top layer's fractions are opened on a line, and so
are each layer's four evaluations; each layer's sumcheck is masked. No denominator is tested for
zero: the numerator of the sum is. -/
def verifyGkrQuotientZk (nVars : Nat) : ZkM m (Affine × List EF × Affine × Affine) := do
  let (forms, numerator) ← line π 64 32 topNumerator
  let mut point ← (sampleEFs π 5 : VerifierM m (List EF))
  let atPoint (forms : List Affine) := Affine.combine (List.zip (evalEq point) forms)
  let mut num := atPoint (forms.take 32)
  let mut den := atPoint (forms.drop 32)
  for layerVars in [5:nVars] do
    let alpha ← (do duplex π; sampleEF π : VerifierM m EF)
    let (scPoint, summand) ← zkSumcheck π layerVars 3 (Affine.combine [(1, num), (alpha, den)])
    let scPoint := scPoint.reverse
    let (inner, constraint) ← line π 4 2 fun v =>
      alpha * v.getD 2 0 * v.getD 3 0 + (v.getD 0 0 * v.getD 3 0 + v.getD 1 0 * v.getD 2 0)
    let beta ← (sampleEF π : VerifierM m EF)
    assertZero (Affine.combine [(1, summand), (0 - eqPoly point scPoint, constraint)])
    let atBeta (l : Nat) := Affine.combine
      [(1 - beta, inner.getD l (.const 0)), (beta, inner.getD (l + 1) (.const 0))]
    num := atBeta 0
    den := atBeta 2
    point := scPoint ++ [beta]
  pure (numerator, point, num, den)

/-- `verifyLogup` on a masked proof: the checks become forms that must vanish. -/
def verifyLogupZk (gamma : EF) (beta betaEq : List EF) (logMemory : Nat) (bytecode : List F)
    (tables : List (Table × Nat)) : ZkM m (LogupClaims Affine) := do
  let nVars := logupNVars logMemory (Nat.log2 bytecode.length - 4) tables
  let (top, gkrPoint, claimNum, claimDen) ← verifyGkrQuotientZk π nVars
  assertZero top
  let (claims, num, den) ← logupClaims (fun n => (List.range n).mapM fun _ => readSealed π) gamma beta
    betaEq logMemory bytecode tables gkrPoint
  assertZero (Affine.combine [(1, num), (0 - 1, claimNum)])
  assertZero (Affine.combine [(1, den), (0 - 1, claimDen)])
  pure claims

end

end LeanVMStatement.Verifier
