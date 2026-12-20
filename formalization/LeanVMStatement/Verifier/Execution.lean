module

public import LeanVMStatement.Verifier.Tables
public import LeanVMStatement.Verifier.ZkWhir

@[expose] public section

/-!
# The verifier of an execution proof

`verifyExecution`: whether a proof shows that a bytecode has a valid execution on a public input.
Transcribed from the Rust (`verify_execution_inner`,
`leanvm/crates/lean_prover/src/verify_execution.rs`) and, for the default mode, the Python
reference (`verify_execution`, `leanvm/crates/lean_prover/python-verifier/verifier.py`).

The Rust execution profile sets both `zkWhir` and `zkPiop` from `zk`. The formal model
also covers the hiding opening in isolation. Its modes use one Poseidon commitment:

* no profile: the default WHIR parameters, at the rate the proof names;
* a profile the application selects (`WhirExecutionProfile`), bound into the transcript;
* a profile with `zkWhir`: the commitment is opened with the hiding WHIR (`ZkWhir`);
* a profile with `zkWhir` and `zkPiop`: what the proof sends before the opening is masked as well
  (`Pads`).

Not here: the terminal modes (Keccak transcript, grouped LogUp, a second commitment) and a public
memory region.

The bytecode is given by its multilinear table, 16 cells an instruction (12 used). The WHIR
parameters for a rate and a number of variables are looked up in `whirConfig`, the caller's table
for the mode; a proof whose dimensions it does not cover is rejected.
-/

namespace LeanVMStatement.Verifier

/-- The transcript's domain separator (`SNARK_DOMAIN_SEP`). -/
def snarkDomainSep : List F :=
  [130704175, 1303721200, 493664240, 1035493700, 2063844858, 1410214009, 1938905908,
    1696767928].map natToF

/-- An application-selected WHIR configuration and proof mode (`WhirExecutionProfile`). -/
structure Profile where
  securityBits : Nat
  grindingBits : Nat
  firstFoldingFactor : Nat
  subsequentFoldingFactor : Nat
  rsDomainInitialReductionFactor : Nat
  maxNumVariablesToSendCoeffs : Nat
  logInvRate : Nat
  /-- The commitment is opened with the hiding WHIR. -/
  zkWhir : Bool := false
  /-- What the proof sends before the opening is masked. Needs `zkWhir`. -/
  zkPiop : Bool := false

namespace Profile

/-- The parameters bound into the transcript's first capacity, after a version tag. -/
def encoding (p : Profile) : List F :=
  [0x57500002, p.securityBits, p.grindingBits, p.firstFoldingFactor, p.subsequentFoldingFactor,
    p.rsDomainInitialReductionFactor, p.maxNumVariablesToSendCoeffs, p.logInvRate].map natToF

/-- `WhirExecutionProfile::validate`. -/
def valid (p : Profile) : Bool :=
  1 ≤ p.logInvRate && p.logInvRate ≤ 6
    && 1 ≤ p.securityBits && p.securityBits ≤ 121 && p.grindingBits < p.securityBits
    && p.grindingBits ≤ 30
    && 3 ≤ p.firstFoldingFactor && p.firstFoldingFactor ≤ 9
    && 3 ≤ p.subsequentFoldingFactor && p.subsequentFoldingFactor ≤ 9
    && 0 < p.rsDomainInitialReductionFactor
    && p.rsDomainInitialReductionFactor ≤ p.firstFoldingFactor
    && p.subsequentFoldingFactor - 1 ≤ p.maxNumVariablesToSendCoeffs
    && p.maxNumVariablesToSendCoeffs ≤ 10
    && (!p.zkPiop || p.zkWhir)

/-- A polynomial of `nVars` variables fits the folded two-adic domains
(`WhirExecutionProfile::validate_for_n_vars`, less what it says of the derived parameters,
which are the table's here). -/
def fits (p : Profile) (nVars : Nat) : Bool :=
  p.firstFoldingFactor + p.maxNumVariablesToSendCoeffs < nVars
    && nVars ≤ 24 + p.firstFoldingFactor
    && nVars + p.logInvRate
      ≤ 24 + min p.firstFoldingFactor (p.rsDomainInitialReductionFactor + p.subsequentFoldingFactor)

end Profile

/-- What a mode adds to the transcript before the public input (`zk_whir_mode_observation`,
`zk_piop_mode_observation`): a version tag and the mode's constants. -/
def zkWhirModeObservation : List F :=
  [0x5a4b5731, zkWhirEll, zkWhirMaskLogInvRate, 0, 0, 0, 0, 0].map natToF

/-- A pad is the multilinear extension of `2^zkPadVars` cells (`ZK_PAD_VARS`). -/
def zkPadVars : Nat := 3

def zkPiopModeObservation : List F := [0x5a4b5032, zkPadVars, 0, 0, 0, 0, 0, 0].map natToF

/-- The values a table's buses have the masked LogUp read sealed: two for the precompile bus, and
each column a lookup is the first to read. -/
def Table.sealedValues (t : Table) : Nat :=
  let precompile := (t.buses.filter (·.cols.isEmpty)).length
  let columns := (t.buses.flatMap fun bus => (List.range bus.nTerms).flatMap bus.columnsAt).eraseDups
  2 * precompile + columns.length

/-- The cells of the pad region, the last of the stacked polynomial: the pads a masked proof
spends at these sizes, `2^zkPadVars` cells each, rounded up to a power of two (`zk_pad_cells`). -/
def zkPadCells (logMemory logBytecode : Nat) (tables : List (Table × Nat)) : Nat :=
  let gkrVars := logupNVars logMemory logBytecode tables
  -- the top layer on a line, then per layer: a mask of degree 3 per round, a line of 4 and its
  -- 2 coefficients
  let gkr := 3 * 32 + ((List.range gkrVars).drop 5).foldl (fun sum n => sum + (4 * n + 6)) 0
  -- two memory values and a bytecode one, then the tables' sealed values
  let air := gkr + 3 + (tables.map (·.1.sealedValues)).foldl (· + ·) 0
  let degree := (tables.map (·.1.airDegree + 1)).foldl max 0
  let columns := (tables.map fun (t, _) => t.nColumns + t.nShift).foldl (· + ·) 0
  let tallest := (tables.map (·.2)).foldl max 0
  -- a mask per round of the AIR sumcheck, then the column evaluations on a line
  let pads := air + tallest * (degree + 1) + columns + degree - 1
  2 ^ log2Ceil (pads * 2 ^ zkPadVars)

/-- The sum the AIR sumcheck proves: the bus claims LogUp leaves, batched (`air_initial_sum`). -/
def airInitialSum {V : Type} [LinearValue V] (claims : LogupClaims V) (gamma : EF)
    (alphaPowers : List EF) : V := Id.run do
  let mut sum : V := LinearValue.const 0
  let mut offset := 0
  let mut index := 0
  for t in tables do
    let sign : EF := if t.pushes then 1 else 0 - 1
    let numerator := alphaPowers.getD offset 0
    let denominator := alphaPowers.getD (offset + 1) 0
    if let some n := claims.precompileNums[index]? then
      sum := LinearValue.addScaled sum (numerator * sign) n
    sum := LinearValue.addScaled sum (denominator * gamma) (LinearValue.const 1)
    if let some d := claims.precompileDens[index]? then
      sum := LinearValue.addScaled sum (0 - denominator) d
    offset := offset + t.nConstraints
    index := index + 1
  pure sum

/-- The AIR sumcheck's summand at its last point `scPoint`, from the column evaluations of every
table (in table order, each its columns then its shifted columns) (`air_final_value`). -/
def airFinalValue (withHeights : List (Table × Nat)) (gkrPoint scPoint betaEq alphaPowers : List EF)
    (colEvals : List EF) : EF := Id.run do
  let mut value : EF := 0
  let mut alphaOffset := 0
  let mut colOffset := 0
  for (t, h) in withHeights do
    let evals := (colEvals.drop colOffset).take (t.nColumns + t.nShift)
    let alphas := (alphaPowers.drop alphaOffset).take t.nConstraints
    let constraintEval :=
      dotProduct alphas (t.constraints (evals.take t.nColumns) (evals.drop t.nColumns) betaEq)
    let naturalPoint := (lastN scPoint h).reverse
    value := value
      + prod (scPoint.take (scPoint.length - h)) * eqPoly (lastN gkrPoint h) naturalPoint
        * constraintEval
    alphaOffset := alphaOffset + t.nConstraints
    colOffset := colOffset + t.nColumns + t.nShift
  pure value

/-- Column evaluations as statement values: `(colBase + column, value)`, by column. -/
def valuesAt {V : Type} (evals : List (Nat × V)) (colBase : Nat) : List (Nat × V) :=
  (evals.mergeSort fun a b => a.1 ≤ b.1).map fun (i, v) => (colBase + i, v)

/-- Every claim, as a statement on the stacked polynomial (memory, memory multiplicities, bytecode
multiplicities, then the tables' columns, tallest table first): the memory and bytecode claims,
the public input, the execution table's first and last program counters, and each table's column
evaluations at LogUp's point and at the AIR sumcheck's (`stacked_pcs_global_statements`).
`colEvals` is the AIR sumcheck's column evaluations, as `airFinalValue` takes them. -/
def globalStatements {V : Type} [LinearValue V] (stackedNVars logMemory bytecodeLogSize : Nat)
    (withHeights : List (Table × Nat)) (claims : LogupClaims V) (scPoint : List EF)
    (colEvals : List V) (publicMemoryPoint : List EF) (publicMemoryEval : EF) :
    List (Statement V) := Id.run do
  let gkrPoint := claims.gkrPoint
  let tallest := (withHeights.map (·.2)).foldl max 0
  let endingPc := 2 ^ bytecodeLogSize - 1
  let const (n : Nat) : V := LinearValue.const (EF.ofBase (natToF n))
  let mut statements : List (Statement V) :=
    [ { totalNumVariables := stackedNVars, point := lastN gkrPoint logMemory,
        values := [(0, claims.memoryEval), (1, claims.memoryAccEval)] },
      { totalNumVariables := stackedNVars, point := publicMemoryPoint,
        values := [(0, LinearValue.const publicMemoryEval)] },
      { totalNumVariables := stackedNVars, point := lastN gkrPoint bytecodeLogSize,
        values := [((2 * 2 ^ logMemory) >>> bytecodeLogSize, claims.bytecodeAccEval)] } ]
  let mut layoutOffsets : List (String × Nat) := []
  let mut layoutOffset := 2 * 2 ^ logMemory + 2 ^ max bytecodeLogSize tallest
  for (t, h) in sortTablesByHeight withHeights do
    layoutOffsets := layoutOffsets ++ [(t.name, layoutOffset)]
    layoutOffset := layoutOffset + t.nColumns * 2 ^ h
  let mut index := 0
  let mut colOffset := 0
  for (t, h) in withHeights do
    let tableOffset := ((layoutOffsets.find? (·.1 == t.name)).map (·.2)).getD 0
    let colBase := tableOffset >>> h
    -- The execution table's first and last program counters (`pc` is its first column).
    if t.name == "execution" then
      statements := statements ++
        [ { totalNumVariables := stackedNVars, point := [], values := [(tableOffset, const 0)] },
          { totalNumVariables := stackedNVars, point := [],
            values := [(tableOffset + 2 ^ h - 1, const endingPc)] } ]
    let evals := (colEvals.drop colOffset).take (t.nColumns + t.nShift)
    colOffset := colOffset + t.nColumns + t.nShift
    let indexed (values : List V) := values.zipIdx.map fun (v, i) => (i, v)
    let entries := [(lastN gkrPoint h, claims.columnEvals.getD index [], ([] : List (Nat × V))),
      ((lastN scPoint h).reverse, indexed (evals.take t.nColumns), indexed (evals.drop t.nColumns))]
    for (point, eqValues, nextValues) in entries do
      if !nextValues.isEmpty then
        statements := statements ++
          [{ totalNumVariables := stackedNVars, point, values := valuesAt nextValues colBase,
             isNext := true }]
      statements := statements ++
        [{ totalNumVariables := stackedNVars, point, values := valuesAt eqValues colBase }]
    index := index + 1
  pure statements

/-- A masked statement's public values: each form's constant. -/
def Statement.constants (s : Statement Affine) : SparseStatement :=
  { totalNumVariables := s.totalNumVariables, point := s.point, isNext := s.isNext,
    values := s.values.map fun (selector, form) => (selector, form.constant) }

/-- Which pad each value of a masked statement hides behind: the value is the evaluation it names
plus `coefficient · pad` (`zk_statement_corrections`). A public value hides behind none. -/
def statementCorrections (statements : List (Statement Affine)) : List (Option (Nat × EF)) :=
  statements.flatMap fun s => s.values.map fun (_, form) =>
    match form.pads with
    | [(pad, coeff)] => some (pad, 0 - coeff)
    | _ => none

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

/-- The verification, as a computation that fails on a rejection. -/
def verifyExecutionM (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Option Profile) (bytecode publicInput : List F) (proof : Proof) :
    VerifierM m Unit := do
  let zkWhir := profile.any (·.zkWhir)
  let zkPiop := profile.any (·.zkPiop)
  require (profile.all (·.valid))
  require (bytecode.length == 2 ^ Nat.log2 bytecode.length && 4 ≤ Nat.log2 bytecode.length)
  let bytecodeLogSize := Nat.log2 bytecode.length - 4
  require (publicInput.length == 8)
  -- The sponge starts from the bytecode's hash, so that a proof is bound to its bytecode, and
  -- from the profile.
  let bytecodeHash ← spongeHash π (chunks8 bytecode)
  let mut initialCapacity ← compress π bytecodeHash snarkDomainSep
  if let some profile := profile then
    initialCapacity ← compress π initialCapacity profile.encoding
  set (State.start initialCapacity proof)
  if zkWhir then observeMany π zkWhirModeObservation
  if zkPiop then observeMany π zkPiopModeObservation
  observeMany π publicInput
  let dims ← nextBaseScalars π (2 + tables.length)
  let logInvRate := (dims.getD 0 0).val
  let logMemory := (dims.getD 1 0).val
  let heights := (dims.drop 2).map (·.val)
  let withHeights := List.zip tables heights
  let tallest := heights.foldl max 0
  require (profile.all (·.logInvRate == logInvRate))
  require (16 ≤ logMemory && logMemory ≤ 26)
  require (8 ≤ bytecodeLogSize && bytecodeLogSize ≤ 22)
  require (max tallest bytecodeLogSize ≤ logMemory)
  require (withHeights.all fun (t, h) => 8 ≤ h && h ≤ t.maxLogHeight)
  -- The stacked polynomial: memory, memory multiplicities, bytecode multiplicities, the tables,
  -- and last the pads.
  let entries := 2 * 2 ^ logMemory + 2 ^ max bytecodeLogSize tallest
    + (withHeights.map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0
  let padCells := if zkPiop then zkPadCells logMemory bytecodeLogSize withHeights else 0
  let stackedNVars := log2Ceil (entries + padCells)
  require (profile.all (·.fits stackedNVars))
  let some cfg := whirConfig logInvRate stackedNVars | failure
  require (cfg.logInvRate == logInvRate && cfg.numVariables == stackedNVars)
  require (profile.all fun p =>
    cfg.firstFoldingFactor == p.firstFoldingFactor
      && cfg.subsequentFoldingFactor == p.subsequentFoldingFactor
      && cfg.rsDomainInitialReductionFactor == p.rsDomainInitialReductionFactor
      && cfg.maxNumVariablesToSendCoeffs == p.maxNumVariablesToSendCoeffs)
  require (log2Ceil entries + logInvRate ≤ 24 + cfg.firstFoldingFactor)
  -- 1. The commitment: of a hiding one, the root alone.
  let commitment ← WhirCommitment.parse π stackedNVars (if zkWhir then 0 else cfg.commitmentOodSamples)
  let mut padZeta : List EF := []
  if zkPiop then
    padZeta ← sampleEFs π zkPadVars
    duplex π
  let gamma ← sampleEF π
  duplex π
  let beta ← sampleEFs π 4
  let betaEq := evalEq beta
  let nConstraints := (tables.map (·.nConstraints)).foldl (· + ·) 0
  let degree := (tables.map (·.airDegree + 1)).foldl max 0
  let nColumns := (tables.map fun t => t.nColumns + t.nShift).foldl (· + ·) 0
  if zkPiop then
    -- 2. The buses, 3. the AIR constraints: masked, each check a form that must vanish.
    let run : ZkM m (List (Statement Affine) × List EF × EF) := do
      let claims ← verifyLogupZk π gamma beta betaEq logMemory bytecode withHeights
      let alpha ← (sampleEF π : VerifierM m EF)
      let alphaPowers := powers alpha nConstraints
      let (scPoint, summand) ← zkSumcheck π tallest degree (airInitialSum claims gamma alphaPowers)
      let (colForms, image) ← line π nColumns (degree - 1)
        (airFinalValue withHeights claims.gkrPoint scPoint betaEq alphaPowers)
      assertZero (Affine.combine [(1, summand), (0 - 1, image)])
      let publicMemoryPoint ← (sampleEFs π 3 : VerifierM m (List EF))
      let publicMemoryEval := evalMultilinearByEvals (publicInput.map EF.ofBase) publicMemoryPoint
      -- 4. Every claim, as a statement; the checks, as one claim on the pads.
      let statements := globalStatements stackedNVars logMemory bytecodeLogSize withHeights claims
        scPoint colForms publicMemoryPoint publicMemoryEval
      let (covector, target) ← finish π
      pure (statements, covector, target)
    let ((statements, covector, target), _) ← run.run {}
    let pads : PadClaim :=
      { firstCell := 2 ^ stackedNVars - padCells, zeta := padZeta, covector, target,
        corrections := statementCorrections statements }
    -- 5. The opening.
    let _ ← verifyZkWhir π cfg commitment.root (statements.map (·.constants)) (some pads)
  else
    -- 2. The buses.
    let claims ← verifyLogup π gamma beta betaEq logMemory bytecode withHeights
    let alpha ← sampleEF π
    let alphaPowers := powers alpha nConstraints
    -- 3. The AIR constraints, all tables in one sumcheck.
    let (scPoint, scValue) ← verifySumcheck π (airInitialSum claims gamma alphaPowers) tallest degree 0
    let mut colEvals : List EF := []
    for t in tables do
      colEvals := colEvals ++ (← nextEFs π (t.nColumns + t.nShift))
    require (airFinalValue withHeights claims.gkrPoint scPoint betaEq alphaPowers colEvals == scValue)
    let publicMemoryPoint ← sampleEFs π 3
    let publicMemoryEval := evalMultilinearByEvals (publicInput.map EF.ofBase) publicMemoryPoint
    -- 4. Every claim, as a statement on the stacked polynomial.
    let statements := globalStatements stackedNVars logMemory bytecodeLogSize withHeights claims
      scPoint colEvals publicMemoryPoint publicMemoryEval
    -- 5. The opening.
    if zkWhir then
      let _ ← verifyZkWhir π cfg commitment.root statements none
    else
      verifyWhir π cfg commitment statements
  fullyConsumed

/-- Whether `proof` is accepted for `bytecode` and `publicInput`. -/
def verifyExecution (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Option Profile) (bytecode publicInput : List F) (proof : Proof) : m Bool := do
  let result ← ((verifyExecutionM π whirConfig profile bytecode publicInput proof).run
    (State.start [] proof)).run
  pure result.isSome

end

end LeanVMStatement.Verifier
