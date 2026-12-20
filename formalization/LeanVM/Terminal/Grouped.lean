module

public import LeanVM.Terminal.Whir
public import LeanVMStatement.Verifier.Execution

@[expose] public section

/-!
# The verifier of a proof in the terminal form

The proof the Solidity verifier checks (`verify_execution_with_grouped_logup`,
`leanvm/crates/lean_prover/src/{verify_execution,grouped_execution}.rs`,
`leanvm/crates/sub_protocols/src/grouped_logup{.rs,/air.rs,/pcs.rs}`): a Keccak transcript, a
public region of the memory, and three commitments of one size opened together,

* the execution's stacked polynomial (memory, multiplicities, the tables), as in the plain proof;
* a fixed polynomial the verifier knows the root of, which holds the program's instructions at
  the cells `programPrefix` selects, and on which the caller gives statements read from the
  public region;
* the helpers: for each section (the memory, the bytecode, each table) and each group of at most
  8 of its bus fractions, the inverse of the group's common denominator, by its five coordinates.

LogUp is one sumcheck of degree 11 over all sections: each helper times its group's denominator
is one, the tables' AIR constraints hold, and the helpers times the numerators sum to zero.

The tables and their constraints are the statement's (`LeanVMStatement.Verifier.tables`). The
transcript's first capacity is an argument: the Rust hashes it from the profile, the bytecode
and the shape of the fixed commitment's statements (`two_commitment_fiat_shamir_domain_sep`),
the Solidity verifier holds it as a constant.
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Verifier

/-- A public slice of the memory: `values` from the address `start`. -/
structure Region where
  start : Nat
  values : List F

/-- `PublicMemoryRegion::validate`: a power of two of cells, at a multiple of its length. -/
def Region.valid (r : Region) : Bool :=
  r.values.length == 2 ^ Nat.log2 r.values.length && r.start % r.values.length == 0
    && r.start + r.values.length ≤ 2 ^ 26

def Region.header (r : Region) : List F :=
  [0x50554d31, r.start, r.values.length, 0, 0, 0, 0, 0].map natToF

/-- The fixed commitment, as the verifier is given it: the root, the statements on it, where each
statement's point (past a prefix) and values are read in the public region, and the selector of
the program's instructions. -/
structure Fixed where
  numVariables : Nat
  root : List F
  statements : List SparseStatement
  bindings : List (Nat × List EF)
  programPrefix : List EF

/-- `validate_two_commitment_input`, less the length of the data, which only the capacity binds. -/
def Fixed.valid (f : Fixed) : Bool :=
  !f.statements.isEmpty && f.bindings.length == f.statements.length
    && f.programPrefix.length ≤ f.numVariables
    && f.programPrefix.drop (f.programPrefix.length - 2) == [1, 1]
    && (f.programPrefix.take (f.programPrefix.length - 2)).all (· == 0)
    && f.statements.all fun s =>
      s.totalNumVariables == f.numVariables && s.point.length ≤ f.numVariables && !s.values.isEmpty
        && s.values.all fun v => v.1 < 2 ^ (f.numVariables - s.point.length)

/-- Each statement's point, past its prefix, and values are the region's cells from its offset
(`validate_two_commitment_public_memory_binding`). -/
def Fixed.bound (f : Fixed) (region : List F) : Bool :=
  (List.zip f.statements f.bindings).all fun (s, offset, pointPrefix) =>
    pointPrefix.isPrefixOf s.point &&
      let expected := (s.point.drop pointPrefix.length ++ s.values.map (·.2)).flatMap EF.toList
      (region.drop offset).take expected.length == expected

/-- The statements, as the transcript absorbs them (`two_commitment_statement_observation`). -/
def statementObservation (statements : List SparseStatement) : List F :=
  let body := statements.flatMap fun s =>
    [s.totalNumVariables, s.point.length, s.values.length, if s.isNext then 1 else 0].map natToF
      ++ s.point.flatMap EF.toList ++ s.values.flatMap fun v => natToF v.1 :: v.2.toList
  [0x32574f31, statements.length, 4 + body.length, 0].map natToF ++ body

/-- The mode's constants (`grouped_logup_mode_observation`): a tag, a version, the group width,
the commitments, the extension's dimension, the sumcheck's degree, the batching's grinding. -/
def modeObservation : List F := [0x474c5531, 1, 8, 3, 5, 11, 4, 0].map natToF

def batchingPowBits : Nat := 4

/-- Where the program's instructions start in the fixed polynomial: `programPrefix`, as bits, is
the index of their block of `2^(bytecodeLog + 4)` cells (`fixed_program_offset`). -/
def fixedProgramOffset (nVars bytecodeLog : Nat) (programPrefix : List EF) : Option Nat :=
  if bytecodeLog + 4 + programPrefix.length == nVars && programPrefix.all (fun b => b == 0 || b == 1)
  then some (programPrefix.foldl (fun acc b => 2 * acc + if b == 1 then 1 else 0) 0
    * 2 ^ (bytecodeLog + 4))
  else none

/-! ## The sections -/

/-- A section of the argument: the memory (`kind = 0`), the bytecode (`1`), or the table `i`
(`2 + i`). The memory and the bytecode are cut in 8 slices, a row holding a cell of each. -/
structure Section where
  kind : Nat
  table : Option Table
  logRows : Nat
  /-- The number of fractions of each group. -/
  groups : List Nat
  /-- Where its helpers start in the helper polynomial. -/
  helperOffset : Nat := 0

/-- A section's name: its table's, or the memory's or the bytecode's. -/
def Section.name (s : Section) : String :=
  match s.table with
  | some t => t.name
  | none => if s.kind = 0 then "memory" else "bytecode"

/-- The number of constraints of a section: a table's own less the two that were its precompile
bus, and one for each group. -/
def Section.nConstraints (s : Section) : Nat :=
  (match s.table with
    | some t => t.nConstraints - 2
    | none => 0) + s.groups.length

/-- The columns the fractions are built from: a table's, or 8 pairs (value, multiplicity) and the
row's index, or 8 times an instruction's 12 fields and a multiplicity and the row's index. -/
def Section.sourceColumns (s : Section) : Nat :=
  match s.table with
  | some t => t.nColumns
  | none => if s.kind = 0 then 17 else 105

/-- The evaluations the proof gives for a section: of a table its columns, helpers and shifted
columns; else 8 pairs (value or fingerprinted instruction, multiplicity) and the helpers. -/
def Section.claimCount (s : Section) : Nat :=
  (match s.table with
    | some t => t.nColumns + t.nShift
    | none => 16) + 5 * s.groups.length

/-- The sections, tallest first (the memory, the bytecode, the tables on ties), each with the
offset of its helpers; and the helper polynomial's length (`GroupedLayout::new`, for logarithms
of at least 3). -/
def layout (logMemory bytecodeLog : Nat) (withHeights : List (Table × Nat)) : List Section × Nat :=
  let sections : List Section :=
    [{ kind := 0, table := none, logRows := logMemory - 3, groups := [8] },
     { kind := 1, table := none, logRows := bytecodeLog - 3, groups := [8] }]
    ++ withHeights.zipIdx.map fun ((t, h), i) =>
      { kind := 2 + i, table := some t, logRows := h,
        groups := (List.range ((t.nBusInteractions + 7) / 8)).map fun g =>
          min 8 (t.nBusInteractions - 8 * g) }
  let sorted := sections.mergeSort fun a b =>
    a.logRows > b.logRows || (a.logRows == b.logRows && a.kind ≤ b.kind)
  sorted.foldl
    (fun (acc : List Section × Nat) s =>
      (acc.1 ++ [{ s with helperOffset := acc.2 }], acc.2 + s.groups.length * 2 ^ s.logRows * 5))
    ([], 0)

/-- A section's columns at `point` from the evaluations the proof gives: the columns the
fractions are built from, then the helpers; and the shifted columns. The row's index is
computed, and of an instruction only its fingerprint is given, in its first field's place. -/
def Section.expand (s : Section) (values point : List EF) : List EF × List EF :=
  match s.table with
  | some t =>
    (values.take (t.nColumns + 5 * s.groups.length), values.drop (t.nColumns + 5 * s.groups.length))
  | none =>
    let source :=
      if s.kind = 0 then values.take 16
      else (List.range 8).flatMap fun k =>
        values.getD (2 * k) 0 :: List.replicate 11 0 ++ [values.getD (2 * k + 1) 0]
    (source ++ [mleOfIndex point] ++ values.drop 16, [])

/-- A section's fractions, numerator and denominator, at a row with columns `flat`. A table's:
its precompile bus, then its lookups. The memory's and the bytecode's: what each of the 8 cells
is looked up, with its multiplicity. -/
def Section.fractions (s : Section) (flat shift : List EF) (gamma : EF) (betaEq : List EF) :
    List (EF × EF) :=
  let col (i : Nat) := flat.getD i 0
  let beta (i : Nat) := betaEq.getD i 0
  match s.table with
  | some t =>
    let bus := t.constraints (flat.take t.nColumns) shift betaEq
    let sign : EF := if t.pushes then 1 else 0 - 1
    (sign * bus.getD 0 0, gamma - bus.getD 1 0) ::
      (t.buses.filter (!·.cols.isEmpty)).flatMap fun b => (List.range b.nTerms).map fun i =>
        let data := b.cols.zipIdx.map fun (c, k) => if k = 0 then col c + const i else col (c + i)
        (1, gamma - fingerPrint (const b.domainSep) data betaEq)
  | none => (List.range 8).map fun k =>
    let address := col (s.sourceColumns - 1) + const (k * 2 ^ s.logRows)
    if s.kind = 0 then
      (0 - col (2 * k + 1), gamma - (beta 0 * address + beta 1 * col (2 * k) + beta 15 * const 1))
    else
      (0 - col (13 * k + 12), gamma - (beta 12 * address + beta 15 * const 2 + col (13 * k)))

/-- The sum of fractions as one fraction, with no division. -/
def combineFractions (fractions : List (EF × EF)) : EF × EF :=
  fractions.foldl (fun acc f => (acc.1 * f.2 + f.1 * acc.2, acc.2 * f.2)) (0, 1)

/-- The extension's basis over the base field. -/
def basis : List EF :=
  [⟨1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1⟩]

/-- Group `g` of a section at a row: its helper times its denominator less one, which must
vanish, and its helper times its numerator, the group's part of the balance. -/
def Section.group (s : Section) (flat shift : List EF) (gamma : EF) (betaEq : List EF) (g : Nat) :
    EF × EF :=
  let fraction := combineFractions (((s.fractions flat shift gamma betaEq).drop (8 * g)).take 8)
  let inverse := dotProduct basis ((flat.drop (s.sourceColumns + 5 * g)).take 5)
  (inverse * fraction.2 - 1, inverse * fraction.1)

/-- What must vanish at every row of a section (a table's own constraints less the two that
were its precompile bus, and each group's), and the section's balance: the helpers times the
numerators. -/
def Section.relation (s : Section) (flat shift : List EF) (gamma : EF) (betaEq : List EF) :
    List EF × EF :=
  let groups := (List.range s.groups.length).map (s.group flat shift gamma betaEq)
  let own := match s.table with
    | some t => (t.constraints (flat.take t.nColumns) shift betaEq).drop 2
    | none => []
  (own ++ groups.map (·.1), sum (groups.map (·.2)))

/-- The point of a section of `2^logRows` rows in the sumcheck's point. -/
def naturalPoint (scPoint : List EF) (logRows : Nat) : List EF := (lastN scPoint logRows).reverse

/-- The sumcheck's summand at its last point, from the evaluations the proof gives: over the
sections, the constraints batched with `alphas` (running through the sections, from `offset`)
and weighted by `eq(eqPoint, ·)`, and the balance weighted by `balanceWeight`
(`grouped_final_evaluation`). -/
def finalEvaluation (gamma : EF) (betaEq eqPoint alphas : List EF) (balanceWeight : EF)
    (scPoint : List EF) : List (Section × List EF) → Nat → EF
  | [], _ => 0
  | (s, values) :: rest, offset =>
    let point := naturalPoint scPoint s.logRows
    let expanded := s.expand values point
    let relation := s.relation expanded.1 expanded.2 gamma betaEq
    prod (scPoint.take (scPoint.length - s.logRows))
        * (eqPoly (lastN eqPoint s.logRows) point
            * dotProduct ((alphas.drop offset).take s.nConstraints) relation.1
          + balanceWeight * relation.2)
      + finalEvaluation gamma betaEq eqPoint alphas balanceWeight scPoint rest
          (offset + s.nConstraints)

/-- The statements on the three polynomials (`grouped_pcs_statements`). On the execution's:
`initial` (the public input and the region), the memory's and the bytecode multiplicities'
evaluations, and the tables' as in the plain proof. On the fixed one: `fixed`, and the
instructions' fingerprints. On the helpers': every helper's five coordinates. -/
def groupedStatements (nVars logMemory bytecodeLog fixedOffset : Nat) (sections : List Section)
    (claims : List (List EF)) (scPoint beta : List EF) (withHeights : List (Table × Nat))
    (initial fixed : List SparseStatement) : List (List SparseStatement) :=
  let withClaims := List.zip sections claims
  let tallest := (withHeights.map (·.2)).foldl max 0
  let slices := withClaims.filterMap fun (s, values) =>
    let point := naturalPoint scPoint s.logRows
    if s.kind = 0 then
      some ({ totalNumVariables := nVars, point, values := (List.range 8).flatMap fun k =>
        [(k, values.getD (2 * k) 0), (8 + k, values.getD (2 * k + 1) 0)] } : SparseStatement)
    else if s.kind = 1 then
      some { totalNumVariables := nVars, point, values := (List.range 8).map fun k =>
        (((2 * 2 ^ logMemory) >>> s.logRows) + k, values.getD (2 * k + 1) 0) }
    else none
  let program := withClaims.filterMap fun (s, values) =>
    if s.kind = 1 then
      some ({ totalNumVariables := nVars, point := naturalPoint scPoint s.logRows ++ beta,
              values := (List.range 8).map fun k =>
                ((fixedOffset >>> (s.logRows + 4)) + k, values.getD (2 * k) 0) } : SparseStatement)
    else none
  -- The tables' columns: laid out tallest first after the memory and the multiplicities.
  let offsets := (sortTablesByHeight withHeights).foldl
    (fun (acc : List (String × Nat) × Nat) (t, h) =>
      (acc.1 ++ [(t.name, acc.2)], acc.2 + t.nColumns * 2 ^ h))
    ([], 2 * 2 ^ logMemory + 2 ^ max bytecodeLog tallest)
  let columns := withHeights.zipIdx.flatMap fun ((t, h), i) =>
    let tableOffset := ((offsets.1.find? (·.1 == t.name)).map (·.2)).getD 0
    let (s, values) := (withClaims.find? (·.1.kind == 2 + i)).getD
      ({ kind := 0, table := none, logRows := 0, groups := [] }, [])
    let point := naturalPoint scPoint h
    let at' (evals : List EF) := evals.zipIdx.map fun (v, c) => ((tableOffset >>> h) + c, v)
    let shifted := values.drop (t.nColumns + 5 * s.groups.length)
    -- The execution table's first and last program counters (`pc` is its first column).
    (if t.name == "execution" then
      [({ totalNumVariables := nVars, point := [], values := [(tableOffset, 0)] } : SparseStatement),
       { totalNumVariables := nVars, point := [],
         values := [(tableOffset + 2 ^ h - 1, const (2 ^ bytecodeLog - 1))] }]
    else [])
    ++ (if shifted.isEmpty then []
      else [{ totalNumVariables := nVars, point, values := at' shifted, isNext := true }])
    ++ [{ totalNumVariables := nVars, point, values := at' (values.take t.nColumns) }]
  let helpers := withClaims.map fun (s, values) =>
    let first := match s.table with
      | some t => t.nColumns
      | none => 16
    ({ totalNumVariables := nVars, point := naturalPoint scPoint s.logRows,
       values := (List.range (5 * s.groups.length)).map fun i =>
         ((s.helperOffset >>> s.logRows) + i, values.getD (first + i) 0) } : SparseStatement)
  [initial ++ slices ++ columns, fixed ++ program, helpers]

/-! ## The verifier -/

section
variable {m : Type → Type} [Monad m] (hash : List UInt8 → m (List UInt8))

/-- The verification from the proof's first element on: what the transcript absorbed before is
the statement's. -/
def terminalBody (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : Nat) (publicInput : List F) (region : Region)
    (fixed : Fixed) : KM m Unit := do
  let dims ← readBase (2 + tables.length)
  let logInvRate := (dims.getD 0 0).val
  let logMemory := (dims.getD 1 0).val
  let heights := (dims.drop 2).map (·.val)
  let withHeights := List.zip tables heights
  let tallest := heights.foldl max 0
  need (profile.logInvRate == logInvRate)
  need (16 ≤ logMemory && logMemory ≤ 26)
  need (8 ≤ bytecodeLog && bytecodeLog ≤ 22)
  need (max tallest bytecodeLog ≤ logMemory)
  need (withHeights.all fun (t, h) => 8 ≤ h && h ≤ t.maxLogHeight)
  need (region.start + region.values.length ≤ 2 ^ logMemory)
  -- The execution's stacked polynomial.
  let entries := 2 * 2 ^ logMemory + 2 ^ max bytecodeLog tallest
    + (withHeights.map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0
  let nVars := log2Ceil entries
  need (profile.fits nVars)
  let some cfg := whirConfig logInvRate nVars | failure
  need (cfg.logInvRate == logInvRate && cfg.numVariables == nVars)
  need (cfg.firstFoldingFactor == profile.firstFoldingFactor
    && cfg.subsequentFoldingFactor == profile.subsequentFoldingFactor
    && cfg.rsDomainInitialReductionFactor == profile.rsDomainInitialReductionFactor
    && cfg.maxNumVariablesToSendCoeffs == profile.maxNumVariablesToSendCoeffs)
  need (nVars + logInvRate ≤ 24 + cfg.firstFoldingFactor)
  -- 1. The execution's commitment, and the fixed one, which is the expected one.
  let primary ← readRoot
  need (nVars == fixed.numVariables)
  let fixedRoot ← readRoot
  need (fixedRoot == fixed.root)
  let gamma ← drawEF hash
  absorbZeros
  let beta ← drawEFs hash 4
  let betaEq := evalEq beta
  let some fixedOffset := fixedProgramOffset nVars bytecodeLog fixed.programPrefix | failure
  let (sections, helperLength) := layout logMemory bytecodeLog withHeights
  need (helperLength ≤ 2 ^ nVars)
  -- 2. The helpers' commitment.
  let helper ← readRoot
  absorbZeros
  let eqPoint ← drawEFs hash ((sections.map (·.logRows)).foldl max 0)
  let alpha ← drawEF hash
  let balanceWeight ← drawEF hash
  -- 3. The buses and the AIR constraints, all sections in one sumcheck.
  let (scPoint, scValue) ← sumcheck hash 0 eqPoint.length 11 0
  let claims ← sections.mapM fun s => readEFs s.claimCount
  let alphas := powers alpha ((sections.map (·.nConstraints)).foldl (· + ·) 0)
  need (finalEvaluation gamma betaEq eqPoint alphas balanceWeight scPoint (List.zip sections claims) 0
    == scValue)
  -- 4. Every claim, as a statement on one of the three polynomials.
  let publicPoint ← drawEFs hash 3
  let regionPoint ← drawEFs hash (Nat.log2 region.values.length)
  let initial : List SparseStatement :=
    [{ totalNumVariables := nVars, point := publicPoint,
       values := [(0, evalMultilinearByEvals (publicInput.map EF.ofBase) publicPoint)] },
     { totalNumVariables := nVars, point := regionPoint,
       values := [(region.start / region.values.length,
         evalMultilinearByEvals (region.values.map EF.ofBase) regionPoint)] }]
  -- 5. The opening.
  verifyWhirMany hash cfg batchingPowBits [primary, fixedRoot, helper]
    (groupedStatements nVars logMemory bytecodeLog fixedOffset sections claims scPoint beta
      withHeights initial fixed.statements)
  consumed

/-- The verification, as a computation that fails on a rejection. -/
def verifyTerminalM (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : Nat) (publicInput : List F) (region : Region)
    (fixed : Fixed) : KM m Unit := do
  need (profile.valid && !profile.zkWhir && profile.securityBits ≤ 120)
  need (fixed.valid && region.valid && fixed.bound region.values)
  need (publicInput.length == 8)
  absorb modeObservation
  absorb publicInput
  absorb region.header
  absorb region.values
  absorb (statementObservation fixed.statements)
  terminalBody hash whirConfig profile bytecodeLog publicInput region fixed

/-- Whether `proof` is accepted: the program of `bytecodeLog` (its instructions in the fixed
commitment), run on `publicInput`, ends with `region` in its memory. -/
def verifyTerminal (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Profile) (capacity : List F) (bytecodeLog : Nat) (publicInput : List F)
    (region : Region) (fixed : Fixed) (proof : Proof) : m Bool := do
  let result ← ((verifyTerminalM hash whirConfig profile bytecodeLog publicInput region fixed).run
    (KState.start capacity proof)).run
  pure result.isSome

end

end LeanVM.Terminal
