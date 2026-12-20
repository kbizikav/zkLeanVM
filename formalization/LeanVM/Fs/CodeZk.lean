module

public import LeanVM.Fs.Code

@[expose] public section

/-!
# The masked proof's verifier, written as a tree

The statement's verifier of a masked proof (`Pads.lean`, `verifyGkrQuotientZk`, `verifyLogupZk`,
the masked branch of `verifyExecutionM`) written again, operation for operation, in the monad of
trees with a ledger (`ZkP`), as `Code.lean` does for the verifier of a proof that is not masked.
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Verifier

/-- The tree of a masked proof's verifier: the transcript's tree, with a ledger. -/
abbrev ZkP : Type → Type := StateT Ledger VP

def allocP (n : Nat) : ZkP Nat :=
  modifyGet fun ledger => (ledger.next, { ledger with next := ledger.next + n })

def assertZeroP (form : Affine) : ZkP Unit :=
  modify fun ledger => { ledger with relations := ledger.relations ++ [form] }

def readSealedP : ZkP Affine := do
  let pad ← allocP 1
  let sent ← (nextEFP : VP EF)
  pure ⟨sent, [(pad, 0 - 1)]⟩

def zkSumcheckP (nRounds degree : Nat) (claim : Affine) : ZkP (List EF × Affine) := do
  let first ← allocP (nRounds * (degree + 1))
  let (eps, value, point, last) ← (do
    requireP (nRounds > 0)
    duplexP
    let eps ← sampleEFP
    let value ← nextEFP
    let (point, last) ← verifySumcheckP value nRounds degree 0
    requireP (eps != 0)
    pure (eps, value, point, last) : VP (EF × EF × List EF × EF))
  assertZeroP (Affine.combine [(eps, claim), (1, maskSum first nRounds degree),
    (0 - value, .const 1)])
  pure (point, unmask first degree eps point last)

def lineP (len degree : Nat) (f : List EF → EF) : ZkP (List Affine × Affine) := do
  let direction ← allocP len
  let coefficients ← allocP degree
  let (sent, t, w) ← (do
    let sent ← nextEFsP degree
    let t ← sampleEFP
    let w ← nextEFsP len
    pure (sent, t, w) : VP (List EF × EF × List EF))
  let values := w.zipIdx.map fun (w, j) => (⟨w, [(direction + j, 0 - t)]⟩ : Affine)
  let tPowers := (powers t (degree + 1)).drop 1
  let image : Affine :=
    ⟨f w - dotProduct sent tPowers, tPowers.zipIdx.map fun (power, i) => (coefficients + i, power)⟩
  pure (values, image)

def finishP : ZkP (List EF × EF) := do
  let eta ← (do duplexP; sampleEFP : VP EF)
  let ledger ← get
  let weighted := List.zip ledger.relations (powers eta ledger.relations.length)
  let target := weighted.foldl (fun target (relation, power) => target - power * relation.constant) 0
  let covector := weighted.foldl
    (fun (covector : Array EF) (relation, power) =>
      relation.pads.foldl (fun covector (i, c) => covector.modify i (· + power * c)) covector)
    (Array.replicate ledger.next 0)
  pure (covector.toList, target)

def verifyGkrQuotientZkP (nVars : Nat) : ZkP (Affine × List EF × Affine × Affine) := do
  let (forms, numerator) ← lineP 64 32 topNumerator
  let mut point ← (sampleEFsP 5 : VP (List EF))
  let atPoint (forms : List Affine) := Affine.combine (List.zip (evalEq point) forms)
  let mut num := atPoint (forms.take 32)
  let mut den := atPoint (forms.drop 32)
  for layerVars in [5:nVars] do
    let alpha ← (do duplexP; sampleEFP : VP EF)
    let (scPoint, summand) ← zkSumcheckP layerVars 3 (Affine.combine [(1, num), (alpha, den)])
    let scPoint := scPoint.reverse
    let (inner, constraint) ← lineP 4 2 fun v =>
      alpha * v.getD 2 0 * v.getD 3 0 + (v.getD 0 0 * v.getD 3 0 + v.getD 1 0 * v.getD 2 0)
    let beta ← (sampleEFP : VP EF)
    assertZeroP (Affine.combine [(1, summand), (0 - eqPoly point scPoint, constraint)])
    let atBeta (l : Nat) := Affine.combine
      [(1 - beta, inner.getD l (.const 0)), (beta, inner.getD (l + 1) (.const 0))]
    num := atBeta 0
    den := atBeta 2
    point := scPoint ++ [beta]
  pure (numerator, point, num, den)

def verifyLogupZkP (gamma : EF) (beta betaEq : List EF) (logMemory : Nat) (bytecode : List F)
    (tables : List (Table × Nat)) : ZkP (LogupClaims Affine) := do
  let nVars := logupNVars logMemory (Nat.log2 bytecode.length - 4) tables
  let (top, gkrPoint, claimNum, claimDen) ← verifyGkrQuotientZkP nVars
  assertZeroP top
  let (claims, num, den) ← logupClaims (fun n => (List.range n).mapM fun _ => readSealedP) gamma beta
    betaEq logMemory bytecode tables gkrPoint
  assertZeroP (Affine.combine [(1, num), (0 - 1, claimNum)])
  assertZeroP (Affine.combine [(1, den), (0 - 1, claimDen)])
  pure claims

/-- The masked argument, after the challenges of the buses: the statements, and the checks as one
claim on the pads. -/
def zkArgumentP (publicInput : List F) (gamma : EF) (beta : List EF) (logMemory : Nat)
    (bytecode : List F) (withHeights : List (Table × Nat)) (tallest stackedNVars : Nat) :
    ZkP (List (Statement Affine) × List EF × EF) := do
  let bytecodeLogSize := Nat.log2 bytecode.length - 4
  let betaEq := evalEq beta
  let nConstraints := (tables.map (·.nConstraints)).foldl (· + ·) 0
  let degree := (tables.map (·.airDegree + 1)).foldl max 0
  let nColumns := (tables.map fun t => t.nColumns + t.nShift).foldl (· + ·) 0
  let claims ← verifyLogupZkP gamma beta betaEq logMemory bytecode withHeights
  let alpha ← (sampleEFP : VP EF)
  let alphaPowers := powers alpha nConstraints
  let (scPoint, summand) ← zkSumcheckP tallest degree (airInitialSum claims gamma alphaPowers)
  let (colForms, image) ← lineP nColumns (degree - 1)
    (airFinalValue withHeights claims.gkrPoint scPoint betaEq alphaPowers)
  assertZeroP (Affine.combine [(1, summand), (0 - 1, image)])
  let publicMemoryPoint ← (sampleEFsP 3 : VP (List EF))
  let publicMemoryEval := evalMultilinearByEvals (publicInput.map EF.ofBase) publicMemoryPoint
  let statements := globalStatements stackedNVars logMemory bytecodeLogSize withHeights claims
    scPoint colForms publicMemoryPoint publicMemoryEval
  let (covector, target) ← finishP
  pure (statements, covector, target)

/-- The verification of a masked proof, from the proof's first element on. -/
def zkBodyP (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Option Profile) (bytecode publicInput : List F) : VP Unit := do
  let zkWhir := profile.any (·.zkWhir)
  let bytecodeLogSize := Nat.log2 bytecode.length - 4
  let dims ← readPaddedP (2 + tables.length)
  let logInvRate := (dims.getD 0 0).val
  let logMemory := (dims.getD 1 0).val
  let heights := (dims.drop 2).map (·.val)
  let withHeights := List.zip tables heights
  let tallest := heights.foldl max 0
  requireP (profile.all (·.logInvRate == logInvRate))
  requireP (16 ≤ logMemory && logMemory ≤ 26)
  requireP (8 ≤ bytecodeLogSize && bytecodeLogSize ≤ 22)
  requireP (max tallest bytecodeLogSize ≤ logMemory)
  requireP (withHeights.all fun (t, h) => 8 ≤ h && h ≤ t.maxLogHeight)
  let entries := 2 * 2 ^ logMemory + 2 ^ max bytecodeLogSize tallest
    + (withHeights.map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0
  let padCells := zkPadCells logMemory bytecodeLogSize withHeights
  let stackedNVars := log2Ceil (entries + padCells)
  requireP (profile.all (·.fits stackedNVars))
  let some cfg := whirConfig logInvRate stackedNVars | failure
  requireP (cfg.logInvRate == logInvRate && cfg.numVariables == stackedNVars)
  requireP (profile.all fun p =>
    cfg.firstFoldingFactor == p.firstFoldingFactor
      && cfg.subsequentFoldingFactor == p.subsequentFoldingFactor
      && cfg.rsDomainInitialReductionFactor == p.rsDomainInitialReductionFactor
      && cfg.maxNumVariablesToSendCoeffs == p.maxNumVariablesToSendCoeffs)
  requireP (log2Ceil entries + logInvRate ≤ 24 + cfg.firstFoldingFactor)
  let commitment ← parseP stackedNVars (if zkWhir then 0 else cfg.commitmentOodSamples)
  let padZeta ← sampleEFsP zkPadVars
  duplexP
  let gamma ← sampleEFP
  duplexP
  let beta ← sampleEFsP 4
  let ((statements, covector, target), _) ←
    (zkArgumentP publicInput gamma beta logMemory bytecode withHeights tallest stackedNVars).run {}
  let pads : PadClaim :=
    { firstCell := 2 ^ stackedNVars - padCells, zeta := padZeta, covector, target,
      corrections := statementCorrections statements }
  let _ ← verifyZkWhirP cfg commitment.root (statements.map (·.constants)) (some pads)
  fullyConsumedP

end LeanVM.Fs
