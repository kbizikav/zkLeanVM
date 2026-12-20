module

public import LeanVM.Fs.Prog
public import LeanVMStatement.Verifier.Execution

@[expose] public section

/-!
# The verifier, written as a program

The statement's verifier, operation for operation, in the monad of programs (`VP`): each
definition here is the statement's of the same name, with the transcript's operations replaced by
the program's (`Reify.lean` proves that its reading is the statement's code). A Merkle root is read
as a commitment (`rootP`), an opening returns its leaf (`openingP`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Verifier

/-! ## The transcript -/

def sampleRatesP : Nat → VP (List F)
  | 0 => pure []
  | 1 => sampleRateP
  | n + 1 => do
    let first ← sampleRatesP n
    duplexP
    let last ← sampleRateP
    pure (first ++ last)

def sampleEFsP (n : Nat) : VP (List EF) := do
  let flat ← sampleRatesP ((5 * n + rate - 1) / rate)
  pure (embedEF (flat.take (5 * n)))

def sampleEFP : VP EF := do
  match ← sampleEFsP 1 with
  | [x] => pure x
  | _ => failure

def sampleInRangeP (bits n : Nat) : VP (List Nat) := do
  let flat ← sampleRatesP ((n + rate - 1) / rate)
  pure ((flat.take n).map fun x => x.val % 2 ^ bits)

def nextEFsP (n : Nat) : VP (List EF) := do
  pure (embedEF (← readPaddedP (5 * n)))

def nextEFP : VP EF := do
  match ← nextEFsP 1 with
  | [x] => pure x
  | _ => failure

def checkPowGrindingP (bits : Nat) : VP Unit :=
  if bits = 0 then pure ()
  else do
    let _ ← readPaddedP rate
    let first ← peekP
    requireP (first.val % 2 ^ bits == 0)
    duplexP

/-! ## The opening -/

def verifySumcheckP (target : EF) (nRounds degree powBits : Nat) : VP (List EF × EF) := do
  let mut target := target
  let mut point : List EF := []
  for _ in [0:nRounds] do
    let coeffs ← nextEFsP (degree + 1)
    requireP (coeffs.headD 0 + sum coeffs == target)
    checkPowGrindingP powBits
    let challenge ← sampleEFP
    point := point ++ [challenge]
    target := evalUnivariate coeffs challenge
  pure (point, target)

def parseP (numVariables nOod : Nat) : VP WhirCommitment := do
  let root ← rootP
  let oodPoints ← sampleEFsP nOod
  let oodAnswers ← nextEFsP nOod
  pure { numVariables, root, oodPoints, oodAnswers }

def whirQueriesP (root : List F) (logHeight : Nat) (round : WhirRound) (baseLeaves : Bool)
    (foldingFactor nextVars : Nat) (foldPoint : List EF) : VP (List SparseStatement) := do
  requireP (logHeight ≤ 24)
  checkPowGrindingP round.queryPowBits
  let indices ← sampleInRangeP logHeight round.numQueries
  indices.mapM fun idx => do
    let leafData ← openingP root logHeight idx fun _ => true
    requireP (leafData.length == (if baseLeaves then 1 else 5) * 2 ^ foldingFactor)
    let leaf := if baseLeaves then leafData.map EF.ofBase else embedEF leafData
    let leafEval := evalMultilinearByEvals leaf foldPoint
    let x := EF.ofBase ((twoAdicGenerator logHeight).pow idx)
    pure { totalNumVariables := nextVars, point := expandFromUnivariate x nextVars,
           values := [(0, leafEval)] }

def verifyWhirP (cfg : WhirConfig) (commitment : WhirCommitment)
    (statements : List SparseStatement) : VP Unit := do
  requireP (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs ≤ cfg.numVariables)
  requireP (cfg.subsequentFoldingFactor > 0)
  let nRounds := cfg.nRounds
  requireP (cfg.rounds.length == nRounds + 1)
  let factorAt := cfg.factorAt
  let mut currentVars := cfg.numVariables
  let mut logDomain := currentVars + cfg.logInvRate
  let mut target : EF := 0
  let mut constraints := commitment.oodsConstraints ++ statements
  let mut commitment := commitment
  let mut roundConstraints : List (List EF × List SparseStatement) := []
  let mut foldingChallenges : List EF := []
  -- Every round but the last: fold, read the next commitment, query the current one.
  for round in [0:nRounds] do
    let params := cfg.rounds[round]!
    let factor := factorAt round
    duplexP
    let gamma ← sampleEFP
    let (combined, coefficients) := combineWhirConstraints target constraints gamma (round > 0)
    roundConstraints := roundConstraints ++ [(coefficients, constraints)]
    let (scPoint, claim) ← verifySumcheckP combined factor 2 params.foldingPowBits
    target := claim
    foldingChallenges := foldingChallenges ++ scPoint
    requireP (factor ≤ currentVars ∧ factor ≤ logDomain)
    currentVars := currentVars - factor
    let newCommitment ← parseP currentVars params.oodSamples
    let stir ← whirQueriesP commitment.root (logDomain - factor) params (round == 0) factor
      currentVars scPoint
    constraints := newCommitment.oodsConstraints ++ stir
    let reduction := if round = 0 then cfg.rsDomainInitialReductionFactor else 1
    requireP (reduction ≤ logDomain)
    logDomain := logDomain - reduction
    commitment := newCommitment
  -- The last round: fold, read the final polynomial's coefficients, query the current commitment.
  let params := cfg.rounds[nRounds]!
  let factor := factorAt nRounds
  duplexP
  let gamma ← sampleEFP
  let (combined, coefficients) := combineWhirConstraints target constraints gamma (nRounds > 0)
  roundConstraints := roundConstraints ++ [(coefficients, constraints)]
  let (scPoint, claim) ← verifySumcheckP combined factor 2 params.foldingPowBits
  foldingChallenges := foldingChallenges ++ scPoint
  requireP (factor ≤ currentVars ∧ factor ≤ logDomain)
  currentVars := currentVars - factor
  let finalCoeffs ← nextEFsP (2 ^ currentVars)
  let finalStir ← whirQueriesP commitment.root (logDomain - factor) params (nRounds == 0) factor
    currentVars scPoint
  for statement in finalStir do
    let value := evalUnivariate finalCoeffs (statement.point.headD 0)
    requireP (statement.values.all fun v => v.2 == value)
  -- The final sumcheck, and the weights at its point.
  let (finalPoint, finalClaim) ← verifySumcheckP claim currentVars 2 0
  let mut challenges := foldingChallenges ++ finalPoint
  let mut weights : EF := 0
  let mut round := 0
  for (coefficients, statements) in roundConstraints do
    if round > 0 then challenges := challenges.drop (factorAt (round - 1))
    weights := weights + roundWeights challenges coefficients statements
    round := round + 1
  let finalValue := evalMultilinearByCoeffs finalCoeffs finalPoint.reverse
  requireP (finalClaim == weights * finalValue)

/-! ## The buses -/

def verifyGkrQuotientP (nVars : Nat) : VP (EF × List EF × EF × EF) := do
  requireP (nVars > 5)
  let nums ← nextEFsP 32
  let dens ← nextEFsP 32
  requireP (dens.all (· != 0))
  let quotient := sum (List.zipWith (fun n d => n * d.inv) nums dens)
  let mut point ← sampleEFsP 5
  let mut claimNum := evalMultilinearByEvals nums point
  let mut claimDen := evalMultilinearByEvals dens point
  for layerVars in [5:nVars] do
    duplexP
    let alpha ← sampleEFP
    let (scPoint, scValue) ← verifySumcheckP (claimNum + alpha * claimDen) layerVars 3 0
    let scPoint := scPoint.reverse
    match ← nextEFsP 4 with
    | [nl, nr, dl, dr] =>
      requireP (scValue == eqPoly point scPoint * (alpha * dl * dr + nl * dr + nr * dl))
      let beta ← sampleEFP
      claimNum := (1 - beta) * nl + beta * nr
      claimDen := (1 - beta) * dl + beta * dr
      point := scPoint ++ [beta]
    | _ => failure
  pure (quotient, point, claimNum, claimDen)

def verifyLogupP (gamma : EF) (beta betaEq : List EF) (logMemory : Nat) (bytecode : List F)
    (tables : List (Table × Nat)) : VP (LogupClaims EF) := do
  let nVars := logupNVars logMemory (Nat.log2 bytecode.length - 4) tables
  let (quotient, gkrPoint, claimNum, claimDen) ← verifyGkrQuotientP nVars
  requireP (quotient == 0)
  let (claims, num, den) ← logupClaims nextEFsP gamma beta betaEq logMemory bytecode tables gkrPoint
  requireP (num == claimNum && den == claimDen)
  pure claims

/-! ## The hiding opening -/

def readOpeningsP (root : List F) (indices : List Nat) (logHeight width : Nat) (baseField : Bool) :
    VP (List (List EF)) := do
  let baseWidth := if baseField then width else 5 * width
  indices.mapM fun index => do
    let leafData ← openingP root logHeight index fun l => l.length == leafWidth baseWidth
    let row := leafData.take baseWidth
    pure (if baseField then row.map EF.ofBase else embedEF row)

def readFoldedRowsP (cfg : WhirConfig) (root : List F) (index : Nat) (positions : List Nat)
    (gammas : List EF) : VP (List EF) := do
  let oracle := cfg.oracle index
  let rows ← readOpeningsP root positions oracle.logHeight (2 ^ oracle.fold) (index == 0)
  pure (rows.map fun row => evalMultilinearByEvals row gammas)

def replayBatchP (rel : Relation) (k powBits : Nat) : VP Relation := do
  let maskSum ← nextEFP
  let eps ← sampleEFP
  let (gammas, claim) ← verifySumcheckP (eps * rel.target + maskSum) k (zkWhirEll - 1) powBits
  let scale := eps * ((EF.ofBase 2).pow k).inv
  pure { target := claim
         terms := rel.terms.map fun t => { t with coeff := t.coeff * eps }
         masks := rel.masks.map (·.map (· * scale)) ++ gammas.map (powers · zkWhirEll)
         challenges := rel.challenges ++ gammas }

def verifyZkWhirP (cfg : WhirConfig) (root : List F) (statement : List SparseStatement)
    (pads : Option PadClaim) : VP (List EF) := do
  let n := cfg.numVariables
  let nRounds := cfg.nRounds
  requireP (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs ≤ n)
  requireP (cfg.subsequentFoldingFactor > 0 && cfg.rounds.length == nRounds + 1)
  requireP (validInitialStatement statement n)
  requireP (pads.all (·.fits statement n))
  duplexP
  let alpha ← sampleEFP
  -- The statement, batched by powers of `alpha`.
  let values := statement.flatMap fun s => s.values.map fun v => (s, v)
  let coeffs := powers alpha values.length
  let mut terms : List Term := List.zipWith
    (fun (s, v) coeff =>
      { selector := v.1, selectorVars := s.totalNumVariables - s.point.length, point := s.point,
        isNext := s.isNext, coeff, skip := 0 })
    values coeffs
  let mut target := dotProduct coeffs (values.map (·.2.2))
  if let some pads := pads then
    let (covector, padTarget) := pads.batched alpha
    target := target + padTarget
    terms := terms ++ covector.zipIdx.map fun (coeff, j) => pads.term j coeff n
  -- The trees of mask codes and how many each holds.
  let first := cfg.oracle 0
  let mut maskRoots := [(← rootP, first.fold)]
  let mut rel ← replayBatchP { target, terms, masks := [], challenges := [] } first.fold
    (cfg.rounds.getD 0 default).foldingPowBits
  let mut activeRoot := root
  for round in [0:nRounds] do
    let params := cfg.rounds.getD round default
    let old := cfg.oracle round
    let new := cfg.oracle (round + 1)
    -- The code switch: the folded message is committed as a new oracle.
    let newRoot ← rootP
    maskRoots := maskRoots ++ [(← rootP, 1 + new.fold)]
    let rhos ← sampleEFsP params.oodSamples
    let oodAnswers ← nextEFsP params.oodSamples
    checkPowGrindingP params.queryPowBits
    requireP (old.logHeight ≤ 24)
    let indices ← sampleInRangeP old.logHeight old.randomness
    let gammas := lastN rel.challenges old.fold
    let rowValues ← readFoldedRowsP cfg activeRoot round indices gammas
    duplexP
    let nu ← sampleEFP
    -- Every answer is ⟨message, eq(point, ·)⟩ + ⟨mask, powers⟩: a term on each side.
    let generator := twoAdicGenerator old.logHeight
    let maskSlots := old.randomness + params.oodSamples
    let answers := (List.zip rhos oodAnswers).map (fun (rho, answer) => (rho, answer, maskSlots))
      ++ (List.zip indices rowValues).map fun (index, value) =>
        (EF.ofBase (generator.pow index), value, old.randomness)
    let mut covector : List EF := List.replicate maskSlots 0
    let mut newTerms : List Term := []
    let mut switched := rel.target
    let mut coeff := nu
    for (a, answer, slots) in answers do
      let term : Term :=
        { selector := 0, selectorVars := 0, point := expandFromUnivariate a new.vars,
          isNext := false, coeff := coeff, skip := rel.challenges.length }
      newTerms := newTerms ++ [term]
      covector := List.zipWith (· + ·) covector
        (geometric (coeff * a.pow (2 ^ new.vars)) a slots ++ List.replicate (maskSlots - slots) 0)
      switched := switched + coeff * answer
      coeff := coeff * nu
    rel ← replayBatchP
      { rel with target := switched, terms := rel.terms ++ newTerms, masks := rel.masks ++ [covector] }
      new.fold (cfg.rounds.getD (round + 1) default).foldingPowBits
    activeRoot := newRoot
  -- Base case: the reveals satisfy the relation, and they are what the oracles commit to.
  let last := cfg.oracle nRounds
  let finalVars := last.vars - last.fold
  let freshRoot ← rootP
  let blindRoot ← rootP
  let blindClaim ← nextEFP
  let gamma ← sampleEFP
  -- Coefficients of the code word: the message's, then the blinding.
  let finalMessage ← nextEFsP (2 ^ finalVars + last.randomness)
  let reveals ← rel.masks.mapM fun covector => nextEFsP (covector.length + cfg.maskQueries)
  let messageClaim := (List.zip reveals rel.masks).foldl
    (fun claim (reveal, covector) => claim - dotProduct reveal covector)
    (blindClaim + gamma * rel.target)
  checkPowGrindingP (cfg.rounds.getD nRounds default).queryPowBits
  requireP (last.logHeight ≤ 24)
  let positions ← sampleInRangeP last.logHeight last.randomness
  let rowValues ← readFoldedRowsP cfg activeRoot nRounds positions (lastN rel.challenges last.fold)
  let fresh ← readOpeningsP freshRoot positions last.logHeight 1 false
  let generator := twoAdicGenerator last.logHeight
  for (position, value, fresh) in List.zip positions (List.zip rowValues fresh) do
    let a := EF.ofBase (generator.pow position)
    requireP (evalUnivariate finalMessage a == fresh.headD 0 + gamma * value)
  -- Every reveal is blind + gamma · mask: one random combination of them, checked at the same
  -- positions of every mask tree.
  duplexP
  let combination ← sampleEFP
  duplexP
  let logDomain := cfg.maskLogDomain
  requireP (logDomain ≤ 24)
  let positions ← sampleInRangeP logDomain cfg.maskQueries
  let mut carried : List (List EF) := positions.map fun _ => []
  for (maskRoot, width) in maskRoots do
    let rows ← readOpeningsP maskRoot positions logDomain width false
    carried := List.zipWith (· ++ ·) carried rows
  let blinds ← readOpeningsP blindRoot positions logDomain rel.masks.length false
  let combinationPowers := powers combination reveals.length
  let longest := (reveals.map List.length).foldl max 0
  let combined := (List.range longest).map fun i =>
    dotProduct combinationPowers (reveals.map (·.getD i 0))
  let generator := twoAdicGenerator logDomain
  for (position, masks, blinds) in List.zip positions (List.zip carried blinds) do
    let y := EF.ofBase (generator.pow position)
    let rows := List.zipWith (fun blind mask => blind + gamma * mask) blinds masks
    requireP (evalUnivariate combined y == dotProduct combinationPowers rows)
  -- ⟨revealed message, W⟩, reduced to one point.
  let (finalPoint, claim) ← verifySumcheckP messageClaim finalVars 2 0
  let challenges := rel.challenges ++ finalPoint
  let messageAtPoint := evalMultilinearByCoeffs (finalMessage.take (2 ^ finalVars)) finalPoint.reverse
  let weightsAtPoint := sum (rel.terms.map fun t => t.evaluate (challenges.drop t.skip))
  requireP (claim == messageAtPoint * weightsAtPoint)
  pure challenges

/-! ## The verification -/

def plainBodyP (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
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
  let padCells := 0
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
  let gamma ← sampleEFP
  duplexP
  let beta ← sampleEFsP 4
  let betaEq := evalEq beta
  let nConstraints := (tables.map (·.nConstraints)).foldl (· + ·) 0
  let degree := (tables.map (·.airDegree + 1)).foldl max 0
  let claims ← verifyLogupP gamma beta betaEq logMemory bytecode withHeights
  let alpha ← sampleEFP
  let alphaPowers := powers alpha nConstraints
  let (scPoint, scValue) ← verifySumcheckP (airInitialSum claims gamma alphaPowers) tallest degree 0
  let mut colEvals : List EF := []
  for t in tables do
    colEvals := colEvals ++ (← nextEFsP (t.nColumns + t.nShift))
  requireP (airFinalValue withHeights claims.gkrPoint scPoint betaEq alphaPowers colEvals == scValue)
  let publicMemoryPoint ← sampleEFsP 3
  let publicMemoryEval := evalMultilinearByEvals (publicInput.map EF.ofBase) publicMemoryPoint
  let statements := globalStatements stackedNVars logMemory bytecodeLogSize withHeights claims
    scPoint colEvals publicMemoryPoint publicMemoryEval
  if zkWhir then
    let _ ← verifyZkWhirP cfg commitment.root statements none
  else
    verifyWhirP cfg commitment statements
  fullyConsumedP

end LeanVM.Fs
