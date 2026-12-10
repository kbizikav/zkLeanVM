module

public import ZkLeanVM.Terminal.Prog
public import ZkLeanVM.Terminal.Grouped

@[expose] public section

/-!
# The terminal verifier, written as a program

The terminal verifier, operation for operation, in the monad of programs (`KP`): each definition
here is the verifier's of the same name (`Transcript.lean`, `Whir.lean`, `Grouped.lean`), with the
transcript's operations replaced by the program's (`Reify.lean` proves that its reading is the
verifier's code). A Merkle root is read as a commitment (`readRootP`), an opening returns its leaf
(`openingP`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier

/-! ## The transcript -/

/-- Absorbs eight zeros. -/
def absorbZerosP : KP Unit := absorbP (List.replicate 8 0)

/-- Four bytes as a number, the first drawn the least significant. -/
def drawU32P : KP Nat := do
  let b0 ← drawByteP
  let b1 ← drawByteP
  let b2 ← drawByteP
  let b3 ← drawByteP
  pure (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

def drawBaseFuelP : Nat → KP F
  | 0 => failure
  | fuel + 1 => do
    let value := (← drawU32P) % 2 ^ 31
    if value < P then pure (natToF value) else drawBaseFuelP fuel

def drawBaseP : KP F := drawBaseFuelP (2 ^ 20)

def drawEFsP (n : Nat) : KP (List EF) := do
  pure (embedEF (← (List.range (5 * n)).mapM fun _ => drawBaseP))

def drawEFP : KP EF := do
  match ← drawEFsP 1 with
  | [x] => pure x
  | _ => failure

def drawIndicesP (bits n : Nat) : KP (List Nat) :=
  (List.range n).mapM fun _ => do pure ((← drawU32P) % 2 ^ bits)

def readEFsP (n : Nat) : KP (List EF) := do
  pure (embedEF (← readBaseP (5 * n)))

/-- Proof of work: an element of the proof, then four bytes with `bits` low zero bits. -/
def checkPowP (bits : Nat) : KP Unit :=
  if bits = 0 then pure ()
  else do
    let _ ← readBaseP 1
    needP ((← drawU32P) % 2 ^ bits == 0)

/-! ## The opening -/

/-- Sumcheck: `nRounds` polynomials of `degree + 1` coefficients, each with `h(0) + h(1)` the
running claim, an optional proof of work before each challenge. The point and the last claim. -/
def sumcheckP (target : EF) (nRounds degree powBits : Nat) : KP (List EF × EF) := do
  let mut target := target
  let mut point : List EF := []
  for _ in [0:nRounds] do
    let coeffs ← readEFsP (degree + 1)
    needP (coeffs.headD 0 + sum coeffs == target)
    checkPowP powBits
    let challenge ← drawEFP
    point := point ++ [challenge]
    target := evalUnivariate coeffs challenge
  pure (point, target)

/-- Reads a commitment: the root, then out-of-domain points drawn and their answers read. -/
def parseCommitmentP (numVariables nOod : Nat) : KP WhirCommitment := do
  let root ← readRootP
  let oodPoints ← drawEFsP nOod
  let oodAnswers ← readEFsP nOod
  pure { numVariables, root, oodPoints, oodAnswers }

/-- A round's query indices, drawn after its proof of work. -/
def queryIndicesP (logHeight : Nat) (round : WhirRound) : KP (List Nat) := do
  needP (logHeight ≤ 24)
  checkPowP round.queryPowBits
  drawIndicesP logHeight round.numQueries

/-- The leaves of the tree of `root` at `indices`, each folded at `foldPoint`. -/
def openLeavesP (root : List F) (logHeight : Nat) (indices : List Nat) (baseLeaves : Bool)
    (foldingFactor : Nat) (foldPoint : List EF) : KP (List EF) :=
  indices.mapM fun idx => do
    let leafData ← openingP root logHeight idx
      fun l => l.length == (if baseLeaves then 1 else 5) * 2 ^ foldingFactor
    let leaf := if baseLeaves then leafData.map EF.ofBase else embedEF leafData
    pure (evalMultilinearByEvals leaf foldPoint)

/-- Rejects unless the proof opens the trees of `roots`, of polynomials of `cfg.numVariables`
variables committed without out-of-domain samples, each to its group of statements. -/
def verifyWhirManyP (cfg : WhirConfig) (batchingPowBits : Nat) (roots : List (List F))
    (groups : List (List SparseStatement)) : KP Unit := do
  let n := roots.length
  let nRounds := cfg.nRounds
  needP (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs ≤ cfg.numVariables)
  needP (cfg.subsequentFoldingFactor > 0 && nRounds ≥ 1 && cfg.rounds.length == nRounds + 1)
  needP (cfg.commitmentOodSamples > 0 && 2 ≤ n && n ≤ 3 && groups.length == n)
  needP (groups.all (validGroup cfg.numVariables))
  let nOod := cfg.commitmentOodSamples
  let factorAt := cfg.factorAt
  -- The first batch: one combination per group, and its sums on the other polynomials.
  absorbZerosP
  let groupGamma ← drawEFP
  let values := groups.map fun group => group.flatMap fun s => s.values.map (·.2)
  let coefficients := values.map fun vs => powers groupGamma vs.length
  let crossValues ← readEFsP (n * (n - 1))
  let cross (i j : Nat) : EF :=
    if i = j then dotProduct (values.getD i []) (coefficients.getD i [])
    else crossValues.getD (i * (n - 1) + (if j < i then j else j - 1)) 0
  checkPowP batchingPowBits
  absorbZerosP
  let lambda ← drawEFP
  let scalars := powers lambda n
  absorbZerosP
  let oodPoints ← drawEFsP nOod
  let oodAnswers ← readEFsP nOod
  let oods : WhirCommitment := { numVariables := cfg.numVariables, root := [], oodPoints, oodAnswers }
  absorbZerosP
  let theta ← drawEFP
  let scales := powers theta (nOod + n)
  let initialCoefficients := scales.take nOod ++
    (List.range n).flatMap fun i => (coefficients.getD i []).map (scales.getD (nOod + i) 0 * ·)
  let claimed := dotProduct oodAnswers (scales.take nOod) + sum ((List.range n).map fun i =>
    scales.getD (nOod + i) 0 * sum ((List.range n).map fun j => scalars.getD j 0 * cross i j))
  let mut roundConstraints : List (List EF × List SparseStatement) :=
    [(initialCoefficients, oods.oodsConstraints ++ groups.flatten)]
  let (firstPoint, firstClaim) ← sumcheckP claimed (factorAt 0) 2 (cfg.rounds[0]!).foldingPowBits
  let mut scPoint := firstPoint
  let mut target := firstClaim
  let mut foldingChallenges := firstPoint
  let mut currentVars := cfg.numVariables - factorAt 0
  let mut logDomain := cfg.numVariables + cfg.logInvRate
  let mut root : List F := []
  -- Every round but the last: read the next commitment, query the current one, fold.
  for round in [0:nRounds] do
    let params := cfg.rounds[round]!
    let factor := factorAt round
    needP (factor ≤ logDomain)
    let logHeight := logDomain - factor
    let newCommitment ← parseCommitmentP currentVars params.oodSamples
    let indices ← queryIndicesP logHeight params
    let folds ←
      if round = 0 then do
        -- One leaf of each tree at every index, the trees in order.
        let perTree ← roots.mapM fun r => openLeavesP r logHeight indices true factor scPoint
        pure ((List.range indices.length).map fun q =>
          dotProduct scalars (perTree.map fun folds => folds.getD q 0))
      else openLeavesP root logHeight indices false factor scPoint
    let constraints := newCommitment.oodsConstraints ++
      stirStatements logHeight currentVars indices folds
    let reduction := if round = 0 then cfg.rsDomainInitialReductionFactor else 1
    needP (reduction ≤ logDomain)
    logDomain := logDomain - reduction
    root := newCommitment.root
    absorbZerosP
    let gamma ← drawEFP
    let (combined, coefficients) := combineWhirConstraints target constraints gamma true
    roundConstraints := roundConstraints ++ [(coefficients, constraints)]
    let nextFactor := factorAt (round + 1)
    let (point, claim) ← sumcheckP combined nextFactor 2 (cfg.rounds[round + 1]!).foldingPowBits
    scPoint := point
    target := claim
    foldingChallenges := foldingChallenges ++ point
    needP (nextFactor ≤ currentVars)
    currentVars := currentVars - nextFactor
  -- The last round: the final polynomial's coefficients, and the last commitment's queries.
  let params := cfg.rounds[nRounds]!
  let factor := factorAt nRounds
  needP (factor ≤ logDomain)
  let logHeight := logDomain - factor
  let finalCoeffs ← readEFsP (2 ^ currentVars)
  let indices ← queryIndicesP logHeight params
  let folds ← openLeavesP root logHeight indices false factor scPoint
  needP ((List.zip indices folds).all fun (idx, fold) =>
    evalUnivariate finalCoeffs (domainPoint logHeight idx) == fold)
  -- The final sumcheck, and the weights at its point.
  let (finalPoint, finalClaim) ← sumcheckP target currentVars 2 0
  let mut challenges := foldingChallenges ++ finalPoint
  let mut weights : EF := 0
  let mut round := 0
  for (coefficients, statements) in roundConstraints do
    if round > 0 then challenges := challenges.drop (factorAt (round - 1))
    weights := weights + roundWeights challenges coefficients statements
    round := round + 1
  let finalValue := evalMultilinearByCoeffs finalCoeffs finalPoint.reverse
  needP (finalClaim == weights * finalValue)


/-! ## The verification -/

/-- The verification from the proof's first element on: what the transcript absorbed before is
the statement's. -/
def terminalBodyP (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : Nat) (publicInput : List F) (region : Region)
    (fixed : Fixed) : KP Unit := do
  let dims ← readBaseP (2 + tables.length)
  let logInvRate := (dims.getD 0 0).val
  let logMemory := (dims.getD 1 0).val
  let heights := (dims.drop 2).map (·.val)
  let withHeights := List.zip tables heights
  let tallest := heights.foldl max 0
  needP (profile.logInvRate == logInvRate)
  needP (16 ≤ logMemory && logMemory ≤ 26)
  needP (8 ≤ bytecodeLog && bytecodeLog ≤ 22)
  needP (max tallest bytecodeLog ≤ logMemory)
  needP (withHeights.all fun (t, h) => 8 ≤ h && h ≤ t.maxLogHeight)
  needP (region.start + region.values.length ≤ 2 ^ logMemory)
  -- The execution's stacked polynomial.
  let entries := 2 * 2 ^ logMemory + 2 ^ max bytecodeLog tallest
    + (withHeights.map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0
  let nVars := log2Ceil entries
  needP (profile.fits nVars)
  let some cfg := whirConfig logInvRate nVars | failure
  needP (cfg.logInvRate == logInvRate && cfg.numVariables == nVars)
  needP (cfg.firstFoldingFactor == profile.firstFoldingFactor
    && cfg.subsequentFoldingFactor == profile.subsequentFoldingFactor
    && cfg.rsDomainInitialReductionFactor == profile.rsDomainInitialReductionFactor
    && cfg.maxNumVariablesToSendCoeffs == profile.maxNumVariablesToSendCoeffs)
  needP (nVars + logInvRate ≤ 24 + cfg.firstFoldingFactor)
  -- 1. The execution's commitment, and the fixed one, which is the expected one.
  let primary ← readRootP
  needP (nVars == fixed.numVariables)
  let fixedRoot ← readRootP
  needP (fixedRoot == fixed.root)
  let gamma ← drawEFP
  absorbZerosP
  let beta ← drawEFsP 4
  let betaEq := evalEq beta
  let some fixedOffset := fixedProgramOffset nVars bytecodeLog fixed.programPrefix | failure
  let (sections, helperLength) := layout logMemory bytecodeLog withHeights
  needP (helperLength ≤ 2 ^ nVars)
  -- 2. The helpers' commitment.
  let helper ← readRootP
  absorbZerosP
  let eqPoint ← drawEFsP ((sections.map (·.logRows)).foldl max 0)
  let alpha ← drawEFP
  let balanceWeight ← drawEFP
  -- 3. The buses and the AIR constraints, all sections in one sumcheck.
  let (scPoint, scValue) ← sumcheckP 0 eqPoint.length 11 0
  let claims ← sections.mapM fun s => readEFsP s.claimCount
  let alphas := powers alpha ((sections.map (·.nConstraints)).foldl (· + ·) 0)
  needP (finalEvaluation gamma betaEq eqPoint alphas balanceWeight scPoint (List.zip sections claims) 0
    == scValue)
  -- 4. Every claim, as a statement on one of the three polynomials.
  let publicPoint ← drawEFsP 3
  let regionPoint ← drawEFsP (Nat.log2 region.values.length)
  let initial : List SparseStatement :=
    [{ totalNumVariables := nVars, point := publicPoint,
       values := [(0, evalMultilinearByEvals (publicInput.map EF.ofBase) publicPoint)] },
     { totalNumVariables := nVars, point := regionPoint,
       values := [(region.start / region.values.length,
         evalMultilinearByEvals (region.values.map EF.ofBase) regionPoint)] }]
  -- 5. The opening.
  verifyWhirManyP cfg batchingPowBits [primary, fixedRoot, helper]
    (groupedStatements nVars logMemory bytecodeLog fixedOffset sections claims scPoint beta
      withHeights initial fixed.statements)
  consumedP

end ZkLeanVM.Terminal
