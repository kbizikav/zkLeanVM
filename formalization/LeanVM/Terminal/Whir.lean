module

public import LeanVM.Terminal.Transcript

@[expose] public section

/-!
# The opening of several commitments at once (terminal form)

The terminal proof opens three committed polynomials of the same size with one WHIR
(`verify_linear_combination`, `leanvm/crates/whir/src/verify.rs`): the statements of each are
combined with powers of one challenge, the prover sends what each combination sums to on the
other polynomials, and from there on the opening is the plain one of `Σ_i λ^i f_i`, whose leaves
the first round's queries rebuild from one leaf of each tree at the same index.

The pure parts (`combineWhirConstraints`, `roundWeights`, the statements) are the statement's
(`LeanVMStatement.Verifier`); the transcript is Keccak's (`Transcript.lean`).
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Verifier

section
variable {m : Type → Type} [Monad m] (hash : List UInt8 → m (List UInt8))

/-- Sumcheck: `nRounds` polynomials of `degree + 1` coefficients, each with `h(0) + h(1)` the
running claim, an optional proof of work before each challenge. The point and the last claim. -/
def sumcheck (target : EF) (nRounds degree powBits : Nat) : KM m (List EF × EF) := do
  let mut target := target
  let mut point : List EF := []
  for _ in [0:nRounds] do
    let coeffs ← readEFs (degree + 1)
    need (coeffs.headD 0 + sum coeffs == target)
    checkPow hash powBits
    let challenge ← drawEF hash
    point := point ++ [challenge]
    target := evalUnivariate coeffs challenge
  pure (point, target)

/-- Reads a commitment: the root, then out-of-domain points drawn and their answers read. -/
def parseCommitment (numVariables nOod : Nat) : KM m WhirCommitment := do
  let root ← readRoot
  let oodPoints ← drawEFs hash nOod
  let oodAnswers ← readEFs nOod
  pure { numVariables, root, oodPoints, oodAnswers }

/-- A round's query indices, drawn after its proof of work. -/
def queryIndices (logHeight : Nat) (round : WhirRound) : KM m (List Nat) := do
  need (logHeight ≤ 24)
  checkPow hash round.queryPowBits
  drawIndices hash logHeight round.numQueries

/-- The leaves of the tree of `root` at `indices`, each folded at `foldPoint`. -/
def openLeaves (root : List F) (logHeight : Nat) (indices : List Nat) (baseLeaves : Bool)
    (foldingFactor : Nat) (foldPoint : List EF) : KM m (List EF) :=
  indices.mapM fun idx => do
    let opening ← nextOpening
    need (opening.leafData.length == (if baseLeaves then 1 else 5) * 2 ^ foldingFactor)
    verifyPath hash root logHeight idx opening
    let leaf := if baseLeaves then opening.leafData.map EF.ofBase else embedEF opening.leafData
    pure (evalMultilinearByEvals leaf foldPoint)

/-- The point of the domain of size `2^logHeight` at `idx`. -/
def domainPoint (logHeight idx : Nat) : EF := EF.ofBase ((twoAdicGenerator logHeight).pow idx)

/-- Folded values as statements on the next polynomial. -/
def stirStatements (logHeight nextVars : Nat) (indices : List Nat) (folds : List EF) :
    List SparseStatement :=
  List.zipWith
    (fun idx fold =>
      { totalNumVariables := nextVars,
        point := expandFromUnivariate (domainPoint logHeight idx) nextVars,
        values := [(0, fold)] })
    indices folds

/-- What a group of statements must be for the first batch. -/
def validGroup (numVariables : Nat) (group : List SparseStatement) : Bool :=
  !group.isEmpty && group.all fun s =>
    s.totalNumVariables == numVariables && !s.values.isEmpty && s.point.length ≤ numVariables
      && s.values.all fun v => v.1 < 2 ^ (numVariables - s.point.length)

/-- Rejects unless the proof opens the trees of `roots`, of polynomials of `cfg.numVariables`
variables committed without out-of-domain samples, each to its group of statements. -/
def verifyWhirMany (cfg : WhirConfig) (batchingPowBits : Nat) (roots : List (List F))
    (groups : List (List SparseStatement)) : KM m Unit := do
  let n := roots.length
  let nRounds := cfg.nRounds
  need (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs ≤ cfg.numVariables)
  need (cfg.subsequentFoldingFactor > 0 && nRounds ≥ 1 && cfg.rounds.length == nRounds + 1)
  need (cfg.commitmentOodSamples > 0 && 2 ≤ n && n ≤ 3 && groups.length == n)
  need (groups.all (validGroup cfg.numVariables))
  let nOod := cfg.commitmentOodSamples
  let factorAt := cfg.factorAt
  -- The first batch: one combination per group, and its sums on the other polynomials.
  absorbZeros
  let groupGamma ← drawEF hash
  let values := groups.map fun group => group.flatMap fun s => s.values.map (·.2)
  let coefficients := values.map fun vs => powers groupGamma vs.length
  let crossValues ← readEFs (n * (n - 1))
  let cross (i j : Nat) : EF :=
    if i = j then dotProduct (values.getD i []) (coefficients.getD i [])
    else crossValues.getD (i * (n - 1) + (if j < i then j else j - 1)) 0
  checkPow hash batchingPowBits
  absorbZeros
  let lambda ← drawEF hash
  let scalars := powers lambda n
  absorbZeros
  let oodPoints ← drawEFs hash nOod
  let oodAnswers ← readEFs nOod
  let oods : WhirCommitment := { numVariables := cfg.numVariables, root := [], oodPoints, oodAnswers }
  absorbZeros
  let theta ← drawEF hash
  let scales := powers theta (nOod + n)
  let initialCoefficients := scales.take nOod ++
    (List.range n).flatMap fun i => (coefficients.getD i []).map (scales.getD (nOod + i) 0 * ·)
  let claimed := dotProduct oodAnswers (scales.take nOod) + sum ((List.range n).map fun i =>
    scales.getD (nOod + i) 0 * sum ((List.range n).map fun j => scalars.getD j 0 * cross i j))
  let mut roundConstraints : List (List EF × List SparseStatement) :=
    [(initialCoefficients, oods.oodsConstraints ++ groups.flatten)]
  let (firstPoint, firstClaim) ← sumcheck hash claimed (factorAt 0) 2 (cfg.rounds[0]!).foldingPowBits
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
    need (factor ≤ logDomain)
    let logHeight := logDomain - factor
    let newCommitment ← parseCommitment hash currentVars params.oodSamples
    let indices ← queryIndices hash logHeight params
    let folds ←
      if round = 0 then do
        -- One leaf of each tree at every index, the trees in order.
        let perTree ← roots.mapM fun r => openLeaves hash r logHeight indices true factor scPoint
        pure ((List.range indices.length).map fun q =>
          dotProduct scalars (perTree.map fun folds => folds.getD q 0))
      else openLeaves hash root logHeight indices false factor scPoint
    let constraints := newCommitment.oodsConstraints ++
      stirStatements logHeight currentVars indices folds
    let reduction := if round = 0 then cfg.rsDomainInitialReductionFactor else 1
    need (reduction ≤ logDomain)
    logDomain := logDomain - reduction
    root := newCommitment.root
    absorbZeros
    let gamma ← drawEF hash
    let (combined, coefficients) := combineWhirConstraints target constraints gamma true
    roundConstraints := roundConstraints ++ [(coefficients, constraints)]
    let nextFactor := factorAt (round + 1)
    let (point, claim) ← sumcheck hash combined nextFactor 2 (cfg.rounds[round + 1]!).foldingPowBits
    scPoint := point
    target := claim
    foldingChallenges := foldingChallenges ++ point
    need (nextFactor ≤ currentVars)
    currentVars := currentVars - nextFactor
  -- The last round: the final polynomial's coefficients, and the last commitment's queries.
  let params := cfg.rounds[nRounds]!
  let factor := factorAt nRounds
  need (factor ≤ logDomain)
  let logHeight := logDomain - factor
  let finalCoeffs ← readEFs (2 ^ currentVars)
  let indices ← queryIndices hash logHeight params
  let folds ← openLeaves hash root logHeight indices false factor scPoint
  need ((List.zip indices folds).all fun (idx, fold) =>
    evalUnivariate finalCoeffs (domainPoint logHeight idx) == fold)
  -- The final sumcheck, and the weights at its point.
  let (finalPoint, finalClaim) ← sumcheck hash target currentVars 2 0
  let mut challenges := foldingChallenges ++ finalPoint
  let mut weights : EF := 0
  let mut round := 0
  for (coefficients, statements) in roundConstraints do
    if round > 0 then challenges := challenges.drop (factorAt (round - 1))
    weights := weights + roundWeights challenges coefficients statements
    round := round + 1
  let finalValue := evalMultilinearByCoeffs finalCoeffs finalPoint.reverse
  need (finalClaim == weights * finalValue)

end

end LeanVM.Terminal
