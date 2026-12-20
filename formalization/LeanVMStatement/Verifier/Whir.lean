module

public import LeanVMStatement.Verifier.Merkle
public import LeanVMStatement.Verifier.Poly

@[expose] public section

/-!
# Sumcheck and WHIR, as the verifier checks them

The plain (not hiding) opening of one committed multilinear polynomial against statements
`⟨f, w⟩ = v`, each weight `w` an `eq` (or next-row) polynomial on the low variables times a
selector on the high ones. Transcribed from the Python reference (`verify_sumcheck`,
`verify_whir`, `leanvm/crates/lean_prover/python-verifier/verifier.py`), with the parameters the
reference fixes (folding factors 9 and 5, 8 variables sent, first domain reduction 5) taken from
the configuration, as the Rust takes them from a profile (`leanvm/crates/whir/src/verify.rs`,
`config.rs`).

The numbers of queries and out-of-domain samples and the grinding bits are data here. The Rust
derives them from a security target; how much soundness a given table gives is the theorem's
business, not the verifier's.
-/

namespace LeanVMStatement.Verifier

/-- A statement on a committed polynomial `f` of `totalNumVariables` variables: for each
`(selector, value)`, `Σ_x w(x) f(selector, x) = value`, the selector being the high variables
(as an index) and `w = eq(point, ·)`, or the next-row polynomial at `point` if `isNext`. The
values are field elements, or what a masked proof has in their place (`Affine`). -/
structure Statement (V : Type) where
  totalNumVariables : Nat
  point : List EF
  values : List (Nat × V)
  isNext : Bool := false

abbrev SparseStatement : Type := Statement EF

/-- One WHIR round's parameters. The last round has no out-of-domain sample. -/
structure WhirRound where
  numQueries : Nat
  oodSamples : Nat
  queryPowBits : Nat
  foldingPowBits : Nat
  deriving Inhabited

/-- The parameters of one opening: `rounds` has one entry per folding round, the final one last. -/
structure WhirConfig where
  logInvRate : Nat
  numVariables : Nat
  commitmentOodSamples : Nat
  firstFoldingFactor : Nat
  subsequentFoldingFactor : Nat
  maxNumVariablesToSendCoeffs : Nat
  rsDomainInitialReductionFactor : Nat
  rounds : List WhirRound
  /-- Of a hiding opening (`ZkWhir`): the spot checks on each mask code. -/
  maskQueries : Nat := 0

/-- The variables a round folds. -/
def WhirConfig.factorAt (cfg : WhirConfig) (round : Nat) : Nat :=
  if round = 0 then cfg.firstFoldingFactor else cfg.subsequentFoldingFactor

/-- The number of rounds that commit to a folded polynomial; one more round sends the last. -/
def WhirConfig.nRounds (cfg : WhirConfig) : Nat :=
  (cfg.numVariables - cfg.firstFoldingFactor - cfg.maxNumVariablesToSendCoeffs
    + cfg.subsequentFoldingFactor - 1) / cfg.subsequentFoldingFactor

/-- A commitment as the verifier holds it: the root, and the out-of-domain points and answers. -/
structure WhirCommitment where
  numVariables : Nat
  root : List F
  oodPoints : List EF
  oodAnswers : List EF

/-- The out-of-domain answers as statements: `f(p, p^2, p^4, ...) = answer`. -/
def WhirCommitment.oodsConstraints (c : WhirCommitment) : List SparseStatement :=
  List.zipWith
    (fun p answer =>
      { totalNumVariables := c.numVariables, point := expandFromUnivariate p c.numVariables,
        values := [(0, answer)] })
    c.oodPoints c.oodAnswers

/-- A generator of the subgroup of order `2^bits` (`bits ≤ 24`): a power of `0x6AC49F88`, of
order `2^24`. -/
def twoAdicGenerator (bits : Nat) : F := (natToF 0x6AC49F88).pow (2 ^ (24 - bits))

/-- The claim with the statements' values added, weighted by powers of `gamma`: from `gamma^0`,
or from `gamma^1` when the claim carries a previous sum. Also the weights. -/
def combineWhirConstraints (target : EF) (constraints : List SparseStatement) (gamma : EF)
    (hasPreviousSum : Bool) : EF × List EF :=
  let values := constraints.flatMap fun s => s.values.map (·.2)
  let offset := if hasPreviousSum then 1 else 0
  let coefficients := (powers gamma (values.length + offset)).drop offset
  (target + dotProduct coefficients values, coefficients)

/-- The weight polynomials of one round's statements at the final point, summed with the round's
coefficients. `challenges` is the folding point from that round on. -/
def roundWeights (challenges coefficients : List EF) (statements : List SparseStatement) : EF :=
  let terms := statements.flatMap fun s =>
    let suffix := challenges.drop (challenges.length - s.point.length)
    let evalSuffix := if s.isNext then nextMle s.point suffix else eqPoly s.point suffix
    let selectorVars := s.totalNumVariables - s.point.length
    s.values.map fun v => eqAtIndex challenges v.1 selectorVars * evalSuffix
  dotProduct terms coefficients

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

/-- Sumcheck: `nRounds` polynomials of `degree + 1` coefficients, each with `h(0) + h(1)` the
running claim, an optional proof of work before each challenge. The point and the last claim. -/
def verifySumcheck (target : EF) (nRounds degree powBits : Nat) : VerifierM m (List EF × EF) := do
  let mut target := target
  let mut point : List EF := []
  for _ in [0:nRounds] do
    let coeffs ← nextEFs π (degree + 1)
    require (coeffs.headD 0 + sum coeffs == target)
    checkPowGrinding π powBits
    let challenge ← sampleEF π
    point := point ++ [challenge]
    target := evalUnivariate coeffs challenge
  pure (point, target)

/-- Reads a commitment: the root, then out-of-domain points sampled and their answers read. -/
def WhirCommitment.parse (numVariables nOod : Nat) : VerifierM m WhirCommitment := do
  let root ← nextBaseScalars π 8
  let oodPoints ← sampleEFs π nOod
  let oodAnswers ← nextEFs π nOod
  pure { numVariables, root, oodPoints, oodAnswers }

/-- The queries of one round: indices sampled after a proof of work; at each, the leaf of the
tree of `root` is opened and folded at the round's challenges `foldPoint`. The folded values, as
statements on the next polynomial. First-round leaves hold base-field cells. -/
def whirQueries (root : List F) (logHeight : Nat) (round : WhirRound) (baseLeaves : Bool)
    (foldingFactor nextVars : Nat) (foldPoint : List EF) : VerifierM m (List SparseStatement) := do
  require (logHeight ≤ 24)
  checkPowGrinding π round.queryPowBits
  let indices ← sampleInRange π logHeight round.numQueries
  indices.mapM fun idx => do
    let opening ← nextMerkleOpening
    merkleVerifyPath π root logHeight idx opening
    require (opening.leafData.length == (if baseLeaves then 1 else 5) * 2 ^ foldingFactor)
    let leaf := if baseLeaves then opening.leafData.map EF.ofBase else embedEF opening.leafData
    let leafEval := evalMultilinearByEvals leaf foldPoint
    let x := EF.ofBase ((twoAdicGenerator logHeight).pow idx)
    pure { totalNumVariables := nextVars, point := expandFromUnivariate x nextVars,
           values := [(0, leafEval)] }

/-- Rejects unless the proof opens `commitment` to `statements`. -/
def verifyWhir (cfg : WhirConfig) (commitment : WhirCommitment)
    (statements : List SparseStatement) : VerifierM m Unit := do
  require (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs ≤ cfg.numVariables)
  require (cfg.subsequentFoldingFactor > 0)
  let nRounds := cfg.nRounds
  require (cfg.rounds.length == nRounds + 1)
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
    duplex π
    let gamma ← sampleEF π
    let (combined, coefficients) := combineWhirConstraints target constraints gamma (round > 0)
    roundConstraints := roundConstraints ++ [(coefficients, constraints)]
    let (scPoint, claim) ← verifySumcheck π combined factor 2 params.foldingPowBits
    target := claim
    foldingChallenges := foldingChallenges ++ scPoint
    require (factor ≤ currentVars ∧ factor ≤ logDomain)
    currentVars := currentVars - factor
    let newCommitment ← WhirCommitment.parse π currentVars params.oodSamples
    let stir ← whirQueries π commitment.root (logDomain - factor) params (round == 0) factor
      currentVars scPoint
    constraints := newCommitment.oodsConstraints ++ stir
    let reduction := if round = 0 then cfg.rsDomainInitialReductionFactor else 1
    require (reduction ≤ logDomain)
    logDomain := logDomain - reduction
    commitment := newCommitment
  -- The last round: fold, read the final polynomial's coefficients, query the current commitment.
  let params := cfg.rounds[nRounds]!
  let factor := factorAt nRounds
  duplex π
  let gamma ← sampleEF π
  let (combined, coefficients) := combineWhirConstraints target constraints gamma (nRounds > 0)
  roundConstraints := roundConstraints ++ [(coefficients, constraints)]
  let (scPoint, claim) ← verifySumcheck π combined factor 2 params.foldingPowBits
  foldingChallenges := foldingChallenges ++ scPoint
  require (factor ≤ currentVars ∧ factor ≤ logDomain)
  currentVars := currentVars - factor
  let finalCoeffs ← nextEFs π (2 ^ currentVars)
  let finalStir ← whirQueries π commitment.root (logDomain - factor) params (nRounds == 0) factor
    currentVars scPoint
  for statement in finalStir do
    let value := evalUnivariate finalCoeffs (statement.point.headD 0)
    require (statement.values.all fun v => v.2 == value)
  -- The final sumcheck, and the weights at its point.
  let (finalPoint, finalClaim) ← verifySumcheck π claim currentVars 2 0
  let mut challenges := foldingChallenges ++ finalPoint
  let mut weights : EF := 0
  let mut round := 0
  for (coefficients, statements) in roundConstraints do
    if round > 0 then challenges := challenges.drop (factorAt (round - 1))
    weights := weights + roundWeights challenges coefficients statements
    round := round + 1
  let finalValue := evalMultilinearByCoeffs finalCoeffs finalPoint.reverse
  require (finalClaim == weights * finalValue)

end

end LeanVMStatement.Verifier
