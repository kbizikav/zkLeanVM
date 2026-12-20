module

public import LeanVMStatement.Verifier.Pads

@[expose] public section

/-!
# The hiding WHIR opening, as the verifier checks it

The opening of a committed multilinear polynomial that reveals nothing beyond the statement's
values (eprint 2026/391), with an optional claim on pads. Transcribed from `ZkWhirConfig::verify`
(`leanvm/crates/whir/src/zk.rs`).

The verifier carries one relation, `⟨f, W⟩ + Σ_i ⟨ξ_i, u_i⟩ = target`: `f` the current oracle's
message, `W` a covector kept as the terms it is the sum of, `ξ_i` the messages of committed mask
codes and `u_i` their covectors. Each batch of masked sumcheck rounds folds `f`; each code switch
adds the old oracle's out-of-domain answers and opened rows as terms; the base case reads every
secret blinded by a one-time pad and checks the reveals against the oracles.

The parameters are `WhirConfig`'s, the queries being those the hiding rate needs
(`ZkWhirConfig::new`), with the number of spot checks on a mask code. A mask polynomial has
`zkWhirEll` coefficients and mask codes have rate `2^-zkWhirMaskLogInvRate`: both are part of the
mode (`zk_whir_mode_observation`).
-/

namespace LeanVMStatement.Verifier

/-- Coefficients of a sumcheck mask polynomial (`ZK_WHIR_ELL`). -/
def zkWhirEll : Nat := 3

/-- The rate of the mask codes (`ZK_WHIR_MASK_LOG_INV_RATE`). -/
def zkWhirMaskLogInvRate : Nat := 6

/-- A salt's fewest elements in a leaf (`ZK_LEAF_SALT`). -/
def zkLeafSalt : Nat := 4

/-- Elements of a leaf: a row of `width`, then its salt, which fills the last block of 8. -/
def leafWidth (width : Nat) : Nat := (width + zkLeafSalt + 7) / 8 * 8

/-- One committed oracle: `2^fold` columns over `2^(vars - fold)` message rows, at rate
`2^-logInvRate`, each column with `randomness` blinding coefficients (the rows opened). -/
structure Oracle where
  vars : Nat
  fold : Nat
  logInvRate : Nat
  randomness : Nat

def Oracle.logHeight (o : Oracle) : Nat := o.vars - o.fold + o.logInvRate

/-- The oracle a round opens (`ZkWhirConfig::oracle`). -/
def WhirConfig.oracle (cfg : WhirConfig) (index : Nat) : Oracle :=
  let earlier := List.range index
  { vars := cfg.numVariables - (earlier.map cfg.factorAt).foldl (· + ·) 0
    fold := cfg.factorAt index
    logInvRate := earlier.foldl
      (fun rate r =>
        rate + cfg.factorAt r - (if r = 0 then cfg.rsDomainInitialReductionFactor else 1))
      cfg.logInvRate
    randomness := (cfg.rounds.getD index default).numQueries }

/-- Log size of the domain of every mask code: the longest mask (a sumcheck mask, or a code
switch's: the old oracle's folded blinding and a pad per out-of-domain answer) with its blinding
coefficients, at the mask rate. -/
def WhirConfig.maskLogDomain (cfg : WhirConfig) : Nat :=
  let longest := ((cfg.rounds.take cfg.nRounds).map fun r => r.numQueries + r.oodSamples).foldl max
    zkWhirEll
  log2Ceil (longest + cfg.maskQueries) + zkWhirMaskLogInvRate

/-- One term of the covector `W`: `coeff · w`, with `w` the `eq` or next-row weight at `point` on
the slice `selector` of the hypercube. `skip` folding challenges were drawn before the term
appeared; the later ones bind its variables. -/
structure Term where
  selector : Nat
  selectorVars : Nat
  point : List EF
  isNext : Bool
  coeff : EF
  skip : Nat

/-- The term at `at_`, a point over all its variables. -/
def Term.evaluate (t : Term) (at_ : List EF) : EF :=
  let inner := at_.drop t.selectorVars
  let weight := if t.isNext then nextMle t.point inner else eqPoly t.point inner
  t.coeff * eqAtIndex at_ t.selector t.selectorVars * weight

namespace PadClaim

/-- The covector on the pads of the batched statement, and what it adds to the target: `alpha`
batches the statement's values, then this claim. -/
def batched (pads : PadClaim) (alpha : EF) : List EF × EF :=
  let (covector, coeff) := pads.corrections.foldl
    (fun ((covector, coeff) : Array EF × EF) correction =>
      (match correction with
        | some (pad, scale) => covector.modify pad (· + coeff * scale)
        | none => covector,
       coeff * alpha))
    (Array.replicate pads.covector.length 0, 1)
  (List.zipWith (fun c own => c + coeff * own) covector.toList pads.covector, coeff * pads.target)

/-- Pad `j` as a term of the opened covector. -/
def term (pads : PadClaim) (j : Nat) (coeff : EF) (numVariables : Nat) : Term :=
  { selector := pads.firstCell / 2 ^ pads.zeta.length + j
    selectorVars := numVariables - pads.zeta.length
    point := pads.zeta, isNext := false, coeff, skip := 0 }

/-- The claim is on cells of the polynomial, and names a pad for values of the statement. -/
def fits (pads : PadClaim) (statement : List SparseStatement) (numVariables : Nat) : Bool :=
  let cells := pads.covector.length * 2 ^ pads.zeta.length
  pads.corrections.length == (statement.map (·.values.length)).foldl (· + ·) 0
    && pads.firstCell % 2 ^ pads.zeta.length == 0
    && pads.firstCell + cells ≤ 2 ^ numVariables
    && pads.corrections.all fun
      | some (pad, _) => pad < pads.covector.length
      | none => true

end PadClaim

/-- Every statement is on the polynomial's variables, with a value, and its selectors name
slices (`valid_initial_statement`). -/
def validInitialStatement (statement : List SparseStatement) (numVariables : Nat) : Bool :=
  !statement.isEmpty && statement.all fun s =>
    s.totalNumVariables == numVariables && !s.values.isEmpty && s.point.length ≤ numVariables
      && s.values.all fun v => v.1 < 2 ^ (numVariables - s.point.length)

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

/-- Reads and authenticates rows of a salted tree at `indices`: `width` elements each, of the
base field or of the extension. -/
def readOpenings (root : List F) (indices : List Nat) (logHeight width : Nat) (baseField : Bool) :
    VerifierM m (List (List EF)) := do
  let baseWidth := if baseField then width else 5 * width
  indices.mapM fun index => do
    let opening ← nextMerkleOpening
    require (opening.leafData.length == leafWidth baseWidth)
    merkleVerifyPath π root logHeight index opening
    let row := opening.leafData.take baseWidth
    pure (if baseField then row.map EF.ofBase else embedEF row)

/-- Rows of oracle `index`, each folded at the challenges of its sumcheck batch. The first
oracle's cells are in the base field. -/
def readFoldedRows (cfg : WhirConfig) (root : List F) (index : Nat) (positions : List Nat)
    (gammas : List EF) : VerifierM m (List EF) := do
  let oracle := cfg.oracle index
  let rows ← readOpenings π root positions oracle.logHeight (2 ^ oracle.fold) (index == 0)
  pure (rows.map fun row => evalMultilinearByEvals row gammas)

/-- The relation the hiding verifier carries. -/
structure Relation where
  target : EF
  terms : List Term
  /-- The covector of every mask, in the order the prover committed them. -/
  masks : List (List EF)
  challenges : List EF

/-- A batch of `k` masked sumcheck rounds: the plain sumcheck on `eps · relation + masks`, each
round's mask a committed polynomial that joins the relation. -/
def replayBatch (rel : Relation) (k powBits : Nat) : VerifierM m Relation := do
  let maskSum ← nextEF π
  let eps ← sampleEF π
  let (gammas, claim) ← verifySumcheck π (eps * rel.target + maskSum) k (zkWhirEll - 1) powBits
  let scale := eps * ((EF.ofBase 2).pow k).inv
  pure { target := claim
         terms := rel.terms.map fun t => { t with coeff := t.coeff * eps }
         masks := rel.masks.map (·.map (· * scale)) ++ gammas.map (powers · zkWhirEll)
         challenges := rel.challenges ++ gammas }

/-- Rejects unless the proof opens the commitment `root` to `statement`, and `pads`' claim holds
of the pads. The folding point. -/
def verifyZkWhir (cfg : WhirConfig) (root : List F) (statement : List SparseStatement)
    (pads : Option PadClaim) : VerifierM m (List EF) := do
  let n := cfg.numVariables
  let nRounds := cfg.nRounds
  require (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs ≤ n)
  require (cfg.subsequentFoldingFactor > 0 && cfg.rounds.length == nRounds + 1)
  require (validInitialStatement statement n)
  require (pads.all (·.fits statement n))
  duplex π
  let alpha ← sampleEF π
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
  let mut maskRoots := [(← nextBaseScalars π 8, first.fold)]
  let mut rel ← replayBatch π { target, terms, masks := [], challenges := [] } first.fold
    (cfg.rounds.getD 0 default).foldingPowBits
  let mut activeRoot := root
  for round in [0:nRounds] do
    let params := cfg.rounds.getD round default
    let old := cfg.oracle round
    let new := cfg.oracle (round + 1)
    -- The code switch: the folded message is committed as a new oracle.
    let newRoot ← nextBaseScalars π 8
    maskRoots := maskRoots ++ [(← nextBaseScalars π 8, 1 + new.fold)]
    let rhos ← sampleEFs π params.oodSamples
    let oodAnswers ← nextEFs π params.oodSamples
    checkPowGrinding π params.queryPowBits
    require (old.logHeight ≤ 24)
    let indices ← sampleInRange π old.logHeight old.randomness
    let gammas := lastN rel.challenges old.fold
    let rowValues ← readFoldedRows π cfg activeRoot round indices gammas
    duplex π
    let nu ← sampleEF π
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
    rel ← replayBatch π
      { rel with target := switched, terms := rel.terms ++ newTerms, masks := rel.masks ++ [covector] }
      new.fold (cfg.rounds.getD (round + 1) default).foldingPowBits
    activeRoot := newRoot
  -- Base case: the reveals satisfy the relation, and they are what the oracles commit to.
  let last := cfg.oracle nRounds
  let finalVars := last.vars - last.fold
  let freshRoot ← nextBaseScalars π 8
  let blindRoot ← nextBaseScalars π 8
  let blindClaim ← nextEF π
  let gamma ← sampleEF π
  -- Coefficients of the code word: the message's, then the blinding.
  let finalMessage ← nextEFs π (2 ^ finalVars + last.randomness)
  let reveals ← rel.masks.mapM fun covector => nextEFs π (covector.length + cfg.maskQueries)
  let messageClaim := (List.zip reveals rel.masks).foldl
    (fun claim (reveal, covector) => claim - dotProduct reveal covector)
    (blindClaim + gamma * rel.target)
  checkPowGrinding π (cfg.rounds.getD nRounds default).queryPowBits
  require (last.logHeight ≤ 24)
  let positions ← sampleInRange π last.logHeight last.randomness
  let rowValues ← readFoldedRows π cfg activeRoot nRounds positions (lastN rel.challenges last.fold)
  let fresh ← readOpenings π freshRoot positions last.logHeight 1 false
  let generator := twoAdicGenerator last.logHeight
  for (position, value, fresh) in List.zip positions (List.zip rowValues fresh) do
    let a := EF.ofBase (generator.pow position)
    require (evalUnivariate finalMessage a == fresh.headD 0 + gamma * value)
  -- Every reveal is blind + gamma · mask: one random combination of them, checked at the same
  -- positions of every mask tree.
  duplex π
  let combination ← sampleEF π
  duplex π
  let logDomain := cfg.maskLogDomain
  require (logDomain ≤ 24)
  let positions ← sampleInRange π logDomain cfg.maskQueries
  let mut carried : List (List EF) := positions.map fun _ => []
  for (maskRoot, width) in maskRoots do
    let rows ← readOpenings π maskRoot positions logDomain width false
    carried := List.zipWith (· ++ ·) carried rows
  let blinds ← readOpenings π blindRoot positions logDomain rel.masks.length false
  let combinationPowers := powers combination reveals.length
  let longest := (reveals.map List.length).foldl max 0
  let combined := (List.range longest).map fun i =>
    dotProduct combinationPowers (reveals.map (·.getD i 0))
  let generator := twoAdicGenerator logDomain
  for (position, masks, blinds) in List.zip positions (List.zip carried blinds) do
    let y := EF.ofBase (generator.pow position)
    let rows := List.zipWith (fun blind mask => blind + gamma * mask) blinds masks
    require (evalUnivariate combined y == dotProduct combinationPowers rows)
  -- ⟨revealed message, W⟩, reduced to one point.
  let (finalPoint, claim) ← verifySumcheck π messageClaim finalVars 2 0
  let challenges := rel.challenges ++ finalPoint
  let messageAtPoint := evalMultilinearByCoeffs (finalMessage.take (2 ^ finalVars)) finalPoint.reverse
  let weightsAtPoint := sum (rel.terms.map fun t => t.evaluate (challenges.drop t.skip))
  require (claim == messageAtPoint * weightsAtPoint)
  pure challenges

end

end LeanVMStatement.Verifier
