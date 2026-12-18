module

public import ZkGuest.ReaderMaskedOpening
public import ZkLeanVM.Whir.ZkSteps

@[expose] public section

/-! Splitting the masked opening at its calls keeps the VerifierM state, including the Merkle paths, throughout the four switches. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir

def switchThen {α : Type} (cfg : WhirConfig) (round : ℕ) (s : ZSt)
    (next : List F → List F → Relation → VerifierM Id α) : VerifierM Id α := do
  let newRoot ← nextBaseScalars Poseidon.permute 8
  let maskRoot ← nextBaseScalars Poseidon.permute 8
  let rhos ← sampleEFs Poseidon.permute (cfg.rounds.getD round default).oodSamples
  let oodAnswers ← nextEFs Poseidon.permute (cfg.rounds.getD round default).oodSamples
  checkPowGrinding Poseidon.permute (cfg.rounds.getD round default).queryPowBits
  require (decide ((cfg.oracle round).logHeight ≤ 24))
  let indices ← sampleInRange Poseidon.permute (cfg.oracle round).logHeight (cfg.oracle round).randomness
  let rowValues ← readFoldedRows Poseidon.permute cfg s.2.2 round indices
    (lastN s.2.1.challenges (cfg.oracle round).fold)
  Verifier.duplex Poseidon.permute
  let nu ← sampleEF Poseidon.permute
  let sw ← forIn (swAnswers (cfg.oracle round).logHeight
      ((cfg.oracle round).randomness + (cfg.rounds.getD round default).oodSamples)
      (cfg.oracle round).randomness rhos oodAnswers indices rowValues)
    (List.replicate ((cfg.oracle round).randomness + (cfg.rounds.getD round default).oodSamples)
      (0 : EF), ([] : List Term), s.2.1.target, nu)
    fun x st => (pure (ForInStep.yield
      (swStep (cfg.oracle (round + 1)).vars
        ((cfg.oracle round).randomness + (cfg.rounds.getD round default).oodSamples)
        s.2.1.challenges.length nu st x)) : VerifierM Id (ForInStep (List EF × List Term × EF × EF)))
  next newRoot maskRoot (swRel s.2.1 sw)

def switchStep (cfg : WhirConfig) (round : ℕ) (s : ZSt) : VerifierM Id (ForInStep ZSt) :=
  switchThen cfg round s fun newRoot maskRoot switched => do
    let rel ← replayBatch Poseidon.permute switched (cfg.oracle (round + 1)).fold
      (cfg.rounds.getD (round + 1) default).foldingPowBits
    pure (ForInStep.yield (s.1 ++ [(maskRoot, 1 + (cfg.oracle (round + 1)).fold)], rel, newRoot))

def finalCheck (cfg : WhirConfig) (s : ZSt) (blindClaim gamma : EF)
    (finalMessage : List EF) (reveals : List (List EF)) : VerifierM Id (List EF) := do
  let x ← verifySumcheck Poseidon.permute
    ((List.zip reveals s.2.1.masks).foldl
      (fun claim (x : List EF × List EF) => claim - dotProduct x.1 x.2)
      (blindClaim + gamma * s.2.1.target))
    ((cfg.oracle cfg.nRounds).vars - (cfg.oracle cfg.nRounds).fold) 2 0
  require (x.2 == evalMultilinearByCoeffs
      (finalMessage.take (2 ^ ((cfg.oracle cfg.nRounds).vars - (cfg.oracle cfg.nRounds).fold)))
      x.1.reverse
    * sum (s.2.1.terms.map fun t => t.evaluate ((s.2.1.challenges ++ x.1).drop t.skip)))
  pure (s.2.1.challenges ++ x.1)

def maskChecks (cfg : WhirConfig) (s : ZSt) (blindRoot : List F) (blindClaim gamma : EF)
    (finalMessage : List EF) (reveals : List (List EF)) : VerifierM Id (List EF) := do
  Verifier.duplex Poseidon.permute
  let combination ← sampleEF Poseidon.permute
  Verifier.duplex Poseidon.permute
  require (decide (cfg.maskLogDomain ≤ 24))
  let positions ← sampleInRange Poseidon.permute cfg.maskLogDomain cfg.maskQueries
  let carried ← forIn s.1 (positions.map fun _ => ([] : List EF)) fun x carried => (do
    let rows ← readOpenings Poseidon.permute x.1 positions cfg.maskLogDomain x.2 false
    pure (ForInStep.yield (List.zipWith (· ++ ·) carried rows)) :
      VerifierM Id (ForInStep (List (List EF))))
  let blinds ← readOpenings Poseidon.permute blindRoot positions cfg.maskLogDomain s.2.1.masks.length false
  forIn (List.zip positions (List.zip carried blinds)) PUnit.unit fun x _ => (do
    require (evalUnivariate
        ((List.range ((reveals.map List.length).foldl max 0)).map fun i =>
          dotProduct (powers combination reveals.length) (reveals.map (·.getD i 0)))
        (EF.ofBase ((twoAdicGenerator cfg.maskLogDomain).pow x.1))
      == dotProduct (powers combination reveals.length)
        (List.zipWith (fun blind mask => blind + gamma * mask) x.2.2 x.2.1))
    pure (ForInStep.yield PUnit.unit) : VerifierM Id (ForInStep PUnit))
  finalCheck cfg s blindClaim gamma finalMessage reveals

/-- The base case, after its reveals. -/
def baseChecks (cfg : WhirConfig) (s : ZSt) (freshRoot blindRoot : List F) (blindClaim gamma : EF)
    (finalMessage : List EF) (reveals : List (List EF)) : VerifierM Id (List EF) := do
  checkPowGrinding Poseidon.permute (cfg.rounds.getD cfg.nRounds default).queryPowBits
  require (decide ((cfg.oracle cfg.nRounds).logHeight ≤ 24))
  let positions ← sampleInRange Poseidon.permute (cfg.oracle cfg.nRounds).logHeight
    (cfg.oracle cfg.nRounds).randomness
  let rowValues ← readFoldedRows Poseidon.permute cfg s.2.2 cfg.nRounds positions
    (lastN s.2.1.challenges (cfg.oracle cfg.nRounds).fold)
  let fresh ← readOpenings Poseidon.permute freshRoot positions (cfg.oracle cfg.nRounds).logHeight 1 false
  forIn (List.zip positions (List.zip rowValues fresh)) PUnit.unit fun x _ => (do
    require (evalUnivariate finalMessage
        (EF.ofBase ((twoAdicGenerator (cfg.oracle cfg.nRounds).logHeight).pow x.1))
      == x.2.2.headD 0 + gamma * x.2.1)
    pure (ForInStep.yield PUnit.unit) : VerifierM Id (ForInStep PUnit))
  maskChecks cfg s blindRoot blindClaim gamma finalMessage reveals

/-- The base case. -/
def baseCase (cfg : WhirConfig) (s : ZSt) : VerifierM Id (List EF) := do
  let freshRoot ← nextBaseScalars Poseidon.permute 8
  let blindRoot ← nextBaseScalars Poseidon.permute 8
  let blindClaim ← nextEF Poseidon.permute
  let gamma ← sampleEF Poseidon.permute
  let finalMessage ← nextEFs Poseidon.permute
    (2 ^ ((cfg.oracle cfg.nRounds).vars - (cfg.oracle cfg.nRounds).fold)
      + (cfg.oracle cfg.nRounds).randomness)
  let reveals ← s.2.1.masks.mapM fun covector => nextEFs Poseidon.permute (covector.length + cfg.maskQueries)
  baseChecks cfg s freshRoot blindRoot blindClaim gamma finalMessage reveals

def openRounds (cfg : WhirConfig) (root : List F) (initial : Relation) :
    VerifierM Id (List EF) := do
  let maskRoot ← nextBaseScalars Poseidon.permute 8
  let rel ← replayBatch Poseidon.permute initial (cfg.oracle 0).fold
    (cfg.rounds.getD 0 default).foldingPowBits
  let s ← forIn (List.range' 0 cfg.nRounds)
    (([(maskRoot, (cfg.oracle 0).fold)], rel, root) : ZSt) (switchStep cfg)
  baseCase cfg s

theorem whir_eq (cfg : WhirConfig) (root : List F) (ss : List SparseStatement) (pc : PadClaim) :
    verifyZkWhir (m := Id) Poseidon.permute cfg root ss (some pc) = (do
      require (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs ≤ cfg.numVariables)
      require (cfg.subsequentFoldingFactor > 0 && cfg.rounds.length == cfg.nRounds + 1)
      require (validInitialStatement ss cfg.numVariables)
      require (pc.fits ss cfg.numVariables)
      Verifier.duplex Poseidon.permute
      let alpha ← sampleEF Poseidon.permute
      openRounds cfg root (startRel ss (some pc) cfg.numVariables alpha)) := by
  unfold verifyZkWhir
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

end ZkGuest.Reader.Masked
