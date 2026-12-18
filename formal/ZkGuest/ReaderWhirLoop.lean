module

public import ZkGuest.ReaderWhirBatch
public import ZkGuest.ReaderFolding
public import ZkGuest.ReaderStir
public import ZkLeanVM.Whir.Sound

@[expose] public section

/-! Expose the verifier at each folding boundary without evaluating the fixed program or its statements. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

abbrev History := List (List EF × List SparseStatement)

def continueWhir (cfg : WhirConfig) (i : ℕ) (s : Whir.St) (combined : EF × List EF) :
    VerifierM Id (ForInStep Whir.St) := do
  let params := cfg.rounds[i]!
  let k := cfg.factorAt i
  let (sc, claim) ← verifySumcheck Poseidon.permute combined.1 k 2 params.foldingPowBits
  require (k ≤ s.1 ∧ k ≤ s.2.1)
  let commit ← WhirCommitment.parse Poseidon.permute (s.1 - k) params.oodSamples
  let stir ← whirQueries Poseidon.permute s.2.2.2.2.1.root (s.2.1 - k) params (i == 0)
    k (s.1 - k) sc
  let reduction := if i = 0 then cfg.rsDomainInitialReductionFactor else 1
  require (reduction ≤ s.2.1)
  pure (.yield (s.1 - k, s.2.1 - reduction, claim, commit.oodsConstraints ++ stir, commit,
    s.2.2.2.2.2.1 ++ [(combined.2, s.2.2.2.1)], s.2.2.2.2.2.2 ++ sc))

def whirTurn (cfg : WhirConfig) (i : ℕ) (s : Whir.St) : VerifierM Id (ForInStep Whir.St) := do
  Verifier.duplex Poseidon.permute
  let gamma ← sampleEF Poseidon.permute
  continueWhir cfg i s (combineWhirConstraints s.2.2.1 s.2.2.2.1 gamma (i > 0))

def finalChecks (coeffs : List EF) (stir : List SparseStatement) : VerifierM Id PUnit :=
  forIn stir PUnit.unit fun statement _ => do
    let value := evalUnivariate coeffs (statement.point.headD 0)
    require (statement.values.all fun v => v.2 == value)
    pure (.yield PUnit.unit)

abbrev WeightState := List EF × EF × ℕ

def addWeights (cfg : WhirConfig) (x : List EF × List SparseStatement) (s : WeightState) :
    VerifierM Id (ForInStep WeightState) :=
  if s.2.2 > 0 then
    let tail := s.1.drop (cfg.factorAt (s.2.2 - 1))
    pure (.yield (tail, s.2.1 + roundWeights tail x.1 x.2, s.2.2 + 1))
  else pure (.yield (s.1, s.2.1 + roundWeights s.1 x.1 x.2, s.2.2 + 1))

def weightSum (cfg : WhirConfig) (history : History) (ch : List EF) :
    VerifierM Id WeightState :=
  forIn history (ch, (0 : EF), 0) (addWeights cfg)

def finishWhir (cfg : WhirConfig) (s : Whir.St) (combined : EF × List EF) :
    VerifierM Id Unit := do
  let i := cfg.nRounds
  let params := cfg.rounds[i]!
  let k := cfg.factorAt i
  let (sc, claim) ← verifySumcheck Poseidon.permute combined.1 k 2 params.foldingPowBits
  require (k ≤ s.1 ∧ k ≤ s.2.1)
  let coeffs ← nextEFs Poseidon.permute (2 ^ (s.1 - k))
  let stir ← whirQueries Poseidon.permute s.2.2.2.2.1.root (s.2.1 - k) params (i == 0)
    k (s.1 - k) sc
  let _ ← finalChecks coeffs stir
  let (pt, last) ← verifySumcheck Poseidon.permute claim (s.1 - k) 2 0
  let acc ← weightSum cfg (s.2.2.2.2.2.1 ++ [(combined.2, s.2.2.2.1)])
    (s.2.2.2.2.2.2 ++ sc ++ pt)
  require (last == acc.2.1 * evalMultilinearByCoeffs coeffs pt.reverse)

def whirLast (cfg : WhirConfig) (s : Whir.St) : VerifierM Id Unit := do
  Verifier.duplex Poseidon.permute
  let gamma ← sampleEF Poseidon.permute
  finishWhir cfg s (combineWhirConstraints s.2.2.1 s.2.2.2.1 gamma (cfg.nRounds > 0))

theorem whir_eq (cfg : WhirConfig) (w : WhirCommitment) (xs : List SparseStatement) :
    verifyWhir (m := Id) Poseidon.permute cfg w xs = (do
      require (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs ≤ cfg.numVariables)
      require (cfg.subsequentFoldingFactor > 0)
      require (cfg.rounds.length == cfg.nRounds + 1)
      let s ← forIn (List.range' 0 cfg.nRounds)
        ((cfg.numVariables, cfg.numVariables + cfg.logInvRate, (0 : EF), w.oodsConstraints ++ xs,
          w, [], []) : Whir.St) (whirTurn cfg)
      whirLast cfg s) := by
  unfold verifyWhir
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

end ZkGuest.Reader
