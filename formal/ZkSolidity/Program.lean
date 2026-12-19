module

public import ZkLeanVM.Chain.Input
public import ZkLeanVM.Terminal.Keccak

@[expose] public section

/-!
# Inputs to LeanVmGroupedTerminalVerifier.verify

The argument called `pinned` in Solidity goes over the wire. Its configuration must be
selected by the caller independently of the proof. Only the two evaluation claims, the
application root, the root value, the transcript and the opening bytes come from the proof.
-/

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal ZkLeanVM.Chain

namespace Abi

-- BEGIN solc (tools/gen_solidity.py)
structure Round where
  variables : Nat
  fold : Nat
  domainSize : Nat
  generator : F
  queries : Nat
  ood : Nat
  queryPow : Nat
  foldingPow : Nat
  deriving DecidableEq

structure Schedule where
  variables : Nat
  firstFold : Nat
  nextFold : Nat
  commitmentOod : Nat
  firstPow : Nat
  finalRounds : Nat
  rounds : List Round
  finalRound : Round
  openingsCodec : Nat
  deriving DecidableEq

structure Root where
  bytecodeLog : Nat
  endingPc : Nat
  rate : Nat
  capacity : List F
  whir : Schedule
  deriving DecidableEq

structure FixedPrograms where
  modeTag : Nat
  batchingPowBits : Nat
  programDimensions : List Nat
  secondaryActualDataLength : Nat
  secondaryStatementPublicMemoryOffsets : List Nat
  secondaryStatementPointPrefixLengths : List Nat
  secondaryStatementPointPrefixes : List EF
  executionBytecodePointPrefix : List EF
  expectedSecondaryRoot : List F
  deriving DecidableEq

structure Program where
  root : Root
  fixedPrograms : FixedPrograms
  liftedCapacity : List F
  deriving DecidableEq
-- END solc

end Abi

abbrev ConfigTable := Nat → Nat → Option WhirConfig

structure Key where
  cfg : WhirConfig
  bytecodeLog : Nat
  initialCapacity : List F
  liftedCapacity : List F
  fixedRoot : List F

/-- The checking table and profile authorize this key. All conditions are independent
of the proof, its dimensions and the actual Fiat–Shamir draws. -/
structure Key.Pinned (k : Key) (table : ConfigTable) (profile : Profile) : Prop where
  capacity : k.initialCapacity.length = 8
  lifted : k.liftedCapacity.length = 8
  root : k.fixedRoot.length = 8
  fits : profile.fits k.cfg.numVariables = true
  valid : (profile.valid && !profile.zkWhir && profile.securityBits ≤ 120) = true
  tableRow : table profile.logInvRate k.cfg.numVariables = some k.cfg
  rate : k.cfg.logInvRate = profile.logInvRate
  first : k.cfg.firstFoldingFactor = profile.firstFoldingFactor
  subsequent : k.cfg.subsequentFoldingFactor = profile.subsequentFoldingFactor
  reduction : k.cfg.rsDomainInitialReductionFactor = profile.rsDomainInitialReductionFactor
  coeffs : k.cfg.maxNumVariablesToSendCoeffs = profile.maxNumVariablesToSendCoeffs
  rounds : k.cfg.rounds.length = k.cfg.nRounds + 1

def Key.padding (k : Key) : Nat := k.cfg.numVariables - k.bytecodeLog - 6

def Key.sparkPrefix (k : Key) : List EF := List.replicate (k.padding + 1) 0

def Key.liftPrefix (k : Key) : List EF := List.replicate k.padding 0 ++ [1, 0]

namespace Whir

def remainingVariables (cfg : WhirConfig) (i : Nat) : Nat :=
  cfg.numVariables - cfg.firstFoldingFactor - i * cfg.subsequentFoldingFactor

def logDomain (cfg : WhirConfig) (i : Nat) : Nat :=
  cfg.numVariables + cfg.logInvRate -
    (if i = 0 then 0 else cfg.rsDomainInitialReductionFactor + (i - 1))

def height (cfg : WhirConfig) (i : Nat) : Nat := logDomain cfg i - cfg.factorAt i

def reduction (cfg : WhirConfig) (i : Nat) : Nat :=
  if i = 0 then cfg.rsDomainInitialReductionFactor else 1

structure Round where
  variables : Nat
  fold : Nat
  height : Nat
  generator : F
  queries : Nat
  ood : Nat
  queryPow : Nat
  foldingPow : Nat

def roundAt (cfg : WhirConfig) (i : Nat) : Round where
  variables := remainingVariables cfg i
  fold := cfg.factorAt i
  height := height cfg i
  generator := twoAdicGenerator (height cfg i)
  queries := cfg.rounds[i]!.numQueries
  ood := cfg.rounds[i]!.oodSamples
  queryPow := cfg.rounds[i]!.queryPowBits
  foldingPow := if i < cfg.nRounds then cfg.rounds[i+1]!.foldingPowBits else 0

def encodeRound (cfg : WhirConfig) (i : Nat) : Abi.Round :=
  let r := roundAt cfg i
  ⟨r.variables, r.fold, 2 ^ logDomain cfg i, r.generator, r.queries, r.ood, r.queryPow,
    r.foldingPow⟩

def encodeSchedule (cfg : WhirConfig) : Abi.Schedule where
  variables := cfg.numVariables
  firstFold := cfg.firstFoldingFactor
  nextFold := cfg.subsequentFoldingFactor
  commitmentOod := cfg.commitmentOodSamples
  firstPow := cfg.rounds[0]!.foldingPowBits
  finalRounds := remainingVariables cfg cfg.nRounds
  rounds := (List.range cfg.nRounds).map (encodeRound cfg)
  finalRound := {encodeRound cfg cfg.nRounds with ood := 0, foldingPow := 0}
  openingsCodec := 1

end Whir

def Abi.Round.params (r : Abi.Round) : Whir.Round :=
  ⟨r.variables, r.fold, Nat.log2 r.domainSize - r.fold, r.generator,
   r.queries, r.ood, r.queryPow, r.foldingPow⟩

def Abi.Schedule.factorAt (cfg : Abi.Schedule) (i : Nat) : Nat :=
  if i = 0 then cfg.firstFold else cfg.nextFold

/-- Only the final query ignores its OOD and next-fold work fields. -/
def Abi.Program.normalized (p : Abi.Program) : Abi.Program :=
  {p with root.whir.finalRound := {p.root.whir.finalRound with ood := 0, foldingPow := 0}}

/-- The on-wire program specified by a preselected Lean key. -/
def Key.program (k : Key) : Abi.Program :=
  let spark := k.bytecodeLog + 5
  let lift := k.bytecodeLog + 4
  let off := 16 + (((lift + 1) * 5 + 7) / 8 * 8)
  let fixed : Abi.FixedPrograms := {
    modeTag := 0x32570001
    batchingPowBits := 2
    programDimensions := [spark, lift, lift]
    secondaryActualDataLength := 2 ^ spark + 2 ^ lift + 2 ^ lift
    secondaryStatementPublicMemoryOffsets := [off, 8]
    secondaryStatementPointPrefixLengths := [k.sparkPrefix.length, k.liftPrefix.length]
    secondaryStatementPointPrefixes := k.sparkPrefix ++ k.liftPrefix
    executionBytecodePointPrefix := List.replicate k.padding 0 ++ [1, 1]
    expectedSecondaryRoot := k.fixedRoot }
  ⟨⟨k.bytecodeLog, 2 ^ k.bytecodeLog - 1, k.cfg.logInvRate, k.initialCapacity,
    Whir.encodeSchedule k.cfg⟩, fixed, k.liftedCapacity⟩

end ZkSolidity
