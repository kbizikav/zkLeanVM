module

public import ZkSolidity.Program

@[expose] public section

namespace ZkSolidity.Node

open ZkStatement ZkStatement.Verifier

/-- The profile of the exported Node. The equality to the checked entry is
proved in `ZkSolidity.Node`, keeping the executable free of proof dependencies. -/
def profile : Profile where
  securityBits := 100
  grindingBits := 28
  firstFoldingFactor := 5
  subsequentFoldingFactor := 4
  rsDomainInitialReductionFactor := 1
  maxNumVariablesToSendCoeffs := 6
  logInvRate := 6

def config : WhirConfig where
  logInvRate := profile.logInvRate
  numVariables := 23
  commitmentOodSamples := 1
  firstFoldingFactor := profile.firstFoldingFactor
  subsequentFoldingFactor := profile.subsequentFoldingFactor
  maxNumVariablesToSendCoeffs := profile.maxNumVariablesToSendCoeffs
  rsDomainInitialReductionFactor := profile.rsDomainInitialReductionFactor
  rounds := [⟨25, 1, 28, 0⟩, ⟨15, 1, 28, 0⟩, ⟨12, 1, 25, 0⟩, ⟨10, 0, 23, 4⟩]

def key (capacity lifted fixedRoot : List F) : Key :=
  ⟨config, 17, capacity, lifted, fixedRoot⟩

end ZkSolidity.Node
