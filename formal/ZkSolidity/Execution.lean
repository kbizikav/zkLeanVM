module

public import ZkSolidity.Grouped

@[expose] public section

/-!
# Successful returns from the grouped terminal verifier

The result records the paths recovered during the batch checks. Neither the
return value of the contract (a program identifier) nor a second proof is used
to select paths. Transcript and opening exhaustion commute with the final pure
weight check and are tested once, on return.
-/

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

structure Claimed where
  roots : Whir.Roots
  dims : Dimensions
  slots : List (List EF)
  point : List EF
  beta : List EF
  initial : List SparseStatement

def readClaims (d : Dimensions) : Action (List (List EF)) :=
  d.order.mapM fun kind => readExtension (Dimensions.claimCount kind)

/-- The helper transfers its five arrays indexed by kind, even if the
transcript read them in a different order. -/
def storeClaims (d : Dimensions) (rows : List (List EF)) : List (List EF) :=
  (d.order.zip rows).foldl (fun a p => a.set p.1 p.2) (List.replicate 5 [])

def orderedClaims (d : Dimensions) (slots : List (List EF)) : List (List EF) :=
  d.order.map fun i => slots.getD i []

def Claimed.rows (c : Claimed) : List (List EF) := orderedClaims c.dims c.slots

def publicStatements (p : Abi.Program) (b : Submission) (publicPoint regionPoint : List EF) :
    List SparseStatement :=
  let info := publicNodeInfo p b
  [{ totalNumVariables := p.root.whir.variables, point := publicPoint,
     values := [(0, evalMultilinearByEvals (b.applicationRoot.map EF.ofBase) publicPoint)] },
   { totalNumVariables := p.root.whir.variables, point := regionPoint,
     values := [(4096 >>> Nat.log2 info.length,
       evalMultilinearByEvals (info.map EF.ofBase) regionPoint)] }]

-- BEGIN solc (tools/gen_solidity.py)
def start (p : Abi.Program) (b : Submission) : State where
  tr := {
    input := "leanvm-keccak240-v1".toUTF8.toList ++ p.root.capacity.flatMap leBytes
    output := []
    remaining := 0
    transcript := b.transcript
    offset := 0
    openings := [] }
  bytes := b.openings

def observeInput (p : Abi.Program) (b : Submission) : Action Unit := do
  let info := publicNodeInfo p b
  observe ([0x474c5531, 1, 8, 3, 5, 11, 4, 0].map natToF)
  observe b.applicationRoot
  observe ([0x50554d31, 4096, info.length, 0, 0, 0, 0, 0].map natToF)
  observe info
  observe (observeClaims p b)

def claim (hash : Hash) (p : Abi.Program) (b : Submission) : Action Claimed := do
  let dims ← read 5
  let d := Dimensions.read p.root.bytecodeLog dims
  expect (d.rate == p.root.rate)
  expect (d.valid p.root.whir.variables)
  let memorySize := 1 <<< d.memoryLog
  expect (4096 ≤ memorySize && (publicNodeInfo p b).length ≤ memorySize - 4096)
  let primary ← readDigest
  let secondary ← readDigest
  expect (Digest.same secondary p.fixedPrograms.expectedSecondaryRoot)
  let gamma ← sample hash
  duplex
  let beta ← sampleMany hash 4
  let betaEq := evalEq beta
  let helper ← readDigest
  duplex
  let equality ← sampleMany hash d.maximum
  let alpha ← sample hash
  let balance ← sample hash
  let (point, value) ← Polynomial.sumcheck hash 0 d.maximum 11 0
  let values ← readClaims d
  let slots := storeClaims d values
  let rows := orderedClaims d slots
  let challenges : Grouped.Challenges := ⟨gamma, betaEq, equality, alpha, balance⟩
  expect (Grouped.evaluate d rows challenges point == some value)
  expect ((slots[1]?.bind List.head?) == some b.rootValue)
  let publicPoint ← sampleMany hash 3
  let regionPoint ← sampleMany hash (Nat.log2 (publicNodeInfo p b).length)
  pure ⟨⟨primary, secondary, helper⟩, d, slots, point, beta,
    publicStatements p b publicPoint regionPoint⟩

def claimProof (hash : Hash) (p : Abi.Program) (b : Submission) : Action Claimed := do
  let dimensions := p.fixedPrograms.programDimensions
  expect (b.spark.1.length == dimensions.getD 0 0 && b.lift.1.length == dimensions.getD 1 0)
  expect (b.applicationRoot.length == 8)
  expect ((publicNodeInfo p b).length == 256)
  expect (p.fixedPrograms.valid p.root.whir.variables)
  expect (checkMemory p b)
  expect (p.root.bytecodeLog + 6 ≤ p.root.whir.variables)
  observeInput p b
  claim hash p b

def openClaim (hash : Hash) (p : Abi.Program) (b : Submission) (c : Claimed) : Action Unit := do
  let groups := Statements.build c.dims p.root.whir.variables p.root.endingPc
    c.rows c.point c.beta
    c.initial (fixedClaims p b)
  expect (groups.execution.length == 11)
  let initial ← Whir.beginThree hash p.root.whir 4 groups
  let reduced ← Whir.threeCommitmentRounds hash p.root.whir c.roots initial.target initial.lambda
  Whir.finishThree initial groups reduced

def run (hash : Hash) (p delegated : Abi.Program) (b : Submission) : Action Unit := do
  let claimed ← claimProof hash delegated b
  openClaim hash p b claimed

def finished (s : State) : Bool :=
  s.tr.offset == s.tr.transcript.size && s.bytes.isEmpty
-- END solc

/-- The return flag reads the two cursors and does not inspect the path log. -/
def accepts (p delegated : Abi.Program) (b : Submission) : Bool :=
  ((run keccak256 p delegated b).run (start delegated b)).any fun result => finished result.2

/-- The successful trace has the original transcript, with the batches expanded
to individual paths in the order consumed by the reference verifier. -/
def trace (hash : Hash) (k : Key) (b : Submission) : Option Proof := do
  let (_, t) ← (run hash k.program k.program b).run (start k.program b)
  guard (finished t)
  pure { transcript := b.transcript, openings := t.tr.openings }

end ZkSolidity
