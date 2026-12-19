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

def publicStatements (k : Key) (b : Submission) (publicPoint regionPoint : List EF) :
    List SparseStatement :=
  let info := publicNodeInfo k b
  [{ totalNumVariables := k.cfg.numVariables, point := publicPoint,
     values := [(0, evalMultilinearByEvals (b.applicationRoot.map EF.ofBase) publicPoint)] },
   { totalNumVariables := k.cfg.numVariables, point := regionPoint,
     values := [(4096 >>> Nat.log2 info.length,
       evalMultilinearByEvals (info.map EF.ofBase) regionPoint)] }]

-- BEGIN solc (tools/gen_solidity.py)
def start (k : Key) (b : Submission) : State where
  tr := {
    input := "leanvm-keccak240-v1".toUTF8.toList ++ k.initialCapacity.flatMap leBytes
    output := []
    remaining := 0
    transcript := b.transcript
    offset := 0
    openings := [] }
  bytes := b.openings

def observeInput (k : Key) (b : Submission) : Action Unit := do
  let info := publicNodeInfo k b
  observe ([0x474c5531, 1, 8, 3, 5, 11, 4, 0].map natToF)
  observe b.applicationRoot
  observe ([0x50554d31, 4096, info.length, 0, 0, 0, 0, 0].map natToF)
  observe info
  observe (observeClaims k b)

def claim (hash : Hash) (k : Key) (b : Submission) : Action Claimed := do
  let dims ← read 5
  let d := Dimensions.read k.bytecodeLog dims
  expect (d.rate == k.cfg.logInvRate)
  expect (d.valid k.cfg.numVariables)
  let memorySize := 1 <<< d.memoryLog
  expect (4096 ≤ memorySize && (publicNodeInfo k b).length ≤ memorySize - 4096)
  let primary ← readDigest
  let secondary ← readDigest
  expect (secondary == k.fixedRoot)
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
  let regionPoint ← sampleMany hash (Nat.log2 (publicNodeInfo k b).length)
  pure ⟨⟨primary, secondary, helper⟩, d, slots, point, beta,
    publicStatements k b publicPoint regionPoint⟩

def claimProof (hash : Hash) (k : Key) (b : Submission) : Action Claimed := do
  expect (b.spark.1.length == k.bytecodeLog + 5 && b.lift.1.length == k.bytecodeLog + 4)
  expect (b.applicationRoot.length == 8)
  expect ((publicNodeInfo k b).length == 256)
  expect (k.bytecodeLog + 6 ≤ k.cfg.numVariables)
  observeInput k b
  claim hash k b

def openClaim (hash : Hash) (k : Key) (b : Submission) (c : Claimed) : Action Unit := do
  let groups := Statements.build c.dims k.cfg.numVariables c.rows c.point c.beta
    c.initial (fixedClaims k b)
  expect (groups.execution.length == 11)
  let initial ← Whir.beginThree hash k.cfg 4 groups
  let reduced ← Whir.threeCommitmentRounds hash k.cfg c.roots initial.target initial.lambda
  Whir.finishThree initial groups reduced

def run (hash : Hash) (k : Key) (b : Submission) : Action Unit := do
  let claimed ← claimProof hash k b
  openClaim hash k b claimed

def finished (s : State) : Bool :=
  s.tr.offset == s.tr.transcript.size && s.bytes.isEmpty
-- END solc

/-- The return flag reads the two cursors and does not inspect the path log. -/
def accepts (k : Key) (b : Submission) : Bool :=
  ((run keccak256 k b).run (start k b)).any fun result => finished result.2

/-- The successful trace has the original transcript, with the batches expanded
to individual paths in the order consumed by the reference verifier. -/
def trace (hash : Hash) (k : Key) (b : Submission) : Option Proof := do
  let (_, t) ← (run hash k b).run (start k b)
  guard (finished t)
  pure { transcript := b.transcript, openings := t.tr.openings }

end ZkSolidity
