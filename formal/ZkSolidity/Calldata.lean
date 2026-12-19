module

public import ZkSolidity.Codec
public import ZkSolidity.Execution

@[expose] public section

/-!
# Loading verify(Program, Proof)

Tuple offsets are relative to their own head. A successful read does not require
disjoint tails, canonical offsets or zero ABI padding. The transcript's *own*
padding is checked by the verifier. Array sizes are checked before allocating.
-/

namespace ZkSolidity.Calldata

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

structure RawProof where
  transcript : List UInt8
  openings : List UInt8
  applicationRoot : List Nat
  sparkPoint : List Nat
  sparkValue : Nat
  liftPoint : List Nat
  liftValue : Nat
  rootValue : Nat

def RawProof.decode (r : RawProof) : Option Submission := do
  let applicationRoot ← r.applicationRoot.mapM Codec.field
  let sparkPoint ← r.sparkPoint.mapM Codec.unpack
  let sparkValue ← Codec.unpack r.sparkValue
  let liftPoint ← r.liftPoint.mapM Codec.unpack
  let liftValue ← Codec.unpack r.liftValue
  let rootValue ← Codec.unpack r.rootValue
  let transcript ← Codec.transcript r.transcript
  pure { applicationRoot, spark := (sparkPoint, sparkValue), lift := (liftPoint, liftValue),
         rootValue, transcript := transcript.toArray, openings := r.openings }

def encodeProof (b : Submission) : RawProof where
  transcript := b.transcript.toList.flatMap leBytes
  openings := b.openings
  applicationRoot := b.applicationRoot.map Fin.val
  sparkPoint := b.spark.1.map Codec.pack
  sparkValue := Codec.pack b.spark.2
  liftPoint := b.lift.1.map Codec.pack
  liftValue := Codec.pack b.lift.2
  rootValue := Codec.pack b.rootValue

private theorem map_decode {α β : Type} {f : α → Option β} {g : β → α}
    (exactField : ∀ {x y}, f x = some y → g y = x)
    {xs : List α} {ys : List β} (ok : xs.mapM f = some ys) : ys.map g = xs := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, hy, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    rw [List.map_cons, exactField hy, ih ht]

/-- Re-encoding a decoded submission recovers all eight fields of the same
proof, including the packed points, the transcript and the compressed bytes. -/
theorem RawProof.exact {r : RawProof} {b : Submission} (ok : r.decode = some b) :
    encodeProof b = r := by
  unfold decode at ok
  obtain ⟨_, ha, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, hs, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, hsv, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, hl, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, hlv, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, hv, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, ht, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp only [encodeProof, Codec.transcript_bytes ht,
    map_decode Codec.field_val ha, map_decode Codec.unpack_exact hs, Codec.unpack_exact hsv,
    map_decode Codec.unpack_exact hl, Codec.unpack_exact hlv, Codec.unpack_exact hv]

def bytes (data : ByteArray) (start count : Nat) : Option (List UInt8) := do
  guard (start + count ≤ data.size)
  pure (data.extract start (start + count)).data.toList

def word (data : ByteArray) (base slot : Nat) : Option Nat :=
  natOfBE <$> bytes data (base + 32 * slot) 32

def offset (data : ByteArray) (base slot : Nat) : Option Nat := do
  let relative ← word data base slot
  guard (relative ≤ 2 ^ 64 - 1 ∧ base + relative ≤ data.size)
  pure (base + relative)

def words (data : ByteArray) (base start count : Nat) : Option (List Nat) := do
  guard (base + 32 * (start + count) ≤ data.size)
  (List.range count).mapM fun i => word data base (start + i)

def arrayAt (data : ByteArray) (base slot : Nat) : Option (List Nat) := do
  let pos ← offset data base slot
  let count ← word data pos 0
  words data pos 1 count

def bytesAt (data : ByteArray) (base slot : Nat) : Option (List UInt8) := do
  let pos ← offset data base slot
  let count ← word data pos 0
  bytes data (pos + 32) count

-- BEGIN solc (tools/gen_solidity.py)
def selector : List UInt8 := [0x48, 0xa7, 0x91, 0xc6]

def claimSelector : List UInt8 := [0x1d, 0xfc, 0xdd, 0x15]

def roundAt (data : ByteArray) (p : Nat) : Option Abi.Round := do
  pure {
    variables := ← word data p 0
    fold := ← word data p 1
    domainSize := ← word data p 2
    generator := ← Codec.field (← word data p 3)
    queries := ← word data p 4
    ood := ← word data p 5
    queryPow := ← word data p 6
    foldingPow := ← word data p 7 }

def roundsAt (data : ByteArray) (p : Nat) : Option (List Abi.Round) := do
  let count ← word data p 0
  guard (p + 32 * (1 + 8 * count) ≤ data.size)
  (List.range count).mapM fun i => roundAt data (p + 32 * (1 + 8 * i))

def scheduleAt (data : ByteArray) (p : Nat) : Option Abi.Schedule := do
  pure {
    variables := ← word data p 0
    firstFold := ← word data p 1
    nextFold := ← word data p 2
    commitmentOod := ← word data p 3
    firstPow := ← word data p 4
    finalRounds := ← word data p 5
    rounds := ← roundsAt data (← offset data p 6)
    finalRound := ← roundAt data (p + 32 * 7)
    openingsCodec := ← word data p 15 }

def rootAt (data : ByteArray) (p : Nat) : Option Abi.Root := do
  pure {
    bytecodeLog := ← word data p 0
    endingPc := ← word data p 1
    rate := ← word data p 2
    capacity := ← (← words data p 3 8).mapM Codec.field
    whir := ← scheduleAt data (← offset data p 11) }

def fixedProgramsAt (data : ByteArray) (p : Nat) : Option Abi.FixedPrograms := do
  pure {
    modeTag := ← word data p 0
    batchingPowBits := ← word data p 1
    programDimensions := ← words data p 2 3
    secondaryActualDataLength := ← word data p 5
    secondaryStatementPublicMemoryOffsets := ← words data p 6 2
    secondaryStatementPointPrefixLengths := ← words data p 8 2
    secondaryStatementPointPrefixes := ← (← arrayAt data p 10).mapM Codec.unpack
    executionBytecodePointPrefix := ← (← arrayAt data p 11).mapM Codec.unpack
    expectedSecondaryRoot := ← (← words data p 12 8).mapM Codec.field }

def programAt (data : ByteArray) (p : Nat) : Option Abi.Program := do
  pure {
    root := ← rootAt data (← offset data p 0)
    fixedPrograms := ← fixedProgramsAt data (← offset data p 1)
    liftedCapacity := ← (← words data p 2 8).mapM Codec.field }

def proofAt (data : ByteArray) (p : Nat) : Option RawProof := do
  pure {
    transcript := ← bytesAt data p 0
    openings := ← bytesAt data p 1
    applicationRoot := ← words data p 2 8
    sparkPoint := ← arrayAt data p 10
    sparkValue := ← word data p 11
    liftPoint := ← arrayAt data p 12
    liftValue := ← word data p 13
    rootValue := ← word data p 14 }

def proof (data : ByteArray) : Option RawProof := do
  guard ((← bytes data 0 4) == selector)
  proofAt data (← offset data 4 1)

/-- The private helper copies the entire call after the new 68-byte head. -/
def claimHead (program proofPtr : Nat) : ByteArray :=
  ⟨(claimSelector ++ beOfNat 32 (64 + program) ++ beOfNat 32 (64 + proofPtr)).toArray⟩

def forward (data : ByteArray) : Option ByteArray := do
  guard ((← bytes data 0 4) == selector)
  let p ← offset data 4 0
  let q ← offset data 4 1
  pure (claimHead p q ++ data)

def claimProof (message : ByteArray) : Option RawProof := do
  guard ((← bytes message 0 4) == claimSelector)
  let _ ← offset message 4 0
  proofAt message (← offset message 4 1)
-- END solc

def program (data : ByteArray) : Option Abi.Program := do
  let p ← programAt data (← offset data 4 0)
  pure p.normalized

/-- A separate check on the caller, outside the contract's return condition. -/
def matchesKey (data : ByteArray) (k : Key) : Option Unit :=
  guard (program data = some k.program)

def decode (k : Key) (data : ByteArray) : Option Submission := do
  matchesKey data k
  let raw ← proof data
  raw.decode

/-- The top-level call and its delegate each read their own ABI arguments.
There is no caller-selected key or reference configuration in this computation. -/
def returned (data : ByteArray) : Bool :=
  (program data).any fun p =>
    (forward data).any fun message =>
      (program message).any fun delegated =>
        ((claimProof message).bind RawProof.decode).any (accepts p delegated)

end ZkSolidity.Calldata
