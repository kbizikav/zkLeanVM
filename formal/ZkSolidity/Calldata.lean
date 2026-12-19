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

def roundWords (cfg : WhirConfig) (i : Nat) : List Nat :=
  let r := Whir.roundAt cfg i
  [r.variables, r.fold, 2 ^ Whir.logDomain cfg i, r.generator.val, r.queries,
    r.ood, r.queryPow, r.foldingPow]

def checkWhir (data : ByteArray) (pos : Nat) (cfg : WhirConfig) : Option Unit := do
  guard ((← words data pos 0 6) == [cfg.numVariables, cfg.firstFoldingFactor,
    cfg.subsequentFoldingFactor, cfg.commitmentOodSamples, cfg.rounds[0]!.foldingPowBits,
    Whir.variables cfg cfg.nRounds])
  guard ((← word data pos 15) == 1)
  let start ← offset data pos 6
  guard ((← word data start 0) == cfg.nRounds)
  for i in [0:cfg.nRounds] do
    guard ((← words data start (1 + 8*i) 8) == roundWords cfg i)
  let last ← words data pos 7 8
  let expected := roundWords cfg cfg.nRounds
  -- The last query reads neither OOD answers nor a subsequent folding work factor.
  guard (last.take 5 == expected.take 5 && last[6]? == expected[6]?)

def checkFixed (data : ByteArray) (pos : Nat) (k : Key) : Option Unit := do
  let spark := k.bytecodeLog + 5
  let lift := k.bytecodeLog + 4
  let off := 16 + Transcript.padded ((lift + 1) * 5)
  guard ((← words data pos 0 10) == [0x32570001, 2, spark, lift, lift,
    2 ^ spark + 2 ^ lift + 2 ^ lift, off, 8, k.sparkPrefix.length, k.liftPrefix.length])
  guard ((← arrayAt data pos 10) == (k.sparkPrefix ++ k.liftPrefix).map Codec.pack)
  let codePrefix := List.replicate k.padding (0 : EF) ++ [1, 1]
  guard ((← arrayAt data pos 11) == codePrefix.map Codec.pack)

/-- Test a *preselected* key against the program argument. The caller is
responsible for selecting the initial and lifted capacities and the fixed root. -/
def matchesAt (data : ByteArray) (p : Nat) (k : Key) : Option Unit := do
  let root ← offset data p 0
  let fixed ← offset data p 1
  guard ((← words data root 0 3) == [k.bytecodeLog, 2 ^ k.bytecodeLog - 1, k.cfg.logInvRate])
  guard ((← words data root 3 8) == k.initialCapacity.map Fin.val)
  guard ((← words data p 2 8) == k.liftedCapacity.map Fin.val)
  guard ((← words data fixed 12 8) == k.fixedRoot.map Fin.val)
  checkWhir data (← offset data root 11) k.cfg
  checkFixed data fixed k

def matchesKey (data : ByteArray) (k : Key) : Option Unit := do
  matchesAt data (← offset data 4 0) k

def decode (k : Key) (data : ByteArray) : Option Submission := do
  matchesKey data k
  let raw ← proof data
  raw.decode

/-- The first argument has already been decoded as `k`. The caller checks that
argument independently with `matchesKey`; the contract does not select the key. -/
def returned (k : Key) (data : ByteArray) : Bool :=
  (((forward data).bind claimProof).bind RawProof.decode).any (accepts k)

end ZkSolidity.Calldata
