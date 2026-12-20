module

public import LeanVMStatement.Verifier.Whir

@[expose] public section

/-!
# The terminal proof's transcript and Merkle trees (Keccak)

The Fiat-Shamir side of the verifier of a proof in the terminal form, the one the Solidity
verifier checks: a chain of Keccak-256 on bytes in place of the sponge
(`KeccakByteChallenger`, `leanvm/crates/backend/fiat-shamir/src/keccak_challenger.rs`, and the
Keccak branches of `challenger.rs` and `verifier.rs`), and Merkle trees whose digests are 240
bits of Keccak-256 held as eight limbs of 30 bits (`leanvm/crates/backend/symetric/src/keccak.rs`,
`merkle_verify` in `leanvm/crates/whir/src/merkle.rs`).

The proof is in the same form as for the sponge (`LeanVMStatement.Verifier.Proof`): the transcript
by chunks of 8, each read padded with zeros, and the Merkle openings in the order they are read.
Only the elements read are absorbed, not the padding.

The verifier is written over any monad `m` and any hash `hash : List UInt8 → m (List UInt8)`:
run with `keccak256` it is the deployed one.
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Verifier

/-- The state: the bytes absorbed since the last hash (or the last digest), the digest being
read with the number of its bytes left, where the transcript is read from, the openings left. -/
structure KState where
  input : List UInt8
  output : List UInt8
  remaining : Nat
  transcript : Array F
  offset : Nat
  openings : List MerkleOpening

/-- The verifier's monad: a state, a rejection (`none`), and `m`'s hash calls. -/
abbrev KM (m : Type → Type) : Type → Type := StateT KState (OptionT m)

/-- An element as four bytes, the least significant first. -/
def leBytes (x : F) : List UInt8 := (List.range 4).map fun k => UInt8.ofNat (x.val / 256 ^ k % 256)

/-- An element as four bytes, the most significant first. -/
def beBytes (x : F) : List UInt8 := (leBytes x).reverse

/-- The state a verification starts from: the profile's name and the capacity absorbed. -/
def KState.start (capacity : List F) (proof : Proof) : KState where
  input := "leanvm-keccak240-v1".toUTF8.toList ++ capacity.flatMap leBytes
  output := []
  remaining := 0
  transcript := proof.transcript
  offset := 0
  openings := proof.openings

section
variable {m : Type → Type} [Monad m] (hash : List UInt8 → m (List UInt8))

/-- Rejects unless `condition`. -/
def need (condition : Bool) : KM m Unit :=
  if condition then pure () else failure

/-- Absorbs elements, four bytes each: what is left of the digest being read is dropped. -/
def absorb (scalars : List F) : KM m Unit :=
  if scalars.isEmpty then pure ()
  else modify fun s => { s with input := s.input ++ scalars.flatMap leBytes, remaining := 0 }

/-- Absorbs eight zeros (`duplex`). -/
def absorbZeros : KM m Unit := absorb (List.replicate 8 0)

/-- A byte: the digest's bytes last to first, a new digest of what was absorbed since the last
(which it then replaces) when none is left. -/
def drawByte : KM m UInt8 := do
  let s ← get
  if s.remaining = 0 then
    let out ← (hash s.input : m (List UInt8))
    set { s with input := out, output := out, remaining := 31 }
    pure (out.getD 31 0)
  else
    set { s with remaining := s.remaining - 1 }
    pure (s.output.getD (s.remaining - 1) 0)

/-- Four bytes as a number, the first drawn the least significant. -/
def drawU32 : KM m Nat := do
  let b0 ← drawByte hash
  let b1 ← drawByte hash
  let b2 ← drawByte hash
  let b3 ← drawByte hash
  pure (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

/-- A field element: 31 bits, drawn again while they are no element, at most `fuel` times. -/
def drawBaseFuel : Nat → KM m F
  | 0 => failure
  | fuel + 1 => do
    let value := (← drawU32 hash) % 2 ^ 31
    if value < P then pure (natToF value) else drawBaseFuel fuel

/-- A field element, by rejection. The Rust draws until it has one; here after `2^20` draws that
are none (each of probability below `2^-7`) the proof is rejected. -/
def drawBase : KM m F := drawBaseFuel hash (2 ^ 20)

/-- `n` extension challenges, five elements each. -/
def drawEFs (n : Nat) : KM m (List EF) := do
  pure (embedEF (← (List.range (5 * n)).mapM fun _ => drawBase hash))

def drawEF : KM m EF := do
  match ← drawEFs hash 1 with
  | [x] => pure x
  | _ => failure

/-- `n` indices below `2^bits`: the low bits of four bytes each. -/
def drawIndices (bits n : Nat) : KM m (List Nat) :=
  (List.range n).mapM fun _ => do pure ((← drawU32 hash) % 2 ^ bits)

/-- Reads `n` elements, padded with zeros to chunks of 8, without absorbing them. -/
def readRaw (n : Nat) : KM m (List F) := do
  let s ← get
  let padded := (n + rate - 1) / rate * rate
  need (s.offset + padded ≤ s.transcript.size)
  let chunk := (s.transcript.extract s.offset (s.offset + padded)).toList
  need ((chunk.drop n).all (· == 0))
  set { s with offset := s.offset + padded }
  pure (chunk.take n)

/-- Reads `n` elements and absorbs them. -/
def readBase (n : Nat) : KM m (List F) := do
  let scalars ← readRaw n
  absorb scalars
  pure scalars

def readEFs (n : Nat) : KM m (List EF) := do
  pure (embedEF (← readBase (5 * n)))

def nextOpening : KM m MerkleOpening := do
  let s ← get
  match s.openings with
  | [] => failure
  | opening :: rest =>
    set { s with openings := rest }
    pure opening

/-- Proof of work: the element read is absorbed, and the four bytes drawn next have `bits` low
zero bits. -/
def checkPow (bits : Nat) : KM m Unit :=
  if bits = 0 then pure ()
  else do
    let witness ← readRaw 1
    absorb witness
    need ((← drawU32 hash) % 2 ^ bits == 0)

/-- Whether the whole proof was read. -/
def consumed : KM m Unit := do
  let s ← get
  need (s.offset == s.transcript.size && s.openings.isEmpty)

/-! ## Merkle trees -/

/-- Bytes as a number, the most significant first. -/
def natOfBE (bytes : List UInt8) : Nat := bytes.foldl (fun acc b => 256 * acc + b.toNat) 0

def beOfNat (len n : Nat) : List UInt8 :=
  (List.range len).map fun k => UInt8.ofNat (n / 256 ^ (len - 1 - k) % 256)

/-- The first 30 bytes of a digest as eight limbs of 30 bits: each half of 15 bytes is a number,
its limbs the most significant first. -/
def encode240 (digest : List UInt8) : List F :=
  (List.range 2).flatMap fun half =>
    let packed := natOfBE ((digest.drop (15 * half)).take 15)
    (List.range 4).map fun limb => natToF (packed / 2 ^ (30 * (3 - limb)) % 2 ^ 30)

/-- The 30 bytes eight limbs below `2^30` hold, followed by two zeros; none of other limbs. -/
def decode240 (limbs : List F) : Option (List UInt8) :=
  if limbs.length == 8 && limbs.all (·.val < 2 ^ 30) then
    some (((List.range 2).flatMap fun half =>
      beOfNat 15 (((limbs.drop (4 * half)).take 4).foldl (fun acc l => 2 ^ 30 * acc + l.val) 0))
      ++ [0, 0])
  else none

/-- A leaf's digest: of `0x00` and its elements, four bytes each, the most significant first. -/
def leafDigest (scalars : List F) : KM m (List F) := do
  pure (encode240 (← (hash (0 :: scalars.flatMap beBytes) : m (List UInt8))))

/-- Two digests to one: of `0x01` and the 32 bytes of each. -/
def nodeDigest (left right : List F) : KM m (List F) := do
  match decode240 left, decode240 right with
  | some l, some r => pure (encode240 (← (hash (1 :: l ++ r) : m (List UInt8))))
  | _, _ => failure

/-- Rejects unless `opening` opens the leaf at `index` of the tree of height `logHeight` with
root `root`. -/
def verifyPath (root : List F) (logHeight index : Nat) (opening : MerkleOpening) : KM m Unit := do
  need (opening.path.length == logHeight && index < 2 ^ logHeight)
  need ((decode240 root).isSome && opening.path.all fun digest => (decode240 digest).isSome)
  let leaf ← leafDigest hash opening.leafData
  let (current, _) ← opening.path.foldlM
    (fun (acc : List F × Nat) sibling => do
      let (current, index) := acc
      let next ← if index % 2 = 0 then nodeDigest hash current sibling
        else nodeDigest hash sibling current
      pure (next, index / 2))
    (leaf, index)
  need (root == current)

/-- Reads a root: eight limbs that hold a digest. -/
def readRoot : KM m (List F) := do
  let root ← readBase 8
  need (decode240 root).isSome
  pure root

end

end LeanVM.Terminal
