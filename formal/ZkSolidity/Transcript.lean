module

public import ZkSolidity.Replay
public import ZkSolidity.Digest

@[expose] public section

/-!
# Transcript and challenger operations

Offsets count four-byte words. The submission decoder checks the little-endian
representation, so padding is the only additional check when taking a slice.
-/

namespace ZkSolidity.Transcript

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

def observe (scalars : List F) : Action Unit :=
  if scalars.isEmpty then pure ()
  else modify fun s => { s with tr := { s.tr with
    input := s.tr.input ++ scalars.flatMap leBytes, remaining := 0 } }

def duplex : Action Unit := observe (List.replicate 8 0)

def padded (n : Nat) : Nat := ((n + 7) >>> 3) <<< 3

def readWords (count : Nat) : Action (List F) := fun s =>
  let stop := s.tr.offset + padded count
  let words := (s.tr.transcript.extract s.tr.offset stop).toList
  if stop ≤ s.tr.transcript.size ∧ (words.drop count).all (· == 0) then
    some (words.take count, { s with tr := { s.tr with offset := stop } })
  else none

def read (count : Nat) : Action (List F) := do
  let words ← readWords count
  observe words
  pure words

def readExtension (count : Nat) : Action (List EF) := do
  pure (embedEF (← read (count * 5)))

def readDigest : Action (List F) := do
  let limbs ← read 8
  expect (Digest.valid limbs)
  pure limbs

def nextByte (hash : Hash) : Action UInt8 := fun s =>
  let tr := s.tr
  if tr.remaining = 0 then
    let digest := hash tr.input
    some (digest.getD 31 0, {s with tr := {tr with
      input := digest, output := digest, remaining := 31}})
  else
    let i := tr.remaining - 1
    some (tr.output.getD i 0, {s with tr := {tr with remaining := i}})

def sampleWord (hash : Hash) : Action Nat := do
  let b₀ ← nextByte hash
  let b₁ ← nextByte hash
  let b₂ ← nextByte hash
  let b₃ ← nextByte hash
  pure (b₀.toNat + 256 * b₁.toNat + 65536 * b₂.toNat + 16777216 * b₃.toNat)

def coefficient (hash : Hash) : Nat → Action F
  | 0 => failure
  | n + 1 => do
    let candidate := (← sampleWord hash) % 2 ^ 31
    if candidate < P then pure (natToF candidate) else coefficient hash n

-- BEGIN solc (tools/gen_solidity.py)
def drawLimit : Nat := 0x100000
-- END solc

/-- The bound is per coefficient, including its successful draw. -/
def sample (hash : Hash) : Action EF := do
  let draw := coefficient hash drawLimit
  pure ⟨← draw, ← draw, ← draw, ← draw, ← draw⟩

def sampleMany (hash : Hash) (count : Nat) : Action (List EF) :=
  (List.range count).mapM fun _ => sample hash

def sampleBits (hash : Hash) (bits : Nat) : Action Nat := do
  if bits = 0 then return 0
  expect (bits < 256 && 2 ^ bits ≤ P)
  pure ((← sampleWord hash) % 2 ^ bits)

def grinding (hash : Hash) (bits : Nat) : Action Unit := do
  if bits ≠ 0 then
    let _ ← read 1
    expect ((← sampleBits hash bits) == 0)

end ZkSolidity.Transcript
