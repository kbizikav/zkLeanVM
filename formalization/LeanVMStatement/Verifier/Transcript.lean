module

public import LeanVMStatement.Field

@[expose] public section

/-!
# The verifier's transcript

The Fiat-Shamir side of the verifier, on a proof in its specified form: a transcript of field
elements, in chunks of 8, and the Merkle openings in the order they are read. This is the form the
recursion guest and the Python reference read (`fiat_shamir.py`; `FiatShamir`,
`leanvm/crates/lean_prover/python-verifier/verifier.py`); the Rust verifier rebuilds it from the
shorter proof it is given (`VerifierState::raw_transcript`,
`leanvm/crates/backend/fiat-shamir/src/verifier.rs`).

The sponge is an overwrite-mode duplex on 16 elements, capacity first: observing 8 elements
replaces the rate with them and permutes. The verifier is written over any monad `m` and any
permutation `π : List F → m (List F)`: run with Poseidon it is the deployed one, and in the
security game `π` is the random permutation's oracle.
-/

namespace LeanVMStatement.Verifier

/-- A Merkle opening: a leaf's cells and the sibling digests from the leaf to the root. -/
structure MerkleOpening where
  leafData : List F
  path : List (List F)

/-- A proof: the transcript, and the Merkle openings in the order they are read. -/
structure Proof where
  transcript : Array F
  openings : List MerkleOpening

def rate : Nat := 8
def capacity : Nat := 8

/-- The verifier's state: the sponge (capacity, then rate), whether its rate has been read since
it was permuted, where the transcript is read from, and the openings left. -/
structure State where
  sponge : List F
  rateFresh : Bool
  transcript : Array F
  offset : Nat
  openings : List MerkleOpening

/-- The verifier's monad: a state, a rejection (`none`), and `m`'s permutation calls. -/
abbrev VerifierM (m : Type → Type) : Type → Type := StateT State (OptionT m)

/-- The state a verification starts from: the capacity `initialCapacity`, an empty rate. -/
def State.start (initialCapacity : List F) (proof : Proof) : State where
  sponge := initialCapacity ++ List.replicate rate 0
  rateFresh := false
  transcript := proof.transcript
  offset := 0
  openings := proof.openings

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

/-- Rejects unless `condition`. -/
def require (condition : Bool) : VerifierM m Unit :=
  if condition then pure () else failure

/-- Absorbs 8 elements: they replace the rate, and the sponge is permuted. -/
def observe (chunk : List F) : VerifierM m Unit := do
  let s ← get
  let sponge ← (π (s.sponge.take capacity ++ chunk) : m (List F))
  set { s with sponge := sponge, rateFresh := true }

/-- Absorbs elements by chunks of 8, the last padded with zeros. -/
def observeMany (scalars : List F) : VerifierM m Unit :=
  if h : scalars.length ≤ rate then
    if scalars.isEmpty then pure ()
    else observe π (scalars ++ List.replicate (rate - scalars.length) 0)
  else do
    observe π (scalars.take rate)
    observeMany (scalars.drop rate)
termination_by scalars.length
decreasing_by simp [rate] at *; omega

/-- Permutes with a zero rate. -/
def duplex : VerifierM m Unit := observe π (List.replicate rate 0)

/-- The rate, once per permutation (the Rust panics on a second read; no honest flow reads twice). -/
def sampleRate : VerifierM m (List F) := do
  let s ← get
  require s.rateFresh
  set { s with rateFresh := false }
  pure (s.sponge.drop capacity)

/-- `n` rates, a permutation between two. -/
def sampleRates : Nat → VerifierM m (List F)
  | 0 => pure []
  | 1 => sampleRate
  | n + 1 => do
    let first ← sampleRates n
    duplex π
    let last ← sampleRate
    pure (first ++ last)

/-- The extension elements of a list of coefficients, five by five. -/
def embedEF : List F → List EF
  | c0 :: c1 :: c2 :: c3 :: c4 :: rest => ⟨c0, c1, c2, c3, c4⟩ :: embedEF rest
  | _ => []

/-- `n` extension challenges: the first `5 n` rate elements, with no rejection sampling. -/
def sampleEFs (n : Nat) : VerifierM m (List EF) := do
  let flat ← sampleRates π ((5 * n + rate - 1) / rate)
  pure (embedEF (flat.take (5 * n)))

def sampleEF : VerifierM m EF := do
  match ← sampleEFs π 1 with
  | [x] => pure x
  | _ => failure

/-- `n` indices below `2^bits`: the low bits of rate elements (not exactly uniform). -/
def sampleInRange (bits n : Nat) : VerifierM m (List Nat) := do
  let flat ← sampleRates π ((n + rate - 1) / rate)
  pure ((flat.take n).map fun x => x.val % 2 ^ bits)

/-- Reads `n` elements, padded with zeros to chunks of 8, and absorbs the chunks. -/
def readPadded (n : Nat) : VerifierM m (List F) := do
  let s ← get
  let padded := (n + rate - 1) / rate * rate
  require (s.offset + padded ≤ s.transcript.size)
  let chunk := (s.transcript.extract s.offset (s.offset + padded)).toList
  require ((chunk.drop n).all (· == 0))
  set { s with offset := s.offset + padded }
  observeMany π chunk
  pure (chunk.take n)

def nextBaseScalars (n : Nat) : VerifierM m (List F) := readPadded π n

def nextEFs (n : Nat) : VerifierM m (List EF) := do
  pure (embedEF (← readPadded π (5 * n)))

def nextEF : VerifierM m EF := do
  match ← nextEFs π 1 with
  | [x] => pure x
  | _ => failure

def nextMerkleOpening : VerifierM m MerkleOpening := do
  let s ← get
  match s.openings with
  | [] => failure
  | opening :: rest =>
    set { s with openings := rest }
    pure opening

/-- Proof of work: the 8 elements read leave the rate's first element with `bits` low zero bits.
The sponge is permuted again, so that later challenges do not depend on the checked rate. -/
def checkPowGrinding (bits : Nat) : VerifierM m Unit :=
  if bits = 0 then pure ()
  else do
    let _ ← readPadded π rate
    let s ← get
    require ((s.sponge.getD capacity 0).val % 2 ^ bits == 0)
    duplex π

/-- Whether the whole proof was read. -/
def fullyConsumed : VerifierM m Unit := do
  let s ← get
  require (s.offset == s.transcript.size && s.openings.isEmpty)

end

end LeanVMStatement.Verifier
