module

@[expose] public section

/-!
# Keccak-256

The hash of the terminal proof's transcript and Merkle trees (Ethereum's: the padding is
`0x01 … 0x80`), on a list of bytes. The verifier takes its hash as a parameter; this is the one
it is run with.
-/

namespace ZkLeanVM.Terminal

def keccakRoundConstants : List UInt64 :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
   0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
   0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The rotation of lane `(x, y)`, at `x + 5 y`. -/
def keccakRotations : Array Nat :=
  #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def rotl (x : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- One round on the 25 lanes, lane `(x, y)` at `x + 5 y`: θ, ρ and π, χ, ι. -/
def keccakRound (a : Array UInt64) (rc : UInt64) : Array UInt64 :=
  let lane (s : Array UInt64) (x y : Nat) : UInt64 := s.getD (x % 5 + 5 * y) 0
  let c : Array UInt64 := Array.ofFn (n := 5) fun x =>
    lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d : Array UInt64 := Array.ofFn (n := 5) fun x =>
    c.getD ((x.val + 4) % 5) 0 ^^^ rotl (c.getD ((x.val + 1) % 5) 0) 1
  let a : Array UInt64 := Array.ofFn (n := 25) fun i => a.getD i.val 0 ^^^ d.getD (i.val % 5) 0
  -- Lane `(x, y)`, rotated, goes to `(y, 2 x + 3 y)`: the lane at `(u, v)` comes from
  -- `(u + 3 v, u)`.
  let b : Array UInt64 := Array.ofFn (n := 25) fun i =>
    let x := (i.val % 5 + 3 * (i.val / 5)) % 5
    let y := i.val % 5
    rotl (lane a x y) (keccakRotations.getD (x + 5 * y) 0)
  let a : Array UInt64 := Array.ofFn (n := 25) fun i =>
    let x := i.val % 5
    let y := i.val / 5
    lane b x y ^^^ ((~~~ lane b (x + 1) y) &&& lane b (x + 2) y)
  a.set! 0 (a.getD 0 0 ^^^ rc)

/-- Keccak-f[1600]. -/
def keccakF (a : Array UInt64) : Array UInt64 := keccakRoundConstants.foldl keccakRound a

/-- Eight bytes from `start` as a lane, the first the least significant. -/
def laneOfBytes (bytes : Array UInt8) (start : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun acc k => acc ||| ((bytes.getD (start + k) 0).toUInt64 <<< (8 * k).toUInt64)) 0

def bytesOfLane (x : UInt64) : List UInt8 :=
  (List.range 8).map fun k => (x >>> (8 * k).toUInt64).toUInt8

/-- Keccak-256: blocks of 136 bytes, the input followed by `0x01`, zeros and `0x80` (`0x81` if
one byte is left); the digest is the first 32 bytes of the state. -/
def keccak256 (input : List UInt8) : List UInt8 :=
  let padLen := 136 - input.length % 136
  let padding : List UInt8 :=
    if padLen = 1 then [0x81] else 0x01 :: List.replicate (padLen - 2) 0 ++ [0x80]
  let bytes := (input ++ padding).toArray
  let state := (List.range (bytes.size / 136)).foldl
    (fun (state : Array UInt64) block => keccakF (Array.ofFn (n := 25) fun i =>
      if i.val < 17 then state.getD i.val 0 ^^^ laneOfBytes bytes (136 * block + 8 * i.val)
      else state.getD i.val 0))
    (Array.replicate 25 0)
  (List.range 4).flatMap fun i => bytesOfLane (state.getD i 0)

end ZkLeanVM.Terminal
