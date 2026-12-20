module

public import Solidity.Constants

@[expose] public section

/-! # The paired circulant matrix in LeanVmAirLinear.fullRoundPair -/

namespace Solidity.Mds

open LeanVMStatement LeanVMStatement.Verifier

abbrev Word := BitVec 256

def lanes (a b c d e : Nat) : Nat :=
  a * 2^128 + b * 2^212 + c * 2^64 + d * 2^170 + e

def scatter (x : EF) : Word :=
  BitVec.ofNat 256 (lanes x.c0.val x.c1.val x.c2.val x.c3.val x.c4.val)

-- BEGIN solc (tools/gen_solidity.py)
def p48 : Word := 0x7f000001001fc000004007f000001000000007f000001000000007f000001

def p273 : Word := 0x876f00011121dbc000444876f000111000000876f000111000000876f000111

def pair (x : Nat → Word) (i : Nat) : Word × Word :=
  let u := fun k => x (k % 8) + x (k % 8 + 8)
  let t := fun k => x ((k + 8) % 16) + p48 - x (k % 16)
  let s := 102 * u i + 64 * u (i + 1) + 66 * u (i + 2) + 3 * u (i + 3) +
    78 * u (i + 4) + 39 * u (i + 5) + 15 * u (i + 6) + 4 * u (i + 7)
  let n := 100 * t i + 62 * t (i + 1) + 36 * t (i + 10) + t (i + 3) +
    56 * t (i + 4) + 5 * t (i + 5) + 11 * t (i + 6) + 2 * t (i + 7)
  (s + n - p273, s + p273 - n)

def gather (w : Word) : EF :=
  let a := w.toNat / 2
  ⟨natToF (a / 2^128 % 2^42), natToF (a / 2^212), natToF (a / 2^64 % 2^42),
   natToF (a / 2^170 % 2^42), natToF (a % 2^42)⟩
-- END solc

def raw (x : Nat → Word) (i : Nat) : Word :=
  if i < 8 then (pair x i).1 else (pair x (i-8)).2

def mix (s : List EF) : List EF :=
  (List.range 16).map fun i => gather (raw (fun j => scatter (s.getD j 0)) i)

def round (s : List EF) (r : Fin 8) : List EF :=
  mix ((List.range 16).map fun i =>
    PoseidonAir.cube (s.getD i 0 + const (Air.Constants.rounds[16 * r.val + i]!)))

end Solidity.Mds
