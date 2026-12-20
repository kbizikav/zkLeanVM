module

public import Solidity.Mds

@[expose] public section

/-!
# Field operations emitted by LeanVmAir

The fixed loops are unrolled at the Solidity indices. Evaluator writes appear
in list order. The field primitives include the five-coordinate product and the
sparse round update. The full rounds use the extracted paired MDS kernel.
-/

namespace Solidity.Air

open LeanVMStatement LeanVMStatement.Verifier LeanVMStatement.Verifier.PoseidonAir

def twice (x : EF) : EF := x + x

def bus (beta : List EF) (domain a b c : EF) : EF :=
  beta.getD 0 0 * a + beta.getD 1 0 * b + beta.getD 2 0 * c + beta.getD 15 0 * domain

-- BEGIN solc (tools/gen_solidity.py)
def execution (flat shift betaEq : List EF) : List EF :=
  let fpFlag := flat.getD 15 0
  let n := ((1 - flat.getD 11 0) - fpFlag)
  let nf0 := n
  let nu0 := (((flat.getD 11 0 * flat.getD 8 0) + (n * flat.getD 5 0)) + (fpFlag * (flat.getD 1 0 + flat.getD 8 0)))
  let fpFlag' := flat.getD 15 0
  let n' := ((1 - flat.getD 12 0) - fpFlag')
  let nf1 := n'
  let nu1 := (((flat.getD 12 0 * flat.getD 9 0) + (n' * flat.getD 6 0)) + (fpFlag' * (flat.getD 1 0 + flat.getD 9 0)))
  let fpFlag'' := flat.getD 14 0
  let n'' := ((1 - flat.getD 13 0) - fpFlag'')
  let nf2 := n''
  let nu2 := (((flat.getD 13 0 * flat.getD 10 0) + (n'' * flat.getD 7 0)) + (fpFlag'' * (flat.getD 1 0 + flat.getD 10 0)))
  let flagAdd := (twice (flat.getD 18 0) - (flat.getD 18 0 * flat.getD 18 0))
  let flagDeref := ((flat.getD 18 0 * (flat.getD 18 0 - 1)) * const 1065353217)
  let flagPrecompile := ((((1 - flagAdd) - flat.getD 16 0) - flagDeref) - flat.getD 17 0)
  let jumping := (flat.getD 17 0 * nu0)
  [flagPrecompile,
   bus betaEq (flat.getD 19 0) (nu0) (nu1) (nu2),
   (nf0 * (flat.getD 2 0 - (flat.getD 1 0 + flat.getD 8 0))),
   (nf1 * (flat.getD 3 0 - (flat.getD 1 0 + flat.getD 9 0))),
   (nf2 * (flat.getD 4 0 - (flat.getD 1 0 + flat.getD 10 0))),
   (flagAdd * (nu1 - (nu0 + nu2))),
   (flat.getD 16 0 * (nu1 - (nu0 * nu2))),
   (flagDeref * (flat.getD 3 0 - (flat.getD 5 0 + flat.getD 9 0))),
   (flagDeref * (flat.getD 6 0 - nu2)),
   (jumping * (nu0 - 1)),
   (jumping * (shift.getD 0 0 - nu1)),
   (jumping * (shift.getD 1 0 - nu2)),
   ((1 - jumping) * (shift.getD 0 0 - (flat.getD 0 0 + 1))),
   ((1 - jumping) * (shift.getD 1 0 - flat.getD 1 0))]

def extension (flat shift betaEq : List EF) : List EF :=
  let domain := (twice (flat.getD 2 0) + flat.getD 5 0)
  let domain' := (twice (domain) + flat.getD 4 0)
  let domain'' := (twice (domain') + flat.getD 3 0)
  let domain''' := twice (twice ((twice (domain'') + flat.getD 0 0)))
  let isEe := (1 - flat.getD 0 0)
  let notStart := (1 - shift.getD 1 0)
  let a0 := flat.getD 14 0
  let b0 := flat.getD 19 0
  let tail0 := (shift.getD 8 0 * notStart)
  let a1 := (flat.getD 15 0 * isEe)
  let b1 := flat.getD 20 0
  let tail1 := (shift.getD 9 0 * notStart)
  let a2 := (flat.getD 16 0 * isEe)
  let b2 := flat.getD 21 0
  let tail2 := (shift.getD 10 0 * notStart)
  let a3 := (flat.getD 17 0 * isEe)
  let b3 := flat.getD 22 0
  let tail3 := (shift.getD 11 0 * notStart)
  let a4 := (flat.getD 18 0 * isEe)
  let b4 := flat.getD 23 0
  let tail4 := (shift.getD 12 0 * notStart)
  let product := quinticMul [a0, a1, a2, a3, a4] [b0, b1, b2, b3, b4]
  let equality0 := ((twice (product.getD 0 0) - a0) - b0)
  let equality1 := ((twice (product.getD 1 0) - a1) - b1)
  let equality2 := ((twice (product.getD 2 0) - a2) - b2)
  let equality3 := ((twice (product.getD 3 0) - a3) - b3)
  let equality4 := ((twice (product.getD 4 0) - a4) - b4)
  let equality0' := (equality0 + 1)
  let tail0' := (tail0 + shift.getD 1 0)
  let eqProduct := quinticMul [equality0', equality1, equality2, equality3, equality4] [tail0', tail1, tail2, tail3, tail4]
  [(flat.getD 1 0 * ((flat.getD 3 0 + flat.getD 4 0) + flat.getD 5 0)),
   bus betaEq (domain''') (flat.getD 6 0) (flat.getD 7 0) (flat.getD 13 0),
   (flat.getD 0 0 * (1 - flat.getD 0 0)),
   (flat.getD 1 0 * (1 - flat.getD 1 0)),
   (flat.getD 3 0 * (1 - flat.getD 3 0)),
   (flat.getD 4 0 * (1 - flat.getD 4 0)),
   (flat.getD 5 0 * (1 - flat.getD 5 0)),
   ((flat.getD 8 0 - ((a0 + b0) + tail0)) * flat.getD 3 0),
   ((flat.getD 9 0 - ((a1 + b1) + tail1)) * flat.getD 3 0),
   ((flat.getD 10 0 - ((a2 + b2) + tail2)) * flat.getD 3 0),
   ((flat.getD 11 0 - ((a3 + b3) + tail3)) * flat.getD 3 0),
   ((flat.getD 12 0 - ((a4 + b4) + tail4)) * flat.getD 3 0),
   ((flat.getD 8 0 - (product.getD 0 0 + tail0)) * flat.getD 4 0),
   ((flat.getD 9 0 - (product.getD 1 0 + tail1)) * flat.getD 4 0),
   ((flat.getD 10 0 - (product.getD 2 0 + tail2)) * flat.getD 4 0),
   ((flat.getD 11 0 - (product.getD 3 0 + tail3)) * flat.getD 4 0),
   ((flat.getD 12 0 - (product.getD 4 0 + tail4)) * flat.getD 4 0),
   ((flat.getD 8 0 - eqProduct.getD 0 0) * flat.getD 5 0),
   ((flat.getD 9 0 - eqProduct.getD 1 0) * flat.getD 5 0),
   ((flat.getD 10 0 - eqProduct.getD 2 0) * flat.getD 5 0),
   ((flat.getD 11 0 - eqProduct.getD 3 0) * flat.getD 5 0),
   ((flat.getD 12 0 - eqProduct.getD 4 0) * flat.getD 5 0),
   ((flat.getD 8 0 - flat.getD 24 0) * flat.getD 1 0),
   ((flat.getD 9 0 - flat.getD 25 0) * flat.getD 1 0),
   ((flat.getD 10 0 - flat.getD 26 0) * flat.getD 1 0),
   ((flat.getD 11 0 - flat.getD 27 0) * flat.getD 1 0),
   ((flat.getD 12 0 - flat.getD 28 0) * flat.getD 1 0),
   (notStart * (flat.getD 2 0 - (shift.getD 2 0 + 1))),
   (notStart * (flat.getD 0 0 - shift.getD 0 0)),
   (notStart * (flat.getD 3 0 - shift.getD 3 0)),
   (notStart * (flat.getD 4 0 - shift.getD 4 0)),
   (notStart * (flat.getD 5 0 - shift.getD 5 0)),
   (notStart * ((shift.getD 6 0 - flat.getD 6 0) - (flat.getD 0 0 + (twice (twice (isEe)) + isEe)))),
   (notStart * ((shift.getD 7 0 - flat.getD 7 0) - const 5)),
   (shift.getD 1 0 * (flat.getD 2 0 - 1))]

def poseidonHeader (flat betaEq : List EF) : List EF :=
  let domain := (twice ((flat.getD 5 0 * flat.getD 6 0)) + flat.getD 5 0)
  let domain' := (twice (domain) + flat.getD 4 0)
  let domain'' := (twice (domain') + flat.getD 9 0)
  let domain''' := (twice (domain'') + const 3)
  let notLeft := (1 - flat.getD 5 0)
  let nuA := (flat.getD 8 0 - twice (twice (notLeft)))
  [flat.getD 0 0,
   bus betaEq (domain''') (nuA) (flat.getD 1 0) (flat.getD 2 0),
   (flat.getD 0 0 * (1 - flat.getD 0 0)),
   (flat.getD 3 0 * (1 - flat.getD 3 0)),
   (flat.getD 4 0 * (1 - flat.getD 4 0)),
   (flat.getD 5 0 * (1 - flat.getD 5 0)),
   (flat.getD 9 0 * (1 - flat.getD 9 0)),
   (flat.getD 9 0 * flat.getD 3 0),
   (flat.getD 4 0 * flat.getD 3 0),
   (((1 - flat.getD 9 0) * (1 - flat.getD 4 0)) * (1 - flat.getD 3 0)),
   (flat.getD 5 0 * (flat.getD 6 0 - flat.getD 7 0)),
   (notLeft * (nuA - flat.getD 7 0))]

def poseidon (flat betaEq : List EF) : List EF := Id.run do
  let slice := fun base n => (List.range n).map fun i => flat.getD (base + i) 0
  let mut out := poseidonHeader flat betaEq
  let mut state := slice 10 16
  for r in [0:2] do
    state := Mds.round (Mds.round state (Fin.ofNat 8 (2*r))) (Fin.ofNat 8 (2*r+1))
    let post := slice (26 + 16*r) 16
    out := out ++ List.zipWith (· - ·) state post
    state := post
  state := List.zipWith (· + ·) state (row Constants.sparseFirst)
  state := Constants.matrix.map fun m => dotProduct state (row m)
  for r in [0:20] do
    let cell := flat.getD (58+r) 0
    out := out ++ [cube (state.headD 0) - cell]
    let first := if r < 19 then cell + const (Constants.scalars.getD r 0) else cell
    let rest := state.drop 1
    state := dotProduct (first :: rest) (row (Constants.firstRow.getD r [])) ::
      List.zipWith (fun x v => x + first*v) rest (row (Constants.tail.getD r []))
  state := Mds.round (Mds.round state 4) 5
  let post := slice 78 16
  out := out ++ List.zipWith (· - ·) state post
  state := Mds.round (Mds.round post 6) 7
  let feedforward := 1 - flat.getD 9 0
  let gateLo := 1 - flat.getD 3 0
  let gateHi := 1 - flat.getD 4 0 - flat.getD 3 0
  for i in [0:8] do
    let diff := state.getD i 0 + feedforward * (slice 10 16).getD i 0 - (slice 94 8).getD i 0
    out := out ++ [if i < 4 then diff else gateLo * diff,
      gateHi * (state.getD (i+8) 0 - (slice 102 8).getD i 0)]
  pure out
-- END solc

def evaluate (kind : Nat) (flat shift betaEq : List EF) : List EF :=
  if kind < 2 then []
  else if kind == 2 then execution flat shift betaEq
  else if kind == 3 then extension flat shift betaEq
  else poseidon flat betaEq

end Solidity.Air
