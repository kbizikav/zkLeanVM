module

public import ZkSolidity.Transcript

@[expose] public section

namespace ZkSolidity.Polynomial

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

def horner (coefficients : List EF) (x : EF) : EF :=
  coefficients.reverse.foldl (fun acc c => acc * x + c) 0

/-- Successive powers are shared across the OOD answers and the
three commitment groups. -/
def accumulate (xs : List EF) (x : EF) : EF :=
  (xs.foldl (fun (total, power) y => (power*y + total, power*x)) (0, 1)).1



/-- The write pointer only visits the low half. The corresponding
high-half coefficient has not been overwritten. -/
def coefficients (values point : List EF) : EF :=
  let work := point.foldl (fun work x =>
    let half := work.length / 2
    List.zipWith (fun low high => high*x + low) (work.take half) (work.drop half)) values
  work.headD 0



-- BEGIN solc (tools/gen_solidity.py)
def sumcheck (hash : Hash) (initial : EF) (rounds degree powBits : Nat) :
    Action (List EF × EF) := do
  let mut target := initial
  let mut point := []
  for _ in [0:rounds] do
    let cs ← readExtension (degree + 1)
    expect (cs.foldl (· + ·) (cs.headD 0) == target)
    grinding hash powBits
    let challenge ← sample hash
    point := point ++ [challenge]
    target := horner cs challenge
  pure (point, target)
-- END solc

end ZkSolidity.Polynomial
