module

public import ZkSolidity.Transcript

@[expose] public section

namespace ZkSolidity.Polynomial

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

def horner (coefficients : List EF) (x : EF) : EF :=
  coefficients.reverse.foldl (fun acc c => acc * x + c) 0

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

end ZkSolidity.Polynomial
