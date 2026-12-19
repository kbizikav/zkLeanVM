module

public import ZkSolidity.Program

@[expose] public section

/-!
# The paired equality cache in LeanVmWhirArithmetic

Lanes are field values. Each block holds one cubic in the query point,
except for a possible unpaired last coordinate.
-/

namespace ZkSolidity.BaseEq

open ZkStatement ZkStatement.Verifier

inductive Block
  | pair (a b c d : EF)
  | last (r : EF)

-- BEGIN solc (tools/gen_solidity.py)
def coefficients (r s : EF) : Block :=
  let rs := (r * s)
  let twiceRs := (rs + rs)
  let twiceR := (r + r)
  let twiceS := (s + s)
  let a := (((1 - r) - s) + rs)
  let b := ((twiceR + s) - (1 + twiceRs))
  let c := ((twiceS + r) - (1 + twiceRs))
  let d := ((((twiceRs + twiceRs) - twiceR) - twiceS) + 1)
  .pair a b c d
-- END solc

def prepare : List EF → List Block
  | [] => []
  | [r] => [.last r]
  | r :: s :: rest => coefficients r s :: prepare rest

def evaluate : List Block → EF → EF
  | [], _ => 1
  | .last r :: _, x => (1 - r) + ((r + r) - 1) * x
  | .pair a b c d :: rest, x =>
    let x2 := x * x
    let x3 := x2 * x
    ((a + b*x) + (c*x2 + d*x3)) * evaluate rest (x2*x2)

/-- Reusing a cache after an odd number of coordinates would change the pairs. -/
def skip (cache : List Block) (point : List EF) (k : Nat) : List Block :=
  if k % 2 = 0 then cache.drop (k / 2) else prepare (point.drop k)

end ZkSolidity.BaseEq
