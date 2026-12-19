module

public import ZkSolidity.Statements
public import ZkSolidity.Air
public import ZkSolidity.Lookup

@[expose] public section

/-!
# Grouped LogUp evaluation

In each section the table contributes all its AIR checks except the two bus
entries. The inverse checks follow, in groups of at most eight fractions.
The alpha exponent and the number of leading coordinates already multiplied
are carried across sections.
-/

namespace ZkSolidity.Grouped

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

structure Challenges where
  gamma : EF
  betaEq : List EF
  equality : List EF
  alpha : EF
  balance : EF

/-- Memory and bytecode rows keep only the eight pairs and their helper. -/
def columns (s : Section) (row : List EF) : List EF × List EF :=
  if s.kind < 2 then (row, []) else
    let start := Dimensions.helperStart s.kind + 5 * Dimensions.groups s.kind
    (row.take start, row.drop start)

def merge (acc f : EF × EF) : EF × EF :=
  let right := if f.1 == 1 then acc.2 else f.1 * acc.2
  (acc.1 * f.2 + right, acc.2 * f.2)

def aggregate : List (EF × EF) → EF × EF
  | [] => (0, 1)
  | x :: xs => xs.foldl merge x

def extensionGenerator : EF := ⟨0,1,0,0,0⟩

def helper (flat : List EF) (start : Nat) : EF :=
  ((flat.drop start).take 5).foldr (fun c acc => c + extensionGenerator * acc) 0

def inverseCheck (s : Section) (flat : List EF) (fractions : List (EF × EF)) (g : Nat) : EF × EF :=
  let (num, den) := aggregate ((fractions.drop (8*g)).take 8)
  let inv := helper flat (Dimensions.helperStart s.kind + 5*g)
  (inv * den - 1, inv * num)

def checks (s : Section) (row point : List EF) (c : Challenges) : List EF × EF :=
  let (flat, shift) := columns s row
  let air := Air.evaluate s.kind (flat.take (Dimensions.columns (s.kind - 2))) shift c.betaEq
  let fractions := Lookup.fractions s.kind s.logRows point flat c.betaEq air c.gamma
  let inv := (List.range (Dimensions.groups s.kind)).map (inverseCheck s flat fractions)
  (air.drop 2 ++ inv.map (·.1), inv.foldl (fun acc pair => acc + pair.2) 0)

structure Running where
  total : EF := 0
  alphaPower : EF := 1
  padding : EF := 1
  padded : Nat := 0

def evaluateFrom (c : Challenges) (point : List EF) :
    List Statements.Claim → Running → Option EF
  | [], r => some r.total
  | (s, row) :: rest, r => do
    let h := s.logRows
    let lead := point.length - h
    guard (h ≤ point.length ∧ r.padded ≤ lead)
    let p := Statements.pointAt point h
    let (cs, balance) := checks s row p c
    let constraint := Polynomial.horner cs c.alpha * r.alphaPower
    let padding := ((point.drop r.padded).take (lead-r.padded)).foldl (· * ·) r.padding
    let equality := eqPoly (c.equality.drop (c.equality.length - h)) p
    let total := r.total + padding * (equality * constraint + c.balance * balance)
    evaluateFrom c point rest
      ⟨total, r.alphaPower * c.alpha.pow cs.length, padding, lead⟩

def evaluate (d : Dimensions) (rows : List (List EF)) (c : Challenges)
    (point : List EF) : Option EF :=
  evaluateFrom c point (d.helpers.1.zip rows) {}

end ZkSolidity.Grouped
