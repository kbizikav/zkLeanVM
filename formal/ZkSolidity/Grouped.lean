module

public import ZkSolidity.Statements
public import ZkSolidity.Air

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

def integer (point : List EF) : EF :=
  point.foldl (fun value p => value + value + p) 0

/-- Normalized source columns. Only the fingerprint and multiplicity are read
for an instruction, so the unused operand positions in the row are zero. -/
def columns (s : Section) (row point : List EF) : List EF × List EF :=
  match s.table with
  | none =>
    let data := if s.kind = 0 then row.take 16 else (List.range 8).flatMap fun i =>
      row.getD (2*i) 0 :: List.replicate 11 0 ++ [row.getD (2*i+1) 0]
    (data ++ [integer point] ++ row.drop 16, [])
  | some t =>
    let start := t.nColumns + 5 * s.groups.length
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
  let inv := helper flat (s.sourceColumns + 5*g)
  (inv * den - 1, inv * num)

def checks (s : Section) (row point : List EF) (c : Challenges) : List EF × EF :=
  let (flat, shift) := columns s row point
  let air := Air.evaluate s.kind (flat.take (Dimensions.columns (s.kind - 2))) shift c.betaEq
  let fractions := s.fractions flat shift c.gamma c.betaEq
  let inv := (List.range s.groups.length).map (inverseCheck s flat fractions)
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
