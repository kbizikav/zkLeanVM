module

public import Lean.Data.Json
public import ZkLeanVM.Terminal.Grouped

@[expose] public section

namespace TerminalInput

open Lean ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

/-- Exercise the same mutations in the source and optimized Yul replays. -/
def bitFlipOffsets (size : Nat) : List Nat :=
  if size ≤ 4 then [] else (List.range 12).map fun k => 4 + k * (size - 5) / 11

def fieldOf (j : Json) : Except String F := do
  let n ← j.getNat?
  if h : n < P then return ⟨n, h⟩ else throw s!"Invalid field element {n}"

def fieldsOf (j : Json) : Except String (List F) := do
  pure (← (← j.getArr?).mapM fieldOf).toList

def natAt (j : Json) (key : String) : Except String Nat := do
  (← j.getObjVal? key).getNat?

def listAt {α : Type} (j : Json) (key : String) (f : Json → Except String α) :
    Except String (List α) := do
  pure (← (← (← j.getObjVal? key).getArr?).mapM f).toList

def efOf (j : Json) : Except String EF := do
  match ← fieldsOf j with
  | [c0, c1, c2, c3, c4] => pure ⟨c0, c1, c2, c3, c4⟩
  | _ => throw "an extension element has five coefficients"

def openingOf (j : Json) : Except String MerkleOpening := do
  pure { leafData := ← fieldsOf (← j.getObjVal? "leaf_data"), path := ← listAt j "path" fieldsOf }

def statementOf (j : Json) : Except String SparseStatement := do
  let values ← listAt j "values" fun v => do
    match ← v.getArr? with
    | #[selector, value] => pure (← selector.getNat?, ← efOf value)
    | _ => throw "a value is a selector and an extension element"
  pure { totalNumVariables := ← natAt j "total_num_variables", point := ← listAt j "point" efOf,
         values, isNext := ← (← j.getObjVal? "is_next").getBool? }

def fixedOf (j : Json) : Except String Fixed := do
  pure { numVariables := ← natAt j "num_variables", root := ← fieldsOf (← j.getObjVal? "root"),
         statements := ← listAt j "statements" statementOf,
         bindings := ← listAt j "bindings" fun b => do
           pure (← natAt b "offset", ← listAt b "prefix" efOf),
         programPrefix := ← listAt j "program_prefix" efOf }

def proofOf (j : Json) : Except String Proof := do
  return { transcript := (← listAt j "transcript" fieldOf).toArray,
           openings := ← listAt j "merkle_openings" openingOf }

def regionOf (j : Json) : Except String Region := do
  return ⟨← natAt j "start", ← fieldsOf (← j.getObjVal? "values")⟩

end TerminalInput
