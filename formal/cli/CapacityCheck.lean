import ZkGuest.Programs

/-!
# The three reader capacities of the compiled node

The return type checks the correspondence with the theorem's premise.
Running the test does not introduce a proof of that premise into Lean.
-/

open ZkStatement ZkStatement.Verifier ZkGuest

private def checkCapacity (name : String) (profile : Profile) (program : Program)
    (expected : List F) : IO (PLift (Reader.capacityFor profile program = some expected)) := do
  match h : Reader.capacityFor profile program with
  | none => throw (IO.userError s!"{name} bytecode rejected by the verifier sponge")
  | some cap =>
    if eq : cap = expected then
      IO.println s!"{name} capacity matched the compiled node"
      return ⟨h.trans (congrArg some eq)⟩
    else
      throw (IO.userError s!"{name} capacity mismatch, expected {expected.map Fin.val}, \
        got {cap.map Fin.val}")

private def check : IO (PLift CapacitiesMatch) := do
  let lift ← checkCapacity "Lift" Reader.liftProfile Lift.program Node.liftCap
  let left ← checkCapacity "Step0" Reader.stepProfile Step0.program (Node.halfCap 0)
  let right ← checkCapacity "Step1" Reader.stepProfile Step1.program (Node.halfCap 1)
  return ⟨lift.down, fun i => by fin_cases i; exact left.down; exact right.down⟩

def main : IO Unit := do
  discard check
