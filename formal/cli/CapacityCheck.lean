import ZkGuest.Resume
import ZkGuest.Node.Main
import ZkGuest.Lift.Code
import ZkGuest.Step0.Code
import ZkGuest.Step1.Code

/-!
# The three reader capacities of the compiled node

Run `lake env lean --run cli/CapacityCheck.lean` after `./check-all.sh guest`.
The equalities are executable checks, outside the kernel proofs.
-/

open ZkStatement ZkStatement.Verifier ZkGuest

private def checkCapacity (name : String) (profile : Profile) (program : Program)
    (expected : List F) : IO Unit := do
  let some cap := Reader.capacityFor profile program
    | throw (IO.userError s!"{name} bytecode rejected by the verifier sponge")
  unless cap == expected do
    throw (IO.userError s!"{name} capacity mismatch, expected {expected.map Fin.val}, \
      got {cap.map Fin.val}")
  IO.println s!"{name} capacity matched the compiled node"

def main : IO Unit := do
  checkCapacity "Lift" Reader.liftProfile Lift.program Node.liftCap
  checkCapacity "Step0" Reader.stepProfile Step0.program (Node.halfCap 0)
  checkCapacity "Step1" Reader.stepProfile Step1.program (Node.halfCap 1)
