module

public import ZkEvm.Code

@[expose] public section

/-! A local deployment for running a terminal proof through the generated verifier. -/

namespace ZkEvm.Example

open ZkLeanVM.Evm

def claimsAt : Word := 0x1001
def roundsAt : Word := 0x1002
def constraintsAt : Word := 0x1003

/-- The four contracts, each deployed with the addresses of the ones it calls. -/
def world (a : Word) : Option Contract :=
  if a = claimsAt then some (ZkEvm.Claims.contract fun _ => constraintsAt)
  else if a = roundsAt then some (ZkEvm.Rounds.contract fun _ => 0)
  else if a = constraintsAt then some (ZkEvm.Constraints.contract fun _ => 0)
  else none

def verifier : Contract := ZkEvm.Verifier.contract fun k => if k = 0 then claimsAt else roundsAt

def wired : Bool :=
  Verifier.immutables == ["EXECUTION_CLAIMS", "WHIR_ROUNDS"] &&
  Claims.immutables == ["CONSTRAINTS"] && Constraints.immutables.isEmpty && Rounds.immutables.isEmpty

def fuel : Nat := 100000000

def hex (bytes : Array UInt8) : String :=
  String.join (bytes.toList.map fun b =>
    String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def shown : Halt → String
  | .returned data => s!"returned {hex data}"
  | .reverted data => s!"reverted {hex data}"
  | .committed .. => "unexpected state change"
  | .fuel => "out of fuel"
  | .bad => "code not well formed"

end ZkEvm.Example
