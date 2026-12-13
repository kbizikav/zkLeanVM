module

public import ZkEvm.Verifier.Code
public import ZkEvm.Claims.Code
public import ZkEvm.Constraints.Code
public import ZkEvm.Rounds.Code

@[expose] public section

/-!
# The terminal verifier's contracts, run on a proof

  lake exe evm-check CALLDATA

The model of Yul (`ZkLeanVM/Evm/Yul.lean`) runs the four contracts as the Solidity compiler
wrote them (`ZkEvm/*/Code.lean`) on a call of `verify` (`verifier/testdata/lean_node/calldata.bin`,
which `./check-all.sh vectors` writes and the contracts accept under forge): it returns a word,
and reverts with a bit of the call changed, at each of twelve places.
-/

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

def hex (bytes : Array UInt8) : String :=
  String.join (bytes.toList.map fun b =>
    String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def shown : Halt → String
  | .returned data => s!"returned {hex data}"
  | .reverted data => s!"reverted {hex data}"
  | .fuel => "out of fuel"
  | .bad => "code not well formed"

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: evm-check CALLDATA"
    return 2
  if ZkEvm.Verifier.immutables != ["EXECUTION_CLAIMS", "WHIR_ROUNDS"]
      || ZkEvm.Claims.immutables != ["CONSTRAINTS"] then
    IO.eprintln "the contracts' immutables are not the ones expected"
    return 1
  let data := (← IO.FS.readBinFile path).data
  let fuel := 100000000
  let accepted := run fuel world verifier data
  IO.println s!"the proof: {shown accepted}"
  let places := (List.range 12).map fun k => 4 + k * (data.size - 5) / 11
  let surviving := places.filter fun k =>
    match run fuel world verifier (data.modify k (· ^^^ 1)) with
    | .reverted _ => false
    | _ => true
  IO.println s!"with a bit changed: {places.length - surviving.length} of {places.length} reverted\
    {if surviving.isEmpty then "" else s!" (NOT at {surviving})"}"
  let ok := (match accepted with | .returned out => out.size == 32 | _ => false)
    && surviving.isEmpty
  pure (if ok then 0 else 1)
