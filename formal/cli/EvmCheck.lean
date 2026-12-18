module

public import ZkEvm.Example

@[expose] public section

/-!
# The terminal verifier's contracts, run on a proof

  lake exe evm-check CALLDATA

The model of Yul (`ZkLeanVM/Evm/Yul.lean`) runs the four contracts as the Solidity compiler
wrote them (`ZkEvm/Code.lean`) on a call of `verify` (`verifier/testdata/lean_node/calldata.bin`,
which `./check-all.sh vectors` writes and the contracts accept under forge): it returns a word,
and reverts with a bit of the call changed, at each of twelve places.
-/

open ZkLeanVM.Evm

open ZkEvm.Example

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: evm-check CALLDATA"
    return 2
  if !wired then
    IO.eprintln "the contracts' immutables are not the ones expected"
    return 1
  let data := (← IO.FS.readBinFile path).data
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
