module

public import TerminalInput
public import ZkEvm.Example

@[expose] public section

/-!
# Replay the optimized Yul on terminal calldata

`lake exe evm-check CALLDATA` uses the four contracts generated from
the deploy profile. The original call must return a 32-byte word. Each
single-bit change after the selector must revert at the sampled offsets.
The return check here only inspects the length of the result.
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
  let places := TerminalInput.bitFlipOffsets data.size
  let surviving := places.filter fun k =>
    match run fuel world verifier (data.modify k (· ^^^ 1)) with
    | .reverted _ => false
    | _ => true
  IO.println s!"with a bit changed: {places.length - surviving.length} of {places.length} reverted\
    {if surviving.isEmpty then "" else s!" (NOT at {surviving})"}"
  let ok := (match accepted with | .returned out => out.size == 32 | _ => false)
    && surviving.isEmpty
  pure (if ok then 0 else 1)
