module

public import TerminalInput
public import ZkSolidity.Calldata
public import ZkSolidity.NodeConfig

@[expose] public section

/-! # Differential checks on the raw ABI fixtures -/

open Lean ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal ZkSolidity

namespace SolidityCheck

/-- The XMSS demo has its own rate and query counts. It is a compatibility
fixture, independent of the Node table used in the theorem. -/
def demoConfig : WhirConfig :=
  { Node.config with
    logInvRate := 3
    rounds := [⟨42,1,28,0⟩, ⟨18,1,28,0⟩, ⟨13,1,28,0⟩, ⟨10,0,28,0⟩] }

def fixtureKey (data : ByteArray) : Option Key := do
  let p ← Calldata.program data
  let k := Node.key p.root.capacity p.liftedCapacity p.fixedPrograms.expectedSecondaryRoot
  match p.root.rate with
  | 6 => pure k
  | 3 => pure {k with cfg := demoConfig}
  | _ => none

def sameOpening (a b : MerkleOpening) : Bool :=
  a.leafData == b.leafData && a.path == b.path

def checkVector (k : Key) (b : Submission) (out : Proof) (path : System.FilePath) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let input ← IO.ofExcept (TerminalInput.fieldsOf (← IO.ofExcept (j.getObjVal? "public_input")))
  let cap ← IO.ofExcept (TerminalInput.fieldsOf (← IO.ofExcept (j.getObjVal? "capacity")))
  let region ← IO.ofExcept (TerminalInput.regionOf (← IO.ofExcept (j.getObjVal? "region")))
  let fixed ← IO.ofExcept (TerminalInput.fixedOf (← IO.ofExcept (j.getObjVal? "fixed")))
  let reference ← IO.ofExcept (TerminalInput.proofOf (← IO.ofExcept (j.getObjVal? "proof")))
  unless k.cfg.logInvRate == 6 && b.applicationRoot == input && k.initialCapacity == cap &&
      (b.region k).values == region.values && (b.region k).start == region.start &&
      k.fixedRoot == fixed.root &&
      statementObservation (b.fixed k).statements == statementObservation fixed.statements &&
      out.transcript == reference.transcript && out.openings.length == reference.openings.length &&
      (out.openings.zip reference.openings).all (fun (a, b) => sameOpening a b) do
    throw (IO.userError s!"{path} differs from the ABI replay")
  IO.println s!"  Rust input and every reconstructed path match {path}"

/-- The Forge codec test also sends the proof before the program and adds a trailing word. -/
def checkCalldata (k : Key) (data : ByteArray) : IO Unit := do
  let some p := Calldata.offset data 4 0 | throw (IO.userError "missing program offset")
  let some q := Calldata.offset data 4 1 | throw (IO.userError "missing proof offset")
  -- Only canonical fixtures can be split at the two offsets and reassembled unchanged.
  unless p == 68 && p < q do return
  let proofTail := data.extract q data.size
  let programTail := data.extract p q
  let head := Calldata.selector ++ beOfNat 32 (64 + proofTail.size) ++ beOfNat 32 64
  let swapped := head.toByteArray ++ proofTail ++ programTail ++ (beOfNat 32 0xdead).toByteArray
  unless (Calldata.matchesKey swapped k).isSome && Calldata.returned swapped do
    throw (IO.userError "reordered ABI tails were rejected")
  let some fixed := Calldata.offset data p 1 | throw (IO.userError "missing layout offset")
  let mode := fixed + 31
  let changed := data.set! mode (data[mode]! ^^^ 1)
  unless (Calldata.program changed).isSome && !Calldata.returned changed do
    throw (IO.userError "wrong two-commitment mode was not rejected after ABI decoding")
  let badKey := {k with bytecodeLog := k.bytecodeLog + 1}
  if (Calldata.matchesKey data badKey).isSome then
    throw (IO.userError "different program matched the fixture key")
  if Calldata.returned (data.extract 0 (q + 14 * 32)) then
    throw (IO.userError "truncated proof head accepted")
  let pos := q + 15 * 32 - 1
  let badLane := data.set! pos 1
  if Calldata.returned badLane then
    throw (IO.userError "nonzero unused bits in rootValue accepted")
  IO.println "  ABI tail permutation accepted, wrong mode, key, truncated head and bad packing rejected"

/-- Leave the selector intact so the mutations exercise the ABI arguments. -/
def bitFlipOffsets (size : Nat) : List Nat :=
  let first := Calldata.selector.length
  let samples := 12
  if size ≤ first then [] else
    (List.range samples).map fun i => first + i * (size - first - 1) / (samples - 1)

def check (path : System.FilePath) (vector : Option System.FilePath) : IO Unit := do
  let data ← IO.FS.readBinFile path
  let some k := fixtureKey data | throw (IO.userError s!"{path} has no fixture program")
  let some b := Calldata.decode k data | throw (IO.userError s!"{path} ABI did not decode")
  unless Calldata.returned data do
    throw (IO.userError s!"{path} claim forwarding or return check failed")
  let some out := trace keccak256 k b | throw (IO.userError s!"{path} Solidity model rejected")
  let table : ConfigTable := fun rate n =>
    if rate == k.cfg.logInvRate && n == k.cfg.numVariables then some k.cfg else none
  let profile := {Node.profile with logInvRate := k.cfg.logInvRate}
  unless Id.run (verifyTerminal (hashK keccak256) table profile k.initialCapacity k.bytecodeLog
      b.applicationRoot (b.region k) (b.fixed k) out) do
    throw (IO.userError s!"{path} Lean verifier rejected replay")
  IO.println s!"{path} accepted by both models, {out.transcript.size} words and {out.openings.length} individual paths from {b.openings.length} opening bytes"
  let offsets := bitFlipOffsets data.size
  for i in offsets do
    if Calldata.returned ⟨data.data.modify i (· ^^^ 1)⟩ then
      throw (IO.userError s!"{path} accepted a bit change at byte {i}")
  IO.println s!"  {offsets.length} single-bit mutations rejected"
  if vector.isNone then checkCalldata k data
  if let some file := vector then checkVector k b out file

end SolidityCheck

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] => SolidityCheck.check file none
  | [file, vector] => SolidityCheck.check file (some vector)
  | _ =>
    IO.eprintln "usage: solidity-check CALLDATA [PROOF_JSON]"
    return 2
  pure 0
