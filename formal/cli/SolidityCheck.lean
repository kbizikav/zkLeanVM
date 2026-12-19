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
  let p ← Calldata.offset data 4 0
  let root ← Calldata.offset data p 0
  let fixed ← Calldata.offset data p 1
  let initial ← (← Calldata.words data root 3 8).mapM Codec.field
  let lifted ← (← Calldata.words data p 2 8).mapM Codec.field
  let expected ← (← Calldata.words data fixed 12 8).mapM Codec.field
  let k := Node.key initial lifted expected
  match ← Calldata.word data root 2 with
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

def check (path : System.FilePath) (vector : Option System.FilePath) : IO Unit := do
  let data ← IO.FS.readBinFile path
  let some k := fixtureKey data | throw (IO.userError s!"{path} has no fixture program")
  let some b := Calldata.decode k data | throw (IO.userError s!"{path} ABI did not decode")
  let some out := trace keccak256 k b | throw (IO.userError s!"{path} Solidity model rejected")
  let table : ConfigTable := fun rate n =>
    if rate == k.cfg.logInvRate && n == k.cfg.numVariables then some k.cfg else none
  let profile := {Node.profile with logInvRate := k.cfg.logInvRate}
  unless Id.run (verifyTerminal (hashK keccak256) table profile k.initialCapacity k.bytecodeLog
      b.applicationRoot (b.region k) (b.fixed k) out) do
    throw (IO.userError s!"{path} Lean verifier rejected replay")
  IO.println s!"{path} accepted by both models, {out.transcript.size} words and {out.openings.length} individual paths from {b.openings.length} opening bytes"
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
