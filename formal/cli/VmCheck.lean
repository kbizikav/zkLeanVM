module

public import Lean.Data.Json
public import ZkStatement.Encoding
public import ZkStatement.Poseidon

@[expose] public section

/-!
# The VM semantics against the Rust interpreter

  lake exe vm-check DIR...

Each directory holds an execution the Rust wrote (`dump_execution_for_lean`,
`leanvm/crates/lean_prover/src/test_zkvm.rs`): `exec.json` (instructions, public input, first frame
pointer, number of cycles) and `memory.bin` (the proved memory). Checks that `ZkStatement.run`
accepts it and ends at the ending program counter, that it rejects the memory with one cell
changed (for those of the sampled cells that an instruction reads), and that the instructions
encode to the table the Rust verifier reads (`bytecode_mle.bin`).
-/

open Lean ZkStatement

def fieldOf (j : Json) : Except String F := do
  pure (natToF (← j.getNat?))

def memOrConstant (j : Json) : Except String MemOrConstant :=
  match j.getObjVal? "c" with
  | .ok c => do pure (.constant (← fieldOf c))
  | .error _ => do pure (.memoryAfterFp (← fieldOf (← j.getObjVal? "m")))

def operand (j : Json) : Except String MemOrFpOrConstant :=
  match j.getObjVal? "c", j.getObjVal? "fp" with
  | .ok c, _ => do pure (.constant (← fieldOf c))
  | _, .ok offset => do pure (.fpRelative (← fieldOf offset))
  | _, _ => do pure (.memoryAfterFp (← fieldOf (← j.getObjVal? "m")))

def precompileArgs (a b : Json) : Except String PrecompileArgs := do
  match ← operand a, ← operand b with
  | .fpRelative offsetA, .fpRelative offsetB => pure (.fpRelative offsetA offsetB)
  | .fpRelative _, _ | _, .fpRelative _ => throw "a precompile with one argument relative to fp"
  | _, _ => pure (.values (← memOrConstant a) (← memOrConstant b))

def instruction (j : Json) : Except String Instruction := do
  let field (k : String) := j.getObjVal? k
  match ← (← field "op").getStr? with
  | "add" => pure (.computation .add (← memOrConstant (← field "a")) (← operand (← field "c"))
      (← memOrConstant (← field "res")))
  | "mul" => pure (.computation .mul (← memOrConstant (← field "a")) (← operand (← field "c"))
      (← memOrConstant (← field "res")))
  | "deref" => pure (.deref (← fieldOf (← field "s0")) (← fieldOf (← field "s1"))
      (← operand (← field "res")))
  | "jump" => pure (.jump (← memOrConstant (← field "cond")) (← memOrConstant (← field "dest"))
      (← operand (← field "fp")))
  | "poseidon" =>
    let left ← match ← field "left" with
      | .null => pure none
      | offset => pure (some (← fieldOf offset))
    pure (.poseidon16 (← precompileArgs (← field "a") (← field "b")) (← operand (← field "res"))
      (← (← field "half").getBool?) left (← (← field "permute").getBool?))
  | "ext" =>
    let op ← match ← (← field "kind").getStr? with
      | "add" => pure ExtensionOp.add
      | "dot" => pure ExtensionOp.dotProduct
      | "eq" => pure ExtensionOp.eq
      | kind => throw s!"extension operation {kind}"
    pure (.extensionOp (← precompileArgs (← field "a") (← field "b")) (← operand (← field "res"))
      (← (← field "size").getNat?) op (← (← field "be").getBool?))
  | op => throw s!"instruction {op}"

/-- The cells of a file of little-endian `u32`. -/
def cellsOf (bytes : ByteArray) : Array F := Id.run do
  let mut cells := Array.mkEmpty (bytes.size / 4)
  for i in [0:bytes.size / 4] do
    let byte (k : Nat) := (bytes.get! (4 * i + k)).toNat
    cells := cells.push (natToF (byte 0 + 256 * byte 1 + 65536 * byte 2 + 16777216 * byte 3))
  pure cells

def memoryOf (cells : Array F) : Memory := { size := cells.size, cell := fun i => cells.getD i 0 }

/-- Whether the execution ends at the ending program counter. -/
def accepts (program : Program) (cells : Array F) (fp : F) (cycles : Nat) : Bool :=
  match run Poseidon.permute program (memoryOf cells) cycles { pc := 0, fp := fp } with
  | some final => final.pc == natToF program.endingPc
  | none => false

def check (dir : System.FilePath) : IO Bool := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "exec.json")))
  let (program, publicInput, fp, cycles) ← IO.ofExcept (do
    let code ← (← (← json.getObjVal? "code").getArr?).mapM instruction
    let publicInput ← (← (← json.getObjVal? "public_input").getArr?).mapM fieldOf
    pure (({ code } : Program), publicInput, ← fieldOf (← json.getObjVal? "fp"),
      ← (← json.getObjVal? "cycles").getNat?))
  let cells := cellsOf (← IO.FS.readBinFile (dir / "memory.bin"))
  let starts := (List.range publicInput.size).all fun i => cells.getD i 0 == publicInput[i]!
  -- The instructions' encoding, against the table the Rust verifier reads.
  let encoded := program.bytecode == (cellsOf (← IO.FS.readBinFile (dir / "bytecode_mle.bin"))).toList
  let ok := accepts program cells fp cycles
  -- One cell changed: the cells written before the frame's are the hints' and the precompiles'.
  let top := fp.val
  let samples := (List.range 64).map fun k => (k * top) / 64
  let rejected := samples.filter fun i => !accepts program (cells.modify i (· + 1)) fp cycles
  IO.println s!"{dir}: {program.code.size} instructions, {cycles} cycles, 2^{cells.size.log2} cells: \
    {if ok && starts then "accepted" else "REJECTED"}; \
    {rejected.length} of {samples.length} one-cell changes rejected; \
    encoding {if encoded then "matches" else "DIFFERS"}"
  pure (ok && starts && encoded)

def main (dirs : List String) : IO UInt32 := do
  let results ← dirs.mapM fun dir => check (System.FilePath.mk dir)
  pure (if results.all id then 0 else 1)
