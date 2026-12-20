module

public import LeanVMStatement.Field

@[expose] public section

/-!
# The VM

What a valid execution of a bytecode is: the relation the proof system's knowledge soundness is
about. It is the meaning the three AIR tables and their buses give an instruction
(`leanvm/crates/lean_vm/src/tables`), not the interpreter's (`isa/instruction.rs`), which also
decides which cell to write. The two differ where the AIR is the looser:

* Addresses are field elements. `fp + offset` is a sum in `F`, and a cell is read when the sum,
  as an integer, is below the memory's size: nothing keeps `fp` itself below it.
* The memory is total and read-only. Every operand that names a cell is read, also where the
  interpreter would not read it (the destination of a jump that is not taken).
* A precompile reads every cell its table looks up, also those its result does not depend on
  (the 16 cells at a Poseidon call's result whatever its output length, the 5 cells at each base
  operand of an extension operation).

The Poseidon permutation is a parameter here; `LeanVMStatement.Poseidon` gives the VM's.
-/

namespace LeanVMStatement

/-- An operand that is a constant or the cell `m[fp + offset]` (`MemOrConstant`). -/
inductive MemOrConstant where
  | constant (c : F)
  | memoryAfterFp (offset : F)
  deriving DecidableEq, Repr

/-- An operand that is the cell `m[fp + offset]`, the address `fp + offset` itself, or a constant
(`MemOrFpOrConstant`). -/
inductive MemOrFpOrConstant where
  | memoryAfterFp (offset : F)
  | fpRelative (offset : F)
  | constant (c : F)
  deriving DecidableEq, Repr

/-- A precompile's two arguments: both addresses `fp + offset`, or each a constant or a cell. The
encoding has one flag for the first form (`EXEC_COL_FLAG_AB_FP`), so no mixed form exists. -/
inductive PrecompileArgs where
  | fpRelative (offsetA offsetB : F)
  | values (a b : MemOrConstant)
  deriving DecidableEq, Repr

inductive Operation where
  | add
  | mul
  deriving DecidableEq, Repr

inductive ExtensionOp where
  | add
  | dotProduct
  | eq
  deriving DecidableEq, Repr

/-- An instruction (`Instruction`, without its debugging label). -/
inductive Instruction where
  /-- `res = argA op argC`. -/
  | computation (op : Operation) (argA : MemOrConstant) (argC : MemOrFpOrConstant) (res : MemOrConstant)
  /-- `m[m[fp + shift0] + shift1] = res`. -/
  | deref (shift0 shift1 : F) (res : MemOrFpOrConstant)
  /-- If `condition` is 1, go to `dest` with frame pointer `updatedFp`; if 0, to the next
  instruction. No other condition is valid. -/
  | jump (condition dest : MemOrConstant) (updatedFp : MemOrFpOrConstant)
  /-- Poseidon on 16 cells: the left 8 at the first argument, or 4 at `hardcodedOffsetLeft` then 4
  at the first argument; the right 8 at the second. Written at `res`: the permutation's first 16
  or 8 (`halfOutput`) cells if `permute`, else the compression's (input added) first 8 or 4. -/
  | poseidon16 (args : PrecompileArgs) (res : MemOrFpOrConstant) (halfOutput : Bool)
      (hardcodedOffsetLeft : Option F) (permute : Bool)
  /-- Over `size` extension elements at the second argument and as many elements at the first
  (base-field cells if `baseA`): the sum of the `a_i + b_i`, the sum of the `a_i b_i`, or the
  product of the `2 a_i b_i - a_i - b_i + 1`, equal to the extension element at `res`. -/
  | extensionOp (args : PrecompileArgs) (res : MemOrFpOrConstant) (size : Nat) (op : ExtensionOp)
      (baseA : Bool)
  deriving DecidableEq, Repr

/-- A bytecode: instruction `i` is at program counter `i`. -/
structure Program where
  code : Array Instruction

/-- The program counter an execution ends at: the last instruction's (`Bytecode::ending_pc`). -/
def Program.endingPc (program : Program) : Nat := program.code.size - 1

/-- An instruction whose compile-time numbers the bytecode holds without wrapping: a Poseidon
call's hard-coded offset is an address (below `2^26`, `MAX_LOG_MEMORY_SIZE`), and an extension
operation's size is below `2^24`. The encoder refuses any other
(`lean_vm/src/isa/encoder.rs`): the bytecode holds a call's domain separator modulo `p`, and one
that wraps could be another bus's. -/
def Instruction.WellFormed : Instruction → Prop
  | .poseidon16 _ _ _ offset _ => (offset.getD 0).val < 2 ^ 26
  | .extensionOp _ _ size _ _ => size < 2 ^ 24
  | _ => True

/-- Every instruction of the program is well formed. -/
def Program.WellFormed (program : Program) : Prop :=
  ∀ (j : Nat) (hj : j < program.code.size), program.code[j].WellFormed

/-- The memory: `size` cells, never written. `cell` matters below `size` only. -/
structure Memory where
  size : Nat
  cell : Nat → F

namespace Memory

/-- The cell at address `a`, if `a` is below the size. -/
def read (m : Memory) (a : F) : Option F :=
  if a.val < m.size then some (m.cell a.val) else none

/-- The `n` cells at `a, a + 1, ...` (sums in the field), if all are below the size. -/
def readSlice (m : Memory) (a : F) : Nat → Option (List F)
  | 0 => some []
  | n + 1 => do
    let rest ← m.readSlice a n
    let last ← m.read (a + natToF n)
    pure (rest ++ [last])

/-- The extension element at the five cells from `a`. -/
def readEF (m : Memory) (a : F) : Option EF := do
  let c0 ← m.read a
  let c1 ← m.read (a + 1)
  let c2 ← m.read (a + 2)
  let c3 ← m.read (a + 3)
  let c4 ← m.read (a + 4)
  pure ⟨c0, c1, c2, c3, c4⟩

end Memory

/-- The program counter and the frame pointer, both field elements. -/
structure Registers where
  pc : F
  fp : F
  deriving DecidableEq, Repr

def MemOrConstant.value (m : Memory) (fp : F) : MemOrConstant → Option F
  | .constant c => some c
  | .memoryAfterFp offset => m.read (fp + offset)

def MemOrFpOrConstant.value (m : Memory) (fp : F) : MemOrFpOrConstant → Option F
  | .memoryAfterFp offset => m.read (fp + offset)
  | .fpRelative offset => some (fp + offset)
  | .constant c => some c

def PrecompileArgs.value (m : Memory) (fp : F) : PrecompileArgs → Option (F × F)
  | .fpRelative offsetA offsetB => some (fp + offsetA, fp + offsetB)
  | .values a b => do
    let a ← a.value m fp
    let b ← b.value m fp
    pure (a, b)

def Operation.apply : Operation → F → F → F
  | .add, a, b => a + b
  | .mul, a, b => a * b

/-- One element's term of an extension operation. -/
def ExtensionOp.term : ExtensionOp → EF → EF → EF
  | .add, a, b => a + b
  | .dotProduct, a, b => a * b
  | .eq, a, b => a * b + a * b - a - b + 1

/-- The value of an extension operation over the elements `i, i + 1, ..., i + n - 1` (`n ≥ 1`):
the terms' sum, or their product for `eq`. A base operand is one cell, of five that are read. -/
def extensionOpValue (m : Memory) (op : ExtensionOp) (baseA : Bool) (a b : F) (i : Nat) :
    Nat → Option EF
  | 0 => none
  | n + 1 => do
    let va ←
      if baseA then (do
        let _ ← m.readSlice (a + natToF i) 5
        let v ← m.read (a + natToF i)
        pure (EF.ofBase v))
      else m.readEF (a + natToF (5 * i))
    let vb ← m.readEF (b + natToF (5 * i))
    let term := op.term va vb
    match n with
    | 0 => pure term
    | _ + 1 => do
      let tail ← extensionOpValue m op baseA a b (i + 1) n
      pure (match op with
        | .eq => term * tail
        | _ => term + tail)

/-- Whether the first `n` cells of `out` are the first `n` of `expected`. -/
def prefixEq (n : Nat) (out expected : List F) : Bool :=
  out.take n == expected.take n

/-- One instruction: the next registers, or `none` if the memory does not satisfy it. `permute` is
the Poseidon permutation, on lists of 16 cells. -/
def step (permute : List F → List F) (m : Memory) (r : Registers) : Instruction → Option Registers
  | .computation op argA argC res => do
    let a ← argA.value m r.fp
    let c ← argC.value m r.fp
    let b ← res.value m r.fp
    if b = op.apply a c then pure { r with pc := r.pc + 1 } else none
  | .deref shift0 shift1 res => do
    let pointer ← m.read (r.fp + shift0)
    let value ← m.read (pointer + shift1)
    let expected ← res.value m r.fp
    if value = expected then pure { r with pc := r.pc + 1 } else none
  | .jump condition dest updatedFp => do
    let condition ← condition.value m r.fp
    let dest ← dest.value m r.fp
    let updatedFp ← updatedFp.value m r.fp
    if condition = 0 then pure { r with pc := r.pc + 1 }
    else if condition = 1 then pure { pc := dest, fp := updatedFp }
    else none
  | .poseidon16 args res halfOutput hardcodedOffsetLeft permuteOnly => do
    let (a, b) ← args.value m r.fp
    let c ← res.value m r.fp
    let (leftLo, leftHi) := match hardcodedOffsetLeft with
      | some offset => (offset, a)
      | none => (a, a + 4)
    let inLo ← m.readSlice leftLo 4
    let inHi ← m.readSlice leftHi 4
    let inRight ← m.readSlice b 8
    let out ← m.readSlice c 16
    let input := inLo ++ inHi ++ inRight
    let permuted := permute input
    let ok :=
      if permuteOnly then prefixEq (if halfOutput then 8 else 16) out permuted
      else prefixEq (if halfOutput then 4 else 8) out (List.zipWith (· + ·) permuted input)
    if ok then pure { r with pc := r.pc + 1 } else none
  | .extensionOp args res size op baseA => do
    let (a, b) ← args.value m r.fp
    let c ← res.value m r.fp
    let value ← extensionOpValue m op baseA a b 0 size
    let out ← m.readEF c
    if out = value then pure { r with pc := r.pc + 1 } else none

/-- `n` instructions of `program` from `r`. -/
def run (permute : List F → List F) (program : Program) (m : Memory) : Nat → Registers → Option Registers
  | 0, r => some r
  | n + 1, r =>
    if h : r.pc.val < program.code.size then
      (step permute m r program.code[r.pc.val]).bind (run permute program m n)
    else none

/-- The number of public-input cells, the memory's first (`PUBLIC_INPUT_LEN`). -/
def publicInputLen : Nat := 8

/-- An execution, as a witness: the memory, the first frame pointer (any field element: the proof
does not constrain it), and the number of instructions run. -/
structure Execution where
  memory : Memory
  fp : F
  steps : Nat

/-- The execution is a valid one of `program` on `publicInput`: the memory has `2^κ` cells,
`16 ≤ κ ≤ 26` (`MIN_LOG_MEMORY_SIZE`, `MAX_LOG_MEMORY_SIZE`), and starts with the public input, and
on it the program runs from program counter 0 to its ending one. -/
def Execution.Valid (permute : List F → List F) (program : Program) (publicInput : List F)
    (e : Execution) : Prop :=
  (∃ κ : Nat, e.memory.size = 2 ^ κ ∧ 16 ≤ κ ∧ κ ≤ 26) ∧
  publicInput.length = publicInputLen ∧
  (∀ i, (h : i < publicInput.length) → e.memory.cell i = publicInput[i]) ∧
  ∃ final : Registers,
    run permute program e.memory e.steps { pc := 0, fp := e.fp } = some final ∧
    final.pc = natToF program.endingPc

/-- `program` has a valid execution on `publicInput`. -/
def ValidExecution (permute : List F → List F) (program : Program) (publicInput : List F) : Prop :=
  ∃ e : Execution, e.Valid permute program publicInput

end LeanVMStatement
