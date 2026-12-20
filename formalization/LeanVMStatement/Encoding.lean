module

public import LeanVMStatement.Vm

@[expose] public section

/-!
# The bytecode as the verifier reads it

An instruction is 12 field elements, the execution table's instruction columns
(`field_representation`, `leanvm/crates/lean_vm/src/isa/encoder.rs`):

  operand_a, operand_b, operand_c, flag_a, flag_b, flag_c, flag_c_fp, flag_ab_fp, flag_mul,
  flag_jump, aux_1, aux_2

and the bytecode is the table of its instructions, each padded with zeros to 16 cells
(`Bytecode::instructions_multilinear`). `aux_1` is 1 for an addition and 2 for a dereference;
`aux_2` is a precompile's domain separator, which carries its compile-time arguments.
-/

namespace LeanVMStatement

/-- An instruction's 12 columns, by name. -/
structure InstructionColumns where
  operandA : F := 0
  operandB : F := 0
  operandC : F := 0
  flagA : F := 0
  flagB : F := 0
  flagC : F := 0
  flagCFp : F := 0
  flagAbFp : F := 0
  flagMul : F := 0
  flagJump : F := 0
  aux1 : F := 0
  aux2 : F := 0

def InstructionColumns.toList (c : InstructionColumns) : List F :=
  [c.operandA, c.operandB, c.operandC, c.flagA, c.flagB, c.flagC, c.flagCFp, c.flagAbFp, c.flagMul,
    c.flagJump, c.aux1, c.aux2]

namespace InstructionColumns

def setA (c : InstructionColumns) : MemOrConstant → InstructionColumns
  | .constant x => { c with flagA := 1, operandA := x }
  | .memoryAfterFp offset => { c with flagA := 0, operandA := offset }

def setB (c : InstructionColumns) : MemOrConstant → InstructionColumns
  | .constant x => { c with flagB := 1, operandB := x }
  | .memoryAfterFp offset => { c with flagB := 0, operandB := offset }

def setC (c : InstructionColumns) : MemOrFpOrConstant → InstructionColumns
  | .fpRelative offset => { c with flagCFp := 1, operandC := offset }
  | .memoryAfterFp offset => { c with flagC := 0, operandC := offset }
  | .constant x => { c with flagC := 1, operandC := x }

def setArgs (c : InstructionColumns) : PrecompileArgs → InstructionColumns
  | .fpRelative offsetA offsetB => { c with flagAbFp := 1, operandA := offsetA, operandB := offsetB }
  | .values a b => (c.setA a).setB b

end InstructionColumns

/-- The columns of an instruction. -/
def Instruction.columns : Instruction → InstructionColumns
  | .computation .add argA argC res => (({ aux1 := 1 } : InstructionColumns).setA argA |>.setB res).setC argC
  | .computation .mul argA argC res => (({ flagMul := 1 } : InstructionColumns).setA argA |>.setB res).setC argC
  | .deref shift0 shift1 res =>
    ({ aux1 := 2, flagA := 0, operandA := shift0, flagB := 1, operandB := shift1 } : InstructionColumns).setC res
  | .jump condition dest updatedFp =>
    (({ flagJump := 1 } : InstructionColumns).setA condition |>.setB dest).setC updatedFp
  | .poseidon16 args res halfOutput hardcodedOffsetLeft permute =>
    -- 3 + 2 · permute + 4 · out8 + 8 · left + 16 · left · offset
    let out8 := (!halfOutput && !permute) || (halfOutput && permute)
    let flags := 3 + (if permute then 2 else 0) + (if out8 then 4 else 0)
      + (if hardcodedOffsetLeft.isSome then 8 else 0)
    let aux2 := natToF flags + 16 * hardcodedOffsetLeft.getD 0
    (({ aux2 } : InstructionColumns).setArgs args).setC res
  | .extensionOp args res size op baseA =>
    -- 4 · base + 8 · add + 16 · dot + 32 · eq + 64 · size
    let flags := (if baseA then 4 else 0) + (match op with | .add => 8 | .dotProduct => 16 | .eq => 32)
    (({ aux2 := natToF (flags + 64 * size) } : InstructionColumns).setArgs args).setC res

/-- The bytecode's table: 16 cells an instruction, the 12 columns then zeros. -/
def Program.bytecode (program : Program) : List F :=
  program.code.toList.flatMap fun instruction => instruction.columns.toList ++ [0, 0, 0, 0]

end LeanVMStatement
