module

public import LeanVM.Vm.Trace
public import LeanVMStatement.Encoding

@[expose] public section

/-!
# An instruction's columns, and its tuple in the bytecode

Each instruction's 12 columns from its operands' flags (`columns_add`, ...), the bytecode's tuple
of instruction `j` (`bytecodeTuple_program`), and what an execution row that looks it up holds
(`IsInstr`, `isInstr_of`).
-/

namespace LeanVM.Vm

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Logup

/-! ## Operands -/

/-- 1 for a constant. -/
def _root_.LeanVMStatement.MemOrConstant.flag : MemOrConstant → F
  | .constant _ => 1
  | .memoryAfterFp _ => 0

def _root_.LeanVMStatement.MemOrConstant.operand : MemOrConstant → F
  | .constant c => c
  | .memoryAfterFp offset => offset

/-- 1 for a constant. -/
def _root_.LeanVMStatement.MemOrFpOrConstant.flag : MemOrFpOrConstant → F
  | .constant _ => 1
  | _ => 0

/-- 1 for an address after the frame pointer. -/
def _root_.LeanVMStatement.MemOrFpOrConstant.flagFp : MemOrFpOrConstant → F
  | .fpRelative _ => 1
  | _ => 0

def _root_.LeanVMStatement.MemOrFpOrConstant.operand : MemOrFpOrConstant → F
  | .memoryAfterFp offset => offset
  | .fpRelative offset => offset
  | .constant c => c

def _root_.LeanVMStatement.PrecompileArgs.flagA : PrecompileArgs → F
  | .fpRelative _ _ => 0
  | .values a _ => a.flag

def _root_.LeanVMStatement.PrecompileArgs.flagB : PrecompileArgs → F
  | .fpRelative _ _ => 0
  | .values _ b => b.flag

/-- 1 for two addresses after the frame pointer. -/
def _root_.LeanVMStatement.PrecompileArgs.flagFp : PrecompileArgs → F
  | .fpRelative _ _ => 1
  | .values _ _ => 0

def _root_.LeanVMStatement.PrecompileArgs.operandA : PrecompileArgs → F
  | .fpRelative offsetA _ => offsetA
  | .values a _ => a.operand

def _root_.LeanVMStatement.PrecompileArgs.operandB : PrecompileArgs → F
  | .fpRelative _ offsetB => offsetB
  | .values _ b => b.operand

/-! ## Each instruction's columns -/

theorem columns_add (a : MemOrConstant) (c : MemOrFpOrConstant) (b : MemOrConstant) :
    (Instruction.computation .add a c b).columns =
      { operandA := a.operand, operandB := b.operand, operandC := c.operand, flagA := a.flag,
        flagB := b.flag, flagC := c.flag, flagCFp := c.flagFp, aux1 := 1 } := by
  cases a <;> cases b <;> cases c <;> rfl

theorem columns_mul (a : MemOrConstant) (c : MemOrFpOrConstant) (b : MemOrConstant) :
    (Instruction.computation .mul a c b).columns =
      { operandA := a.operand, operandB := b.operand, operandC := c.operand, flagA := a.flag,
        flagB := b.flag, flagC := c.flag, flagCFp := c.flagFp, flagMul := 1 } := by
  cases a <;> cases b <;> cases c <;> rfl

theorem columns_deref (shift0 shift1 : F) (c : MemOrFpOrConstant) :
    (Instruction.deref shift0 shift1 c).columns =
      { operandA := shift0, operandB := shift1, operandC := c.operand, flagB := 1,
        flagC := c.flag, flagCFp := c.flagFp, aux1 := 2 } := by
  cases c <;> rfl

theorem columns_jump (a b : MemOrConstant) (c : MemOrFpOrConstant) :
    (Instruction.jump a b c).columns =
      { operandA := a.operand, operandB := b.operand, operandC := c.operand, flagA := a.flag,
        flagB := b.flag, flagC := c.flag, flagCFp := c.flagFp, flagJump := 1 } := by
  cases a <;> cases b <;> cases c <;> rfl

/-- A Poseidon call's domain separator. -/
def poseidonAux (halfOutput : Bool) (offset : Option F) (permute : Bool) : F :=
  natToF (3 + (if permute then 2 else 0)
      + (if (!halfOutput && !permute) || (halfOutput && permute) then 4 else 0)
      + (if offset.isSome then 8 else 0))
    + 16 * offset.getD 0

theorem columns_poseidon (args : PrecompileArgs) (c : MemOrFpOrConstant) (halfOutput : Bool)
    (offset : Option F) (permute : Bool) :
    (Instruction.poseidon16 args c halfOutput offset permute).columns =
      { operandA := args.operandA, operandB := args.operandB, operandC := c.operand,
        flagA := args.flagA, flagB := args.flagB, flagC := c.flag, flagCFp := c.flagFp,
        flagAbFp := args.flagFp, aux2 := poseidonAux halfOutput offset permute } := by
  rcases args with ⟨_, _⟩ | ⟨a, b⟩
  · cases c <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl

/-- An extension operation's domain separator, as a natural number. -/
def extAux (size : ℕ) (op : ExtensionOp) (baseA : Bool) : ℕ :=
  (if baseA then 4 else 0) + (match op with | .add => 8 | .dotProduct => 16 | .eq => 32)
    + 64 * size

theorem columns_ext (args : PrecompileArgs) (c : MemOrFpOrConstant) (size : ℕ)
    (op : ExtensionOp) (baseA : Bool) :
    (Instruction.extensionOp args c size op baseA).columns =
      { operandA := args.operandA, operandB := args.operandB, operandC := c.operand,
        flagA := args.flagA, flagB := args.flagB, flagC := c.flag, flagCFp := c.flagFp,
        flagAbFp := args.flagFp, aux2 := natToF (extAux size op baseA) } := by
  rcases args with ⟨_, _⟩ | ⟨a, b⟩
  · cases c <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl

/-- `aux1`, `flagMul` and `flagJump` say what the instruction is. -/
theorem columns_kind (i : Instruction) :
    (i.columns.aux1 = natToF 1 ∧ i.columns.flagMul = natToF 0 ∧ i.columns.flagJump = natToF 0)
      ∨ (i.columns.aux1 = natToF 0 ∧ i.columns.flagMul = natToF 1 ∧ i.columns.flagJump = natToF 0)
      ∨ (i.columns.aux1 = natToF 2 ∧ i.columns.flagMul = natToF 0 ∧ i.columns.flagJump = natToF 0)
      ∨ (i.columns.aux1 = natToF 0 ∧ i.columns.flagMul = natToF 0 ∧ i.columns.flagJump = natToF 1)
      ∨ (i.columns.aux1 = natToF 0 ∧ i.columns.flagMul = natToF 0
        ∧ i.columns.flagJump = natToF 0) := by
  rcases i with ⟨op, a, c, b⟩ | ⟨s0, s1, c⟩ | ⟨a, b, c⟩ | ⟨args, c, half, off, perm⟩
    | ⟨args, c, size, op, base⟩
  · cases op
    · rw [columns_add]; exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [columns_mul]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · rw [columns_deref]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · rw [columns_jump]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · rw [columns_poseidon]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  · rw [columns_ext]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))

/-! ## The bytecode's tuple -/

theorem drop_take_flatMap {α β : Type} (g : α → List β) (n : ℕ) (hg : ∀ a, (g a).length = n) :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length), ((l.flatMap g).drop (j * n)).take n = g l[j]
  | [], j, hj => absurd hj (Nat.not_lt_zero j)
  | a :: l, 0, _ => by
    rw [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.take_left' (hg a)]
    rfl
  | a :: l, j + 1, hj => by
    rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← hg a,
      List.drop_left, hg a]
    exact drop_take_flatMap g n hg l j (Nat.lt_of_succ_lt_succ hj)

/-- **The tuple of instruction `j`**: its 12 columns, `j`, two zeros and the separator 2. -/
theorem bytecodeTuple_program (program : Program) {j : ℕ} (hj : j < program.code.size) :
    bytecodeTuple program.bytecode j =
      program.code[j].columns.toList.map EF.ofBase
        ++ [EF.ofBase (natToF j), 0, 0, EF.ofBase (natToF 2)] := by
  have hchunk : ((program.bytecode.map EF.ofBase).drop (j * 16)).take 16
      = (program.code[j].columns.toList ++ [0, 0, 0, 0]).map EF.ofBase := by
    rw [← List.map_drop, ← List.map_take, Program.bytecode,
      drop_take_flatMap (fun i : Instruction => i.columns.toList ++ [0, 0, 0, 0]) 16
        (fun _ => rfl) program.code.toList j (by simpa using hj)]
    simp
  rw [bytecodeTuple, hchunk]
  simp only [InstructionColumns.toList, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.replicate, List.zipWith_cons_cons, List.zipWith_nil_right, add_zero,
    List.cons.injEq, and_true, true_and]
  exact ⟨zero_add _, rfl, rfl, zero_add _⟩

/-- The execution row `f` holds the columns `c` at program counter `j`. -/
structure IsInstr (f : List EF) (c : InstructionColumns) (j : ℕ) : Prop where
  operandA : f.getD 8 0 = EF.ofBase c.operandA
  operandB : f.getD 9 0 = EF.ofBase c.operandB
  operandC : f.getD 10 0 = EF.ofBase c.operandC
  flagA : f.getD 11 0 = EF.ofBase c.flagA
  flagB : f.getD 12 0 = EF.ofBase c.flagB
  flagC : f.getD 13 0 = EF.ofBase c.flagC
  flagCFp : f.getD 14 0 = EF.ofBase c.flagCFp
  flagAbFp : f.getD 15 0 = EF.ofBase c.flagAbFp
  flagMul : f.getD 16 0 = EF.ofBase c.flagMul
  flagJump : f.getD 17 0 = EF.ofBase c.flagJump
  aux1 : f.getD 18 0 = EF.ofBase c.aux1
  aux2 : f.getD 19 0 = EF.ofBase c.aux2
  pc : f.getD 0 0 = EF.ofBase (natToF j)

theorem Exec.bcT_eq (f : List EF) : Exec.bcT f =
    [f.getD 8 0, f.getD 9 0, f.getD 10 0, f.getD 11 0, f.getD 12 0, f.getD 13 0, f.getD 14 0,
      f.getD 15 0, f.getD 16 0, f.getD 17 0, f.getD 18 0, f.getD 19 0, f.getD 0 0, 0, 0,
      EF.ofBase (natToF 2)] := rfl

/-- **A row that looks up instruction `j` holds its columns.** -/
theorem isInstr_of {f : List EF} {program : Program} {j : ℕ} (hj : j < program.code.size)
    (h : Exec.bcT f = bytecodeTuple program.bytecode j) :
    IsInstr f program.code[j].columns j := by
  rw [bytecodeTuple_program program hj, Exec.bcT_eq] at h
  simp only [InstructionColumns.toList, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ## The precompile flag of an instruction's row -/

theorem two_mul_half : (2 : EF) * const ((P + 1) / 2) = 1 := by
  rw [const_eq]
  have h : ((2 * ((P + 1) / 2) : ℕ) : EF) = ((P + 1 : ℕ) : EF) := congrArg _ (by decide)
  rw [Nat.cast_mul, Nat.cast_add, CharP.cast_eq_zero EF P] at h
  simpa using h

/-- **An instruction's row calls a precompile or does not**: the flag is 0 or 1. -/
theorem flagPre_legit {f : List EF} {c : InstructionColumns} {j : ℕ} (h : IsInstr f c j)
    {i : Instruction} (hc : c = i.columns) :
    Exec.flagPre f = 0 ∨ Exec.flagPre f = 1 := by
  subst hc
  have e : Exec.flagPre f = 1 - (f.getD 18 0 * const 2 - f.getD 18 0 * f.getD 18 0) - f.getD 16 0
      - f.getD 18 0 * (f.getD 18 0 - 1) * const ((P + 1) / 2) - f.getD 17 0 := rfl
  rw [e, h.aux1, h.flagMul, h.flagJump, const_eq]
  rcases columns_kind i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> simp only [ofBase_natToF]
  · exact Or.inl (by push_cast; ring)
  · exact Or.inl (by push_cast; ring)
  · exact Or.inl (by push_cast; linear_combination -two_mul_half)
  · exact Or.inl (by push_cast; ring)
  · exact Or.inr (by push_cast; ring)

end LeanVM.Vm
