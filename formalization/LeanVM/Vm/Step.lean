module

public import LeanVM.Vm.Legit

@[expose] public section

/-!
# One row, one instruction

An execution row that holds an instruction's columns, satisfies the constraints, and whose three
lookups are of cells of the memory (`RowOk`) is a step of the VM: for an addition, a
multiplication, a dereference and a jump (`RowOk.step_add`, ...), and for a precompile up to the
call itself (`RowOk.pre`), which the precompile's own table answers.
-/

namespace LeanVM.Vm

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Logup

/-! ## The execution table's constraints, by name -/

structure Exec.Air (f n : List EF) : Prop where
  cA : (1 - f.getD 11 0 - f.getD 15 0) * (f.getD 2 0 - (f.getD 1 0 + f.getD 8 0)) = 0
  cB : (1 - f.getD 12 0 - f.getD 15 0) * (f.getD 3 0 - (f.getD 1 0 + f.getD 9 0)) = 0
  cC : (1 - f.getD 13 0 - f.getD 14 0) * (f.getD 4 0 - (f.getD 1 0 + f.getD 10 0)) = 0
  add : Exec.flagAdd f * (Exec.nuB f - (Exec.nuA f + Exec.nuC f)) = 0
  mul : f.getD 16 0 * (Exec.nuB f - Exec.nuA f * Exec.nuC f) = 0
  deref1 : Exec.flagDeref f * (f.getD 3 0 - (f.getD 5 0 + f.getD 9 0)) = 0
  deref2 : Exec.flagDeref f * (f.getD 6 0 - Exec.nuC f) = 0
  jump1 : f.getD 17 0 * Exec.nuA f * (Exec.nuA f - 1) = 0
  jump2 : f.getD 17 0 * Exec.nuA f * (n.getD 0 0 - Exec.nuB f) = 0
  jump3 : f.getD 17 0 * Exec.nuA f * (n.getD 1 0 - Exec.nuC f) = 0
  next_pc : (1 - f.getD 17 0 * Exec.nuA f) * (n.getD 0 0 - (f.getD 0 0 + 1)) = 0
  next_fp : (1 - f.getD 17 0 * Exec.nuA f) * (n.getD 1 0 - f.getD 1 0) = 0

theorem Exec.air_of {f n b : List EF}
    (h : ∀ k, 2 ≤ k → k < 14 → (executionConstraints f n b).getD k 0 = 0) : Exec.Air f n := by
  have g : ∀ k, k < 12 → (Exec.rest f n).getD k 0 = 0 := fun k _ => by
    have := h (k + 2) (by omega) (by omega)
    rwa [Exec.constraints_eq] at this
  exact ⟨g 0 (by norm_num), g 1 (by norm_num), g 2 (by norm_num), g 3 (by norm_num),
    g 4 (by norm_num), g 5 (by norm_num), g 6 (by norm_num), g 7 (by norm_num),
    g 8 (by norm_num), g 9 (by norm_num), g 10 (by norm_num), g 11 (by norm_num)⟩

/-! ## Reading the memory -/

/-- `addr` and `val` are an address and the cell at it. -/
def Reads (m : Memory) (addr val : EF) : Prop :=
  ∃ a v : F, addr = EF.ofBase a ∧ val = EF.ofBase v ∧ m.read a = some v

/-- The trace's memory. -/
def Trace.memory (T : Trace) : Memory := ⟨2 ^ T.logMemory, T.mem⟩

theorem natToF_val {n : ℕ} (h : n < P) : (natToF n).val = n := Nat.mod_eq_of_lt h

/-- A lookup of a cell of the memory reads it. -/
theorem reads_of {T : Trace} (hlog : T.logMemory ≤ 26) {addr val : EF}
    (h : ∃ row < 2 ^ T.logMemory, memT addr val = T.memTup row) : Reads T.memory addr val := by
  obtain ⟨row, hrow, heq⟩ := h
  obtain ⟨ha, hv⟩ := memT_inj heq
  have hP : P = 2130706433 := rfl
  have h26 : (2 : ℕ) ^ T.logMemory ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hlog
  refine ⟨natToF row, T.mem row, ha, hv, ?_⟩
  have hval : (natToF row).val = row := natToF_val (by omega)
  simp only [Memory.read, Trace.memory, hval, hrow, ↓reduceIte]

/-! ## Operands -/

theorem sem_A (a : MemOrConstant) {m : Memory} {fp : F} {x fl ab op addr val : EF}
    (hx : x = EF.ofBase fp) (hfl : fl = EF.ofBase a.flag) (hop : op = EF.ofBase a.operand)
    (hab : ab = 0) (hread : Reads m addr val) (hc : (1 - fl - ab) * (addr - (x + op)) = 0) :
    ∃ v, a.value m fp = some v ∧ fl * op + (1 - fl - ab) * val + ab * (x + op) = EF.ofBase v := by
  subst hx hfl hop hab
  cases a with
  | constant c =>
    have h1 : EF.ofBase (MemOrConstant.flag (.constant c)) = 1 := rfl
    have h2 : EF.ofBase (MemOrConstant.operand (.constant c)) = EF.ofBase c := rfl
    exact ⟨c, rfl, by rw [h1, h2]; ring⟩
  | memoryAfterFp off =>
    obtain ⟨a', v', rfl, rfl, hr⟩ := hread
    have h0 : EF.ofBase (MemOrConstant.flag (.memoryAfterFp off)) = 0 := rfl
    have h2 : EF.ofBase (MemOrConstant.operand (.memoryAfterFp off)) = EF.ofBase off := rfl
    rw [h0, h2] at hc ⊢
    have ha : a' = fp + off := of_cast (by rw [ofBase_add]; linear_combination hc)
    refine ⟨v', ?_, by ring⟩
    rw [MemOrConstant.value, ← ha]
    exact hr

theorem sem_C (c : MemOrFpOrConstant) {m : Memory} {fp : F} {x fl ab op addr val : EF}
    (hx : x = EF.ofBase fp) (hfl : fl = EF.ofBase c.flag) (hab : ab = EF.ofBase c.flagFp)
    (hop : op = EF.ofBase c.operand) (hread : Reads m addr val)
    (hc : (1 - fl - ab) * (addr - (x + op)) = 0) :
    ∃ v, c.value m fp = some v ∧ fl * op + (1 - fl - ab) * val + ab * (x + op) = EF.ofBase v := by
  subst hx hfl hop hab
  cases c with
  | memoryAfterFp off =>
    obtain ⟨a', v', rfl, rfl, hr⟩ := hread
    have h0 : EF.ofBase (MemOrFpOrConstant.flag (.memoryAfterFp off)) = 0 := rfl
    have h1 : EF.ofBase (MemOrFpOrConstant.flagFp (.memoryAfterFp off)) = 0 := rfl
    have h2 : EF.ofBase (MemOrFpOrConstant.operand (.memoryAfterFp off)) = EF.ofBase off := rfl
    rw [h0, h1, h2] at hc ⊢
    have ha : a' = fp + off := of_cast (by rw [ofBase_add]; linear_combination hc)
    refine ⟨v', ?_, by ring⟩
    rw [MemOrFpOrConstant.value, ← ha]
    exact hr
  | fpRelative off =>
    have h0 : EF.ofBase (MemOrFpOrConstant.flag (.fpRelative off)) = 0 := rfl
    have h1 : EF.ofBase (MemOrFpOrConstant.flagFp (.fpRelative off)) = 1 := rfl
    have h2 : EF.ofBase (MemOrFpOrConstant.operand (.fpRelative off)) = EF.ofBase off := rfl
    exact ⟨fp + off, rfl, by rw [h0, h1, h2, ofBase_add]; ring⟩
  | constant k =>
    have h0 : EF.ofBase (MemOrFpOrConstant.flag (.constant k)) = 1 := rfl
    have h1 : EF.ofBase (MemOrFpOrConstant.flagFp (.constant k)) = 0 := rfl
    have h2 : EF.ofBase (MemOrFpOrConstant.operand (.constant k)) = EF.ofBase k := rfl
    exact ⟨k, rfl, by rw [h0, h1, h2]; ring⟩

theorem sem_args (args : PrecompileArgs) {m : Memory} {fp : F}
    {x flA flB ab opA opB addrA valA addrB valB : EF}
    (hx : x = EF.ofBase fp) (hflA : flA = EF.ofBase args.flagA) (hflB : flB = EF.ofBase args.flagB)
    (hab : ab = EF.ofBase args.flagFp) (hopA : opA = EF.ofBase args.operandA)
    (hopB : opB = EF.ofBase args.operandB) (hreadA : Reads m addrA valA)
    (hreadB : Reads m addrB valB) (hcA : (1 - flA - ab) * (addrA - (x + opA)) = 0)
    (hcB : (1 - flB - ab) * (addrB - (x + opB)) = 0) :
    ∃ va vb, args.value m fp = some (va, vb)
      ∧ flA * opA + (1 - flA - ab) * valA + ab * (x + opA) = EF.ofBase va
      ∧ flB * opB + (1 - flB - ab) * valB + ab * (x + opB) = EF.ofBase vb := by
  cases args with
  | fpRelative offA offB =>
    subst hx hflA hflB hab hopA hopB
    have h0 : EF.ofBase (PrecompileArgs.flagA (.fpRelative offA offB)) = 0 := rfl
    have h0' : EF.ofBase (PrecompileArgs.flagB (.fpRelative offA offB)) = 0 := rfl
    have h1 : EF.ofBase (PrecompileArgs.flagFp (.fpRelative offA offB)) = 1 := rfl
    have h2 : EF.ofBase (PrecompileArgs.operandA (.fpRelative offA offB)) = EF.ofBase offA := rfl
    have h3 : EF.ofBase (PrecompileArgs.operandB (.fpRelative offA offB)) = EF.ofBase offB := rfl
    exact ⟨fp + offA, fp + offB, rfl, by rw [h0, h1, h2, ofBase_add]; ring,
      by rw [h0', h1, h3, ofBase_add]; ring⟩
  | values a b =>
    obtain ⟨va, hva, ea⟩ := sem_A a hx hflA hopA hab hreadA hcA
    obtain ⟨vb, hvb, eb⟩ := sem_A b hx hflB hopB hab hreadB hcB
    exact ⟨va, vb, by simp [PrecompileArgs.value, hva, hvb], ea, eb⟩

/-! ## A row -/

/-- The row `f`, followed by `n`, holds the columns `c` at program counter `j`, with registers
`reg` and then `reg'`, on the memory `m`. -/
structure RowOk (m : Memory) (f n : List EF) (c : InstructionColumns) (j : ℕ)
    (reg reg' : Registers) : Prop where
  air : Exec.Air f n
  instr : IsInstr f c j
  pc : f.getD 0 0 = EF.ofBase reg.pc
  fp : f.getD 1 0 = EF.ofBase reg.fp
  pc' : n.getD 0 0 = EF.ofBase reg'.pc
  fp' : n.getD 1 0 = EF.ofBase reg'.fp
  readA : Reads m (f.getD 2 0) (f.getD 5 0)
  readB : Reads m (f.getD 3 0) (f.getD 6 0)
  readC : Reads m (f.getD 4 0) (f.getD 7 0)

variable {m : Memory} {f n : List EF} {c : InstructionColumns} {j : ℕ} {reg reg' : Registers}

/-- A row that does not jump goes to the next instruction with the same frame pointer. -/
theorem RowOk.next_plain (h : RowOk m f n c j reg reg') (hj : f.getD 17 0 * Exec.nuA f = 0) :
    reg' = { reg with pc := reg.pc + 1 } := by
  have e1 := h.air.next_pc
  have e2 := h.air.next_fp
  rw [hj, sub_zero, one_mul, h.pc', h.pc] at e1
  rw [hj, sub_zero, one_mul, h.fp', h.fp] at e2
  have hpc : reg'.pc = reg.pc + 1 :=
    of_cast (by rw [ofBase_add, ofBase_one']; linear_combination e1)
  have hfp : reg'.fp = reg.fp := of_cast (by linear_combination e2)
  cases reg'
  cases reg
  simp only [Registers.mk.injEq]
  exact ⟨hpc, hfp⟩

theorem RowOk.step_add (permute : List F → List F) {a : MemOrConstant} {c' : MemOrFpOrConstant}
    {b : MemOrConstant}
    (h : RowOk m f n (Instruction.computation .add a c' b).columns j reg reg') :
    step permute m reg (.computation .add a c' b) = some reg' := by
  have I := h.instr
  rw [columns_add] at I
  have A := h.air
  have ab0 : f.getD 15 0 = 0 := I.flagAbFp
  obtain ⟨va, hva, ea⟩ := sem_A a h.fp I.flagA I.operandA ab0 h.readA A.cA
  obtain ⟨vb, hvb, eb⟩ := sem_A b h.fp I.flagB I.operandB ab0 h.readB A.cB
  obtain ⟨vc, hvc, ec⟩ := sem_C c' h.fp I.flagC I.flagCFp I.operandC h.readC A.cC
  have e18 : f.getD 18 0 = 1 := I.aux1
  have e17 : f.getD 17 0 = 0 := I.flagJump
  have hadd : Exec.flagAdd f = 1 := by
    rw [Exec.flagAdd, e18, const_eq]
    norm_num
  have hb : vb = va + vc := by
    have := A.add
    rw [hadd, one_mul, show Exec.nuA f = _ from ea, show Exec.nuB f = _ from eb,
      show Exec.nuC f = _ from ec] at this
    exact of_cast (by rw [ofBase_add]; linear_combination this)
  rw [h.next_plain (by rw [e17, zero_mul])]
  simp [step, hva, hvc, hvb, hb, Operation.apply]

theorem RowOk.step_mul (permute : List F → List F) {a : MemOrConstant} {c' : MemOrFpOrConstant}
    {b : MemOrConstant}
    (h : RowOk m f n (Instruction.computation .mul a c' b).columns j reg reg') :
    step permute m reg (.computation .mul a c' b) = some reg' := by
  have I := h.instr
  rw [columns_mul] at I
  have A := h.air
  have ab0 : f.getD 15 0 = 0 := I.flagAbFp
  obtain ⟨va, hva, ea⟩ := sem_A a h.fp I.flagA I.operandA ab0 h.readA A.cA
  obtain ⟨vb, hvb, eb⟩ := sem_A b h.fp I.flagB I.operandB ab0 h.readB A.cB
  obtain ⟨vc, hvc, ec⟩ := sem_C c' h.fp I.flagC I.flagCFp I.operandC h.readC A.cC
  have e16 : f.getD 16 0 = 1 := I.flagMul
  have e17 : f.getD 17 0 = 0 := I.flagJump
  have hb : vb = va * vc := by
    have := A.mul
    rw [e16, one_mul, show Exec.nuA f = _ from ea, show Exec.nuB f = _ from eb,
      show Exec.nuC f = _ from ec] at this
    exact of_cast (by rw [ofBase_mul]; linear_combination this)
  rw [h.next_plain (by rw [e17, zero_mul])]
  simp [step, hva, hvc, hvb, hb, Operation.apply]

theorem ofBase_two : EF.ofBase (2 : F) = 2 := by
  show EF.ofBase (natToF 2) = 2
  rw [ofBase_natToF]
  norm_num

theorem RowOk.step_deref (permute : List F → List F) {shift0 shift1 : F}
    {c' : MemOrFpOrConstant}
    (h : RowOk m f n (Instruction.deref shift0 shift1 c').columns j reg reg') :
    step permute m reg (.deref shift0 shift1 c') = some reg' := by
  have I := h.instr
  rw [columns_deref] at I
  have A := h.air
  obtain ⟨vc, hvc, ec⟩ := sem_C c' h.fp I.flagC I.flagCFp I.operandC h.readC A.cC
  have e11 : f.getD 11 0 = 0 := I.flagA
  have e15 : f.getD 15 0 = 0 := I.flagAbFp
  have e8 : f.getD 8 0 = EF.ofBase shift0 := I.operandA
  have e9 : f.getD 9 0 = EF.ofBase shift1 := I.operandB
  have e18 : f.getD 18 0 = 2 := I.aux1.trans ofBase_two
  have e17 : f.getD 17 0 = 0 := I.flagJump
  have hderef : Exec.flagDeref f = 1 := by
    rw [Exec.flagDeref, e18]
    linear_combination two_mul_half
  obtain ⟨a1, v1, ha1, hv1, hr1⟩ := h.readA
  obtain ⟨a2, v2, ha2, hv2, hr2⟩ := h.readB
  have hA := A.cA
  rw [e11, e15, e8, h.fp, ha1] at hA
  have h1 : a1 = reg.fp + shift0 := of_cast (by rw [ofBase_add]; linear_combination hA)
  have hD := A.deref1
  rw [hderef, one_mul, ha2, hv1, e9] at hD
  have h2 : a2 = v1 + shift1 := of_cast (by rw [ofBase_add]; linear_combination hD)
  have hV := A.deref2
  rw [hderef, one_mul, hv2, show Exec.nuC f = _ from ec] at hV
  have h3 : v2 = vc := of_cast (by linear_combination hV)
  rw [h.next_plain (by rw [e17, zero_mul])]
  rw [h1] at hr1
  rw [h2] at hr2
  simp [step, hr1, hr2, hvc, h3]

theorem RowOk.step_jump (permute : List F → List F) {a b : MemOrConstant}
    {c' : MemOrFpOrConstant} (h : RowOk m f n (Instruction.jump a b c').columns j reg reg') :
    step permute m reg (.jump a b c') = some reg' := by
  have I := h.instr
  rw [columns_jump] at I
  have A := h.air
  have ab0 : f.getD 15 0 = 0 := I.flagAbFp
  obtain ⟨va, hva, ea⟩ := sem_A a h.fp I.flagA I.operandA ab0 h.readA A.cA
  obtain ⟨vb, hvb, eb⟩ := sem_A b h.fp I.flagB I.operandB ab0 h.readB A.cB
  obtain ⟨vc, hvc, ec⟩ := sem_C c' h.fp I.flagC I.flagCFp I.operandC h.readC A.cC
  have e17 : f.getD 17 0 = 1 := I.flagJump
  have ea' : Exec.nuA f = EF.ofBase va := ea
  have eb' : Exec.nuB f = EF.ofBase vb := eb
  have ec' : Exec.nuC f = EF.ofBase vc := ec
  have hbool := A.jump1
  rw [e17, one_mul, ea'] at hbool
  rcases mul_eq_zero.mp hbool with h0 | h1
  · have hva0 : va = 0 := of_cast h0
    rw [h.next_plain (by rw [ea', h0, mul_zero])]
    simp [step, hva, hvb, hvc, hva0]
  · have hva1 : va = 1 := of_cast (by rw [ofBase_one']; linear_combination h1)
    have e2 := A.jump2
    have e3 := A.jump3
    rw [e17, one_mul, ea', hva1, ofBase_one', one_mul, h.pc', eb'] at e2
    rw [e17, one_mul, ea', hva1, ofBase_one', one_mul, h.fp', ec'] at e3
    have hpc : reg'.pc = vb := of_cast (by linear_combination e2)
    have hfp : reg'.fp = vc := of_cast (by linear_combination e3)
    have h10 : (1 : F) ≠ 0 := by decide
    cases reg'
    simp only at hpc hfp
    subst hpc hfp
    simp [step, hva, hvb, hvc, hva1, h10]

/-- **A precompile's row**: the two arguments and the result are read, the precompile's tuple is
of their values, the row calls, and the next row is the next instruction. -/
theorem RowOk.pre {args : PrecompileArgs} {c' : MemOrFpOrConstant}
    (h : RowOk m f n c j reg reg') (hA : c.flagA = args.flagA) (hB : c.flagB = args.flagB)
    (hAb : c.flagAbFp = args.flagFp) (hoA : c.operandA = args.operandA)
    (hoB : c.operandB = args.operandB) (hC : c.flagC = c'.flag) (hCFp : c.flagCFp = c'.flagFp)
    (hoC : c.operandC = c'.operand) (h16 : c.flagMul = 0) (h17 : c.flagJump = 0)
    (h18 : c.aux1 = 0) :
    ∃ va vb vc, args.value m reg.fp = some (va, vb) ∧ c'.value m reg.fp = some vc
      ∧ Exec.nuA f = EF.ofBase va ∧ Exec.nuB f = EF.ofBase vb ∧ Exec.nuC f = EF.ofBase vc
      ∧ Exec.flagPre f = 1 ∧ reg' = { reg with pc := reg.pc + 1 } := by
  have I := h.instr
  have A := h.air
  obtain ⟨va, vb, hv, ea, eb⟩ := sem_args args h.fp (hA ▸ I.flagA) (hB ▸ I.flagB)
    (hAb ▸ I.flagAbFp) (hoA ▸ I.operandA) (hoB ▸ I.operandB) h.readA h.readB A.cA A.cB
  obtain ⟨vc, hvc, ec⟩ := sem_C c' h.fp (hC ▸ I.flagC) (hCFp ▸ I.flagCFp) (hoC ▸ I.operandC)
    h.readC A.cC
  have e16 : f.getD 16 0 = 0 := by rw [I.flagMul, h16]; rfl
  have e17 : f.getD 17 0 = 0 := by rw [I.flagJump, h17]; rfl
  have e18 : f.getD 18 0 = 0 := by rw [I.aux1, h18]; rfl
  refine ⟨va, vb, vc, hv, hvc, ea, eb, ec, ?_, h.next_plain (by rw [e17, zero_mul])⟩
  rw [Exec.flagPre, Exec.flagAdd, Exec.flagDeref, e16, e17, e18]
  ring

end LeanVM.Vm
