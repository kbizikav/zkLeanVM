module

public import LeanVM.Vm.ExtStep

@[expose] public section

/-!
# A trace is a valid execution

Every row of the execution table is a step of the VM from its registers to the next row's
(`Trace.Ok.step`), so the rows are a run of the program (`Trace.Ok.run`), and a trace whose first
program counter is 0, whose last is the program's ending one and whose memory starts with the
public input is a valid execution (`Trace.Ok.valid`).

The program is well formed (`Program.WellFormed`): a precompile's domain separator is taken
modulo `p`, so a call whose separator is another bus's would be answered by that bus.
-/

namespace LeanVM.Vm

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Logup

variable {T : Trace} {program : Program}

/-- The registers at a row. -/
def Trace.reg (T : Trace) (r : ℕ) : Registers := ⟨(T.exec r).getD 0 0, (T.exec r).getD 1 0⟩

theorem Trace.Ok.rowOk (h : T.Ok program.bytecode) (L : Legit T program) {r : ℕ}
    (hr : r < 2 ^ T.he) : ∃ j, ∃ hj : j < program.code.size,
      RowOk T.memory (T.eRow r) (T.eNext r) program.code[j].columns j (T.reg r)
        (T.reg (nx T.he r)) := by
  obtain ⟨j, hj, I⟩ := L.instr r hr
  obtain ⟨b, hb⟩ := h.exec_air r hr
  have rd : ∀ a v : EF, memT a v ∈ Exec.looks (T.eRow r) → Reads T.memory a v := fun a v hm =>
    reads_of h.logMemory_le (L.exec_mem r hr _ hm rfl)
  exact ⟨j, hj, Exec.air_of hb, I, getD_castRow _ (by norm_num), getD_castRow _ (by norm_num),
    getD_castRow _ (by norm_num), getD_castRow _ (by norm_num),
    rd _ _ (by simp [Exec.looks]), rd _ _ (by simp [Exec.looks]), rd _ _ (by simp [Exec.looks])⟩

/-- **A row is a step of the VM.** -/
theorem Trace.Ok.step {permute : List F → List F} (hpos : PoseidonAirComputes permute)
    (h : T.Ok program.bytecode) (hsize : program.code.size = 2 ^ T.lb)
    (hcode : program.code.size < P) (hwf : program.WellFormed) {r : ℕ} (hr : r < 2 ^ T.he) :
    ∃ hpc : (T.reg r).pc.val < program.code.size,
      step permute T.memory (T.reg r) program.code[(T.reg r).pc.val]
        = some (T.reg (nx T.he r)) := by
  have L := h.legit hsize
  obtain ⟨j, hj, hrow⟩ := h.rowOk L hr
  have hpc : (T.reg r).pc = natToF j := of_cast (hrow.pc.symm.trans hrow.instr.pc)
  have hval : (T.reg r).pc.val = j := by rw [hpc]; exact natToF_val (by omega)
  subst hval
  refine ⟨hj, ?_⟩
  have hw := hwf _ hj
  generalize program.code[(T.reg r).pc.val] = i at hrow hw
  rcases i with ⟨op, a, c, b⟩ | ⟨s0, s1, c⟩ | ⟨a, b, c⟩ | ⟨args, c, half, off, perm⟩
    | ⟨args, c, size, op, base⟩
  · cases op
    · exact hrow.step_add permute
    · exact hrow.step_mul permute
  · exact hrow.step_deref permute
  · exact hrow.step_jump permute
  · exact poseidon_step hpos h hsize L hr hrow hw
  · exact ext_step permute h hsize L hr hrow hw

/-- **The rows are a run of the program.** -/
theorem Trace.Ok.run {permute : List F → List F} (hpos : PoseidonAirComputes permute)
    (h : T.Ok program.bytecode) (hsize : program.code.size = 2 ^ T.lb)
    (hcode : program.code.size < P) (hwf : program.WellFormed) :
    ∀ d r, r + d < 2 ^ T.he →
      run permute program T.memory d (T.reg r) = some (T.reg (r + d)) := by
  intro d
  induction d with
  | zero => intro r _; rfl
  | succ d ih =>
    intro r hr
    obtain ⟨hpc, hs⟩ := h.step hpos hsize hcode hwf (r := r) (by omega)
    have hn : nx T.he r = r + 1 := by
      unfold nx
      rw [ite_eq_left (by omega)]
    rw [LeanVMStatement.run, dite_eq_left hpc, hs, hn, Option.bind_some, ih (r + 1) (by omega)]
    congr 2
    omega

/-- The execution a trace holds: its memory, its first frame pointer, and one step for each row
after the first. -/
def Trace.execution (T : Trace) : Execution := ⟨T.memory, (T.exec 0).getD 1 0, 2 ^ T.he - 1⟩

/-- **A trace is a valid execution.** -/
theorem Trace.Ok.valid {permute : List F → List F} (hpos : PoseidonAirComputes permute)
    (h : T.Ok program.bytecode) (hsize : program.code.size = 2 ^ T.lb)
    (hcode : program.code.size < P) (hwf : program.WellFormed) (hlog : 16 ≤ T.logMemory)
    (hfirst : (T.exec 0).getD 0 0 = 0)
    (hlast : (T.exec (2 ^ T.he - 1)).getD 0 0 = natToF program.endingPc)
    {publicInput : List F} (hlen : publicInput.length = publicInputLen)
    (hpub : ∀ i, (hi : i < publicInput.length) → T.mem i = publicInput[i]) :
    T.execution.Valid permute program publicInput := by
  refine ⟨⟨T.logMemory, rfl, hlog, h.logMemory_le⟩, hlen, hpub, T.reg (2 ^ T.he - 1), ?_, hlast⟩
  show LeanVMStatement.run permute program T.memory (2 ^ T.he - 1) ⟨0, (T.exec 0).getD 1 0⟩ = _
  have h0 : (⟨0, (T.exec 0).getD 1 0⟩ : Registers) = T.reg 0 := by
    rw [Trace.reg, hfirst]
  have hpos2 : 0 < 2 ^ T.he := Nat.pos_of_ne_zero (by positivity)
  have := h.run hpos hsize hcode hwf (2 ^ T.he - 1) 0 (by omega)
  rw [Nat.zero_add] at this
  rw [h0]
  exact this

end LeanVM.Vm
