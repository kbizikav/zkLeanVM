module

public import ZkLeanVM.Vm.Step

@[expose] public section

/-!
# A precompile's call is answered

An execution row that calls a precompile, with a domain separator that is neither the memory's
nor the bytecode's, has its tuple on a row of the extension-operation or of the Poseidon table
(`Trace.Ok.matched`). The separator says which and with what arguments, when it is a number the
field does not wrap (`Instruction.WellFormed`): a Poseidon call's is odd and an extension
operation's a multiple of 4, so a Poseidon row answers the first with the call's flags and offset
(`Trace.Ok.match_poseidon`) and the first row of a group of the call's length, operation and kind
the second (`Trace.Ok.match_ext`).
-/

namespace ZkLeanVM.Vm

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air Finset

variable {T : Trace} {program : Program}

theorem bytecodeTuple_ds {j : ℕ} (hj : j < program.code.size) :
    (bytecodeTuple program.bytecode j).getD 15 0 = EF.ofBase (natToF 2) := by
  rw [bytecodeTuple_program program hj]
  rfl

/-- **A call is answered.** -/
theorem Trace.Ok.matched (h : T.Ok program.bytecode) (hsize : program.code.size = 2 ^ T.lb)
    (L : Legit T program) {r : ℕ} (hr : r < 2 ^ T.he) (hpre : Exec.flagPre (T.eRow r) = 1)
    (h1 : (T.eRow r).getD 19 0 ≠ 1) (h2 : (T.eRow r).getD 19 0 ≠ EF.ofBase (natToF 2)) :
    (∃ r' < 2 ^ T.hx, Ext.pushT (T.xRow r') = Exec.pushT (T.eRow r) ∧ Ext.mult (T.xRow r') ≠ 0)
      ∨ (∃ r' < 2 ^ T.hp, Pos.pushT (T.pRow r') = Exec.pushT (T.eRow r)
        ∧ (T.pRow r').getD 0 0 = 1) := by
  classical
  by_contra hno
  have hnoX : ∀ r' < 2 ^ T.hx, Ext.pushT (T.xRow r') = Exec.pushT (T.eRow r) →
      Ext.mult (T.xRow r') = 0 := fun r' hr' he => by
    by_contra hm
    exact hno (Or.inl ⟨r', hr', he, hm⟩)
  have hnoP : ∀ r' < 2 ^ T.hp, Pos.pushT (T.pRow r') = Exec.pushT (T.eRow r) →
      (T.pRow r').getD 0 0 = 0 := fun r' hr' he => by
    rcases mul_eq_zero.mp (h.posAir hr').mult_bool with h0 | h1'
    · exact h0
    · exact absurd (Or.inr ⟨r', hr', he, by linear_combination -h1'⟩) hno
  have key := h.count (fun t => t = Exec.pushT (T.eRow r))
    (fun row _ hX => h1 (congrArg (·.getD 15 0) hX).symm)
    (fun row hrow hX => h2 ((congrArg (·.getD 15 0) hX).symm.trans
      (bytecodeTuple_ds (hsize ▸ hrow))))
    (fun r' hr' _ => by
      obtain ⟨j, hj, I⟩ := L.instr r' hr'
      exact flagPre_legit I rfl)
    hnoX (fun r' hr' hX => Or.inl (hnoP r' hr' hX))
  exact (key.1 r hr).1 ⟨rfl, hpre⟩

/-! ## A Poseidon call -/

/-- A Poseidon call's domain separator, as a natural number. -/
def poseidonAuxNat (halfOutput : Bool) (offset : Option F) (permute : Bool) : ℕ :=
  3 + 2 * (if permute then 1 else 0)
    + 4 * (if (!halfOutput && !permute) || (halfOutput && permute) then 1 else 0)
    + 8 * (if offset.isSome then 1 else 0) + 16 * (offset.getD 0).val

theorem ofBase_val (a : F) : EF.ofBase a = (a.val : EF) := by
  have : natToF a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  rw [← ofBase_natToF, this]

theorem ofBase_poseidonAux (half : Bool) (off : Option F) (perm : Bool) :
    EF.ofBase (poseidonAux half off perm) = (poseidonAuxNat half off perm : EF) := by
  have h16 : EF.ofBase (16 : F) = 16 := by
    show EF.ofBase (natToF 16) = 16
    rw [ofBase_natToF]
    norm_num
  rw [poseidonAux, ofBase_add, ofBase_mul, ofBase_natToF, ofBase_val (off.getD 0), h16,
    poseidonAuxNat]
  cases half <;> cases perm <;> cases off <;> simp

/-- **A Poseidon call is answered by a Poseidon row** with the call's flags and offset, all of
whose lookups are of cells of the memory. -/
theorem Trace.Ok.match_poseidon (h : T.Ok program.bytecode)
    (hsize : program.code.size = 2 ^ T.lb) (L : Legit T program) {r : ℕ} (hr : r < 2 ^ T.he)
    {half : Bool} {off : Option F} {perm : Bool}
    (haux : (T.eRow r).getD 19 0 = EF.ofBase (poseidonAux half off perm))
    (hwf : (off.getD 0).val < 2 ^ 26) (hpre : Exec.flagPre (T.eRow r) = 1) :
    ∃ r' < 2 ^ T.hp, Pos.pushT (T.pRow r') = Exec.pushT (T.eRow r)
      ∧ (T.pRow r').getD 9 0 = ((if perm then 1 else 0 : ℕ) : EF)
      ∧ (T.pRow r').getD 4 0
        = ((if (!half && !perm) || (half && perm) then 1 else 0 : ℕ) : EF)
      ∧ (T.pRow r').getD 5 0 = ((if off.isSome then 1 else 0 : ℕ) : EF)
      ∧ (off.isSome → (T.pRow r').getD 6 0 = EF.ofBase (off.getD 0))
      ∧ ∀ t ∈ Pos.looks (T.pRow r'), ∃ row < 2 ^ T.logMemory, t = T.memTup row := by
  have hP : P = 2130706433 := rfl
  have hlog : (2 : ℕ) ^ T.logMemory ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) h.logMemory_le
  rw [ofBase_poseidonAux] at haux
  -- the separator's bits
  obtain ⟨bp, bo, bs, v, hbp, hbo, hbs, hv, hN, ebp, ebo, ebs, ev⟩ :
      ∃ bp bo bs v : ℕ, bp ≤ 1 ∧ bo ≤ 1 ∧ bs ≤ 1 ∧ v < 2 ^ 26
        ∧ poseidonAuxNat half off perm = 3 + 2 * bp + 4 * bo + 8 * bs + 16 * v
        ∧ bp = (if perm then 1 else 0) ∧ bo = (if (!half && !perm) || (half && perm) then 1 else 0)
        ∧ bs = (if off.isSome then 1 else 0) ∧ v = (off.getD 0).val :=
    ⟨_, _, _, _, by split_ifs <;> norm_num, by split_ifs <;> norm_num,
      by split_ifs <;> norm_num, hwf, rfl, rfl, rfl, rfl, rfl⟩
  rw [hN] at haux
  have h1 : (T.eRow r).getD 19 0 ≠ 1 := by
    rw [haux]
    intro heq
    have := natCast_inj (b := 1) (by rw [heq, Nat.cast_one]) (by omega) (by omega)
    omega
  have h2 : (T.eRow r).getD 19 0 ≠ EF.ofBase (natToF 2) := by
    rw [haux, ofBase_natToF]
    intro heq
    have := natCast_inj heq (by omega) (by omega)
    omega
  rcases h.matched hsize L hr hpre h1 h2 with ⟨r', hr', heq, -⟩ | ⟨r', hr', heq, hmult⟩
  · -- an extension-operation row's separator is a multiple of 4
    exfalso
    obtain ⟨b, a, d, e, Ln, hb, ha, hd, he, hL1, hL2, -, -, -, -, -, hds⟩ := h.ext_ds hr'
    have hds' : Ext.aux2 (T.xRow r') = (T.eRow r).getD 19 0 := congrArg (·.getD 15 0) heq
    rw [hds, haux] at hds'
    have := natCast_inj hds' (by omega) (by omega)
    omega
  · have hds : Pos.ds (T.pRow r') = (T.eRow r).getD 19 0 := congrArg (·.getD 15 0) heq
    rw [haux] at hds
    have hne : Pos.ds (T.pRow r') ≠ 1 := by
      rw [hds]
      intro h'
      have := natCast_inj (b := 1) (by rw [h', Nat.cast_one]) (by omega) (by omega)
      omega
    have hreg := L.pos_mem r' hr' hne
    refine ⟨r', hr', heq, ?_⟩
    have A := h.posAir hr'
    obtain ⟨p, o, l, hp, ho, hl, ep, eo, el, e⟩ := Pos.ds_nat A
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
    · rw [e, Nat.cast_zero, zero_mul, zero_mul, add_zero] at hds
      have hnat := natCast_inj hds (by omega) (by omega)
      have h3 : p = bp := by omega
      have h4 : o = bo := by omega
      have h5 : bs = 0 := by omega
      refine ⟨by rw [ep, h3, ebp], by rw [eo, h4, ebo], by rw [el, ← ebs, h5], ?_, hreg⟩
      intro hsome
      rw [ebs, ite_eq_left hsome] at h5
      omega
    · obtain ⟨row, hrow, htup⟩ := hreg _ (Pos.first_mem _)
      have h7 : (T.pRow r').getD 7 0 = (row : EF) := by
        rw [← ofBase_natToF]
        exact (memT_inj htup).1
      have h6 : (T.pRow r').getD 6 0 = (row : EF) := by
        have := A.left_lo
        rw [el, Nat.cast_one, one_mul] at this
        rw [← h7]
        linear_combination this
      rw [e, h6] at hds
      have h' : ((3 + 2 * p + 4 * o + 8 * 1 + 16 * row : ℕ) : EF)
          = ((3 + 2 * bp + 4 * bo + 8 * bs + 16 * v : ℕ) : EF) := by
        rw [← hds]
        push_cast
        ring
      have hnat := natCast_inj h' (by omega) (by omega)
      have h3 : p = bp := by omega
      have h4 : o = bo := by omega
      have h5 : bs = 1 := by omega
      have h8 : row = v := by omega
      refine ⟨by rw [ep, h3, ebp], by rw [eo, h4, ebo], by rw [el, ← ebs, h5], ?_, hreg⟩
      intro _
      rw [h6, h8, ev, ofBase_val]

/-! ## An extension operation -/

theorem extAux_eq (size : ℕ) (op : ExtensionOp) (base : Bool) :
    extAux size op base = 4 * (if base then 1 else 0) + 8 * (if op = .add then 1 else 0)
      + 16 * (if op = .dotProduct then 1 else 0) + 32 * (if op = .eq then 1 else 0)
      + 64 * size := by
  cases op <;> cases base <;> simp [extAux]

/-- **An extension operation is answered by a group's first row**, of the call's length, kind and
operation. -/
theorem Trace.Ok.match_ext (h : T.Ok program.bytecode)
    (hsize : program.code.size = 2 ^ T.lb) (L : Legit T program) {r : ℕ} (hr : r < 2 ^ T.he)
    {size : ℕ} {op : ExtensionOp} {base : Bool}
    (haux : (T.eRow r).getD 19 0 = EF.ofBase (natToF (extAux size op base)))
    (hwf : size < 2 ^ 24) (hpre : Exec.flagPre (T.eRow r) = 1) :
    ∃ r' < 2 ^ T.hx, Ext.pushT (T.xRow r') = Exec.pushT (T.eRow r)
      ∧ (T.xRow r').getD 1 0 = 1
      ∧ (T.xRow r').getD 0 0 = ((if base then 1 else 0 : ℕ) : EF)
      ∧ (T.xRow r').getD 3 0 = ((if op = .add then 1 else 0 : ℕ) : EF)
      ∧ (T.xRow r').getD 4 0 = ((if op = .dotProduct then 1 else 0 : ℕ) : EF)
      ∧ (T.xRow r').getD 5 0 = ((if op = .eq then 1 else 0 : ℕ) : EF)
      ∧ (T.xRow r').getD 2 0 = (size : EF) := by
  have hP : P = 2130706433 := rfl
  have hlog : (2 : ℕ) ^ T.logMemory ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) h.logMemory_le
  rw [ofBase_natToF, extAux_eq] at haux
  obtain ⟨bb, ba, bd, be, hbb, hba, hbd, hbe, hone, ebb, eba, ebd, ebe⟩ :
      ∃ bb ba bd be : ℕ, bb ≤ 1 ∧ ba ≤ 1 ∧ bd ≤ 1 ∧ be ≤ 1 ∧ ba + bd + be = 1
        ∧ bb = (if base then 1 else 0) ∧ ba = (if op = .add then 1 else 0)
        ∧ bd = (if op = .dotProduct then 1 else 0) ∧ be = (if op = .eq then 1 else 0) :=
    ⟨_, _, _, _, by split_ifs <;> norm_num, by split_ifs <;> norm_num,
      by split_ifs <;> norm_num, by split_ifs <;> norm_num, by cases op <;> simp,
      rfl, rfl, rfl, rfl⟩
  rw [← ebb, ← eba, ← ebd, ← ebe] at haux ⊢
  have h1 : (T.eRow r).getD 19 0 ≠ 1 := by
    rw [haux]
    intro heq
    have := natCast_inj (b := 1) (by rw [heq, Nat.cast_one]) (by omega) (by omega)
    omega
  have h2 : (T.eRow r).getD 19 0 ≠ EF.ofBase (natToF 2) := by
    rw [haux, ofBase_natToF]
    intro heq
    have := natCast_inj heq (by omega) (by omega)
    omega
  rcases h.matched hsize L hr hpre h1 h2 with ⟨r', hr', heq, hmult⟩ | ⟨r', hr', heq, hmult⟩
  · obtain ⟨b, a, d, e, Ln, hb, ha, hd, he, hL1, hL2, eb, ea, ed, ee, eL, hds⟩ := h.ext_ds hr'
    have hds' : Ext.aux2 (T.xRow r') = (T.eRow r).getD 19 0 := congrArg (·.getD 15 0) heq
    rw [hds, haux] at hds'
    have hnat := natCast_inj hds' (by omega) (by omega)
    have hstart : (T.xRow r').getD 1 0 = 1 := by
      rcases mul_eq_zero.mp (h.extAir hr').start_bool with h0 | h1'
      · exact absurd (by rw [Ext.mult, h0, zero_mul]) hmult
      · linear_combination -h1'
    have hb' : b = bb := by omega
    have ha' : a = ba := by omega
    have hd' : d = bd := by omega
    have he' : e = be := by omega
    have hL' : Ln = size := by omega
    exact ⟨r', hr', heq, hstart, by rw [eb, hb'], by rw [ea, ha'], by rw [ed, hd'],
      by rw [ee, he'], by rw [eL, hL']⟩
  · -- a Poseidon row with an even separator reads at no address
    exfalso
    have hds : Pos.ds (T.pRow r') = (T.eRow r).getD 19 0 := congrArg (·.getD 15 0) heq
    rw [haux] at hds
    have hne : Pos.ds (T.pRow r') ≠ 1 := by
      rw [hds]
      intro h'
      have := natCast_inj (b := 1) (by rw [h', Nat.cast_one]) (by omega) (by omega)
      omega
    obtain ⟨row, hrow, htup⟩ := L.pos_mem r' hr' hne _ (Pos.first_mem _)
    have h7 : (T.pRow r').getD 7 0 = (row : EF) := by
      rw [← ofBase_natToF]
      exact (memT_inj htup).1
    exact Pos.ds_bad (h.posAir hr') (by omega) (Or.inl (by omega)) hds row (by omega) h7

end ZkLeanVM.Vm
