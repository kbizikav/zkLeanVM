module

public import ZkLeanVM.Vm.Columns

@[expose] public section

/-!
# No row is made up

From the bus's counts (`Trace.Ok.legit`): every execution row holds an instruction of the program
at its program counter, and every memory lookup of the execution and extension-operation tables is
of a cell of the memory, as is every one of a Poseidon row whose domain separator is not 1.

The counts are taken three times. A row whose `aux2` is not 0 looks up a tuple of the bytecode,
since nothing else on the bus has a tuple with separator 2 and a twelfth entry that is not 0. Then
the tuples with separator 1 that are no cell of the memory: only a Poseidon row answers one, and
it then looks one up itself, as its first address is no address. Last the tuples with separator
2 that are no instruction: a Poseidon row that answered one would look up a cell that is none.
-/

namespace ZkLeanVM.Vm

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air Finset

/-- A memory cell's tuple. -/
def Trace.memTup (T : Trace) (row : ℕ) : List EF :=
  memT (EF.ofBase (natToF row)) (EF.ofBase (T.mem row))

theorem memT_inj {a v a' v' : EF} (h : memT a v = memT a' v') : a = a' ∧ v = v' := by
  have h' : [a, v, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1 : EF)]
      = [a', v', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := h
  simp only [List.cons.injEq, and_true] at h'
  exact h'

theorem one_ne_two : (1 : EF) ≠ EF.ofBase (natToF 2) := by
  rw [ofBase_natToF]
  intro h
  exact absurd (natCast_inj (a := 1) (b := 2) (by simpa using h) (by decide) (by decide))
    (by decide)

theorem two_ne_zero_base : EF.ofBase (natToF 2) ≠ 0 := by
  rw [ofBase_natToF]
  exact fun h => absurd (natCast_eq_zero h (by decide)) (by decide)

theorem bool_nat {x : EF} (h : x * (1 - x) = 0) : ∃ b : ℕ, b ≤ 1 ∧ x = (b : EF) := by
  rcases mul_eq_zero.mp h with h0 | h1
  · exact ⟨0, by norm_num, by rw [h0, Nat.cast_zero]⟩
  · exact ⟨1, le_refl _, by rw [Nat.cast_one]; linear_combination -h1⟩

/-! ## The extension-operation table's domain separator -/

variable {T : Trace} {bytecode : List F}

/-- **The separator of an extension-operation row is a natural number**, from its flags and its
length. -/
theorem Trace.Ok.ext_ds (h : T.Ok bytecode) {r : ℕ} (hr : r < 2 ^ T.hx) :
    ∃ b a d e L : ℕ, b ≤ 1 ∧ a ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ 1 ≤ L ∧ L ≤ 2 ^ 22
      ∧ (T.xRow r).getD 0 0 = b ∧ (T.xRow r).getD 3 0 = a ∧ (T.xRow r).getD 4 0 = d
      ∧ (T.xRow r).getD 5 0 = e ∧ (T.xRow r).getD 2 0 = L
      ∧ Ext.aux2 (T.xRow r) = ((4 * b + 8 * a + 16 * d + 32 * e + 64 * L : ℕ) : EF) := by
  have A := h.extAir hr
  obtain ⟨b, hb, eb⟩ := bool_nat A.be_bool
  obtain ⟨a, ha, ea⟩ := bool_nat A.add_bool
  obtain ⟨d, hd, ed⟩ := bool_nat A.dot_bool
  obtain ⟨e, he, ee⟩ := bool_nat A.eq_bool
  obtain ⟨L, hL1, hL2, eL⟩ := h.ext_len' hr
  refine ⟨b, a, d, e, L, hb, ha, hd, he, hL1, hL2, eb, ea, ed, ee, eL, ?_⟩
  rw [Ext.aux2, eb, ea, ed, ee, eL]
  simp only [const_eq]
  push_cast
  ring

theorem Trace.Ok.ext_ds_ne (h : T.Ok bytecode) {r : ℕ} (hr : r < 2 ^ T.hx) {n : ℕ}
    (hn : n < 64) : Ext.aux2 (T.xRow r) ≠ (n : EF) := by
  obtain ⟨b, a, d, e, L, hb, ha, hd, he, hL1, hL2, -, -, -, -, -, hds⟩ := h.ext_ds hr
  rw [hds]
  intro heq
  have hP : P = 2130706433 := rfl
  have := natCast_inj heq (by omega) (by omega)
  omega

/-! ## The Poseidon table's first constraints -/

/-- The Poseidon table's constraints on its flags and its first address. -/
structure Pos.Air (f : List EF) : Prop where
  mult_bool : f.getD 0 0 * (1 - f.getD 0 0) = 0
  out4_bool : f.getD 3 0 * (1 - f.getD 3 0) = 0
  out8_bool : f.getD 4 0 * (1 - f.getD 4 0) = 0
  left_bool : f.getD 5 0 * (1 - f.getD 5 0) = 0
  perm_bool : f.getD 9 0 * (1 - f.getD 9 0) = 0
  perm_out4 : f.getD 9 0 * f.getD 3 0 = 0
  out8_out4 : f.getD 4 0 * f.getD 3 0 = 0
  some_out : (1 - f.getD 9 0) * (1 - f.getD 4 0) * (1 - f.getD 3 0) = 0
  left_lo : f.getD 5 0 * (f.getD 6 0 - f.getD 7 0) = 0
  hi_lo : (1 - f.getD 5 0) * (Pos.nuA f - f.getD 7 0) = 0

/-- The Poseidon table's first twelve constraints. -/
theorem pos_head (f n betaEq : List EF) :
    busColumns (f.getD 0 0) (Pos.ds f) [Pos.nuA f, f.getD 1 0, f.getD 2 0] betaEq
        ++ [f.getD 0 0, f.getD 3 0, f.getD 4 0, f.getD 5 0, f.getD 9 0].map (fun x => x * (1 - x))
        ++ [f.getD 9 0 * f.getD 3 0, f.getD 4 0 * f.getD 3 0,
          (1 - f.getD 9 0) * (1 - f.getD 4 0) * (1 - f.getD 3 0),
          f.getD 5 0 * (f.getD 6 0 - f.getD 7 0), (1 - f.getD 5 0) * (Pos.nuA f - f.getD 7 0)]
      <+: poseidonConstraints f n betaEq := by
  simp only [poseidonConstraints, Id.run, bind, pure, Pos.ds, Pos.nuA]
  exact prefix_forIn_single (prefix_append_right _ (prefix_forIn_fst (prefix_forIn_fst
    List.prefix_rfl fun r s => List.prefix_append _ _) fun r s => List.prefix_append _ _))
    fun r s => List.prefix_append _ _

theorem Pos.air_of {f n b : List EF}
    (h : ∀ k, 2 ≤ k → k < 96 → (poseidonConstraints f n b).getD k 0 = 0) : Pos.Air f := by
  obtain ⟨t, ht⟩ := pos_head f n b
  have g : ∀ k, 2 ≤ k → k < 12 → ((busColumns (f.getD 0 0) (Pos.ds f)
      [Pos.nuA f, f.getD 1 0, f.getD 2 0] b
        ++ [f.getD 0 0, f.getD 3 0, f.getD 4 0, f.getD 5 0, f.getD 9 0].map (fun x => x * (1 - x))
        ++ [f.getD 9 0 * f.getD 3 0, f.getD 4 0 * f.getD 3 0,
          (1 - f.getD 9 0) * (1 - f.getD 4 0) * (1 - f.getD 3 0),
          f.getD 5 0 * (f.getD 6 0 - f.getD 7 0),
          (1 - f.getD 5 0) * (Pos.nuA f - f.getD 7 0)]).getD k 0 = 0) := by
    intro k hk hk'
    have := h k hk (by omega)
    rwa [← ht, List.getD_append _ _ _ _ (by simpa [busColumns] using hk')] at this
  exact ⟨g 2 (by norm_num) (by norm_num), g 3 (by norm_num) (by norm_num),
    g 4 (by norm_num) (by norm_num), g 5 (by norm_num) (by norm_num),
    g 6 (by norm_num) (by norm_num), g 7 (by norm_num) (by norm_num),
    g 8 (by norm_num) (by norm_num), g 9 (by norm_num) (by norm_num),
    g 10 (by norm_num) (by norm_num), g 11 (by norm_num) (by norm_num)⟩

theorem Trace.Ok.posAir (h : T.Ok bytecode) {r : ℕ} (hr : r < 2 ^ T.hp) : Pos.Air (T.pRow r) := by
  obtain ⟨b, hb⟩ := h.pos_air r hr
  exact Pos.air_of hb

/-- The Poseidon row's separator, from its flags as natural numbers. -/
theorem Pos.ds_nat {f : List EF} (a : Pos.Air f) :
    ∃ p o l : ℕ, p ≤ 1 ∧ o ≤ 1 ∧ l ≤ 1 ∧ f.getD 9 0 = p ∧ f.getD 4 0 = o ∧ f.getD 5 0 = l
      ∧ Pos.ds f = ((3 + 2 * p + 4 * o + 8 * l : ℕ) : EF) + l * f.getD 6 0 * 16 := by
  obtain ⟨p, hp, ep⟩ := bool_nat a.perm_bool
  obtain ⟨o, ho, eo⟩ := bool_nat a.out8_bool
  obtain ⟨l, hl, el⟩ := bool_nat a.left_bool
  refine ⟨p, o, l, hp, ho, hl, ep, eo, el, ?_⟩
  rw [Pos.ds, ep, eo, el]
  simp only [const_eq]
  push_cast
  ring

/-- **A Poseidon row whose separator is a number that no call has reads at no address**: with a
separator below 3, or even, the left half is at an address given in the separator, and that
address is no cell's. -/
theorem Pos.ds_bad {f : List EF} (a : Pos.Air f) {d : ℕ} (hd : d < P)
    (hodd : d % 2 = 0 ∨ d < 3) (hds : Pos.ds f = (d : EF)) :
    ∀ row : ℕ, row < 2 ^ 26 → f.getD 7 0 ≠ (row : EF) := by
  obtain ⟨p, o, l, hp, ho, hl, -, -, el, e⟩ := Pos.ds_nat a
  have hP : P = 2130706433 := rfl
  rw [hP] at hd
  intro row hrow h7
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
  · rw [e, Nat.cast_zero, zero_mul, zero_mul, add_zero] at hds
    have := natCast_inj hds (by omega) (by omega)
    omega
  · have h6 : f.getD 6 0 = (row : EF) := by
      have := a.left_lo
      rw [el, Nat.cast_one, one_mul] at this
      rw [← h7]
      linear_combination this
    rw [e, h6] at hds
    have h' : ((3 + 2 * p + 4 * o + 8 * 1 + 16 * row : ℕ) : EF) = (d : EF) := by
      rw [← hds]
      push_cast
      ring
    have := natCast_inj h' (by omega) (by omega)
    omega

/-! ## Every row is an instruction's, every lookup a cell's -/

/-- What the counts give: the rows are the program's and the lookups the memory's. -/
structure Legit (T : Trace) (program : Program) : Prop where
  instr : ∀ r < 2 ^ T.he, ∃ j, ∃ hj : j < program.code.size,
    IsInstr (T.eRow r) program.code[j].columns j
  exec_mem : ∀ r < 2 ^ T.he, ∀ t ∈ Exec.looks (T.eRow r), t.getD 15 0 = 1 →
    ∃ row < 2 ^ T.logMemory, t = T.memTup row
  ext_mem : ∀ r < 2 ^ T.hx, ∀ t ∈ Ext.looks (T.xRow r), ∃ row < 2 ^ T.logMemory, t = T.memTup row
  pos_mem : ∀ r < 2 ^ T.hp, Pos.ds (T.pRow r) ≠ 1 →
    ∀ t ∈ Pos.looks (T.pRow r), ∃ row < 2 ^ T.logMemory, t = T.memTup row

theorem Ext.looks_ds {f t : List EF} (h : t ∈ Ext.looks f) : t.getD 15 0 = 1 := by
  simp only [Ext.looks, List.mem_append, List.mem_map] at h
  rcases h with (⟨k, -, rfl⟩ | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩ <;> rfl

theorem Pos.looks_ds {f t : List EF} (h : t ∈ Pos.looks f) : t.getD 15 0 = 1 := by
  simp only [Pos.looks, List.mem_append, List.mem_map] at h
  rcases h with ((⟨k, -, rfl⟩ | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩) | ⟨k, -, rfl⟩ <;> rfl

/-- The Poseidon row's lookup of the first cell of its left half. -/
theorem Pos.first_mem (f : List EF) : memT (f.getD 7 0) (f.getD 10 0) ∈ Pos.looks f := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨0, by simp, ?_⟩)))
  show memT (EF.ofBase (natToF 0) + f.getD 7 0) (f.getD 10 0) = _
  rw [ofBase_natToF, Nat.cast_zero, zero_add]

/-- **No row is made up.** -/
theorem Trace.Ok.legit {program : Program} (h : T.Ok program.bytecode)
    (hsize : program.code.size = 2 ^ T.lb) : Legit T program := by
  classical
  have hmemds : ∀ row, (T.memTup row).getD 15 0 = 1 := fun _ => rfl
  have hbcds : ∀ j < 2 ^ T.lb,
      (bytecodeTuple program.bytecode j).getD 15 0 = EF.ofBase (natToF 2) := fun j hj => by
    rw [bytecodeTuple_program program (hsize ▸ hj)]
    rfl
  -- a row with `aux2` not 0 looks up an instruction
  have L1 : ∀ r < 2 ^ T.he, (T.eRow r).getD 19 0 ≠ 0 →
      ∃ j < 2 ^ T.lb, Exec.bcT (T.eRow r) = bytecodeTuple program.bytecode j := by
    intro r hr h19
    by_contra hno
    push Not at hno
    have key := h.count (fun t => t.getD 15 0 = EF.ofBase (natToF 2) ∧ t.getD 11 0 ≠ 0
        ∧ ∀ j < 2 ^ T.lb, t ≠ bytecodeTuple program.bytecode j)
      (fun row _ hX => one_ne_two hX.1)
      (fun row hrow hX => hX.2.2 row hrow rfl)
      (fun r _ hX => absurd rfl hX.2.1)
      (fun r _ hX => absurd rfl hX.2.1)
      (fun r _ hX => absurd rfl hX.2.1)
    exact (key.1 r hr).2 (Exec.bcT (T.eRow r)) (by simp [Exec.looks]) ⟨rfl, h19, hno⟩
  have hpre : ∀ r < 2 ^ T.he,
      (∃ j < 2 ^ T.lb, Exec.bcT (T.eRow r) = bytecodeTuple program.bytecode j) →
      Exec.flagPre (T.eRow r) = 0 ∨ Exec.flagPre (T.eRow r) = 1 := by
    rintro r - ⟨j, hj, hjt⟩
    exact flagPre_legit (isInstr_of (hsize ▸ hj) hjt) rfl
  have hlog : (2 : ℕ) ^ T.logMemory ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) h.logMemory_le
  -- a Poseidon row with separator 1 or 2 has a lookup that is no cell
  have hfirst : ∀ r < 2 ^ T.hp, ∀ d : ℕ, d < 3 → Pos.ds (T.pRow r) = (d : EF) →
      ∀ row < 2 ^ T.logMemory, memT ((T.pRow r).getD 7 0) ((T.pRow r).getD 10 0)
        ≠ T.memTup row := by
    intro r hr d hd hds row hrow heq
    have h7 := (memT_inj heq).1
    rw [ofBase_natToF] at h7
    have hP : P = 2130706433 := rfl
    exact Pos.ds_bad (h.posAir hr) (by omega) (Or.inr hd) hds row (by omega) h7
  -- the tuples with separator 1 that are no cell
  have M := h.count (fun t => t.getD 15 0 = 1 ∧ ∀ row < 2 ^ T.logMemory, t ≠ T.memTup row)
    (fun row hrow hX => hX.2 row hrow rfl)
    (fun row hrow hX => one_ne_two ((hX.1.symm.trans (hbcds row hrow))))
    (fun r hr hX => hpre r hr (L1 r hr (by
      rw [show (T.eRow r).getD 19 0 = 1 from hX.1]
      exact one_ne_zero)))
    (fun r hr hX => absurd (show Ext.aux2 (T.xRow r) = ((1 : ℕ) : EF) by
      rw [Nat.cast_one]; exact hX.1) (h.ext_ds_ne hr (by norm_num)))
    (fun r hr hX => by
      rcases mul_eq_zero.mp (h.posAir hr).mult_bool with h0 | h1
      · exact Or.inl h0
      · refine Or.inr ⟨by linear_combination -h1, _, Pos.first_mem _, rfl, ?_⟩
        exact hfirst r hr 1 (by norm_num) (by rw [Nat.cast_one]; exact hX.1))
  -- the tuples with separator 2 that are no instruction
  have E := h.count (fun t => t.getD 15 0 = EF.ofBase (natToF 2)
      ∧ ∀ j < 2 ^ T.lb, t ≠ bytecodeTuple program.bytecode j)
    (fun row _ hX => one_ne_two hX.1)
    (fun row hrow hX => hX.2 row hrow rfl)
    (fun r hr hX => hpre r hr (L1 r hr (by
      rw [show (T.eRow r).getD 19 0 = EF.ofBase (natToF 2) from hX.1]
      exact two_ne_zero_base)))
    (fun r hr hX => absurd (show Ext.aux2 (T.xRow r) = ((2 : ℕ) : EF) by
      rw [← ofBase_natToF]; exact hX.1) (h.ext_ds_ne hr (by norm_num)))
    (fun r hr hX => by
      refine Or.inl ?_
      rcases mul_eq_zero.mp (h.posAir hr).mult_bool with h0 | h1
      · exact h0
      · exfalso
        have hds : Pos.ds (T.pRow r) = ((2 : ℕ) : EF) := by
          rw [← ofBase_natToF]; exact hX.1
        have hc := (M.2.2 r hr)
        split_ifs at hc with hcond
        · have h1ds : Pos.ds (T.pRow r) = 1 := hcond.1.1
          rw [h1ds, ← ofBase_natToF] at hds
          exact one_ne_two hds
        · exact absurd hc (Nat.ne_of_gt (List.countP_pos_iff.mpr ⟨_, Pos.first_mem _, by
            simpa using ⟨(rfl : (memT ((T.pRow r).getD 7 0) ((T.pRow r).getD 10 0)).getD 15 0
              = 1), hfirst r hr 2 (by norm_num) hds⟩⟩)))
  refine ⟨fun r hr => ?_, fun r hr t ht hds => ?_, fun r hr t ht => ?_, fun r hr hds t ht => ?_⟩
  · have hnot := (E.1 r hr).2 (Exec.bcT (T.eRow r)) (by simp [Exec.looks])
    have : ∃ j < 2 ^ T.lb, Exec.bcT (T.eRow r) = bytecodeTuple program.bytecode j := by
      by_contra hno
      push Not at hno
      exact hnot ⟨rfl, hno⟩
    obtain ⟨j, hj, hjt⟩ := this
    exact ⟨j, hsize ▸ hj, isInstr_of (hsize ▸ hj) hjt⟩
  · by_contra hno
    push Not at hno
    exact (M.1 r hr).2 t ht ⟨hds, hno⟩
  · by_contra hno
    push Not at hno
    exact M.2.1 r hr t ht ⟨Ext.looks_ds ht, hno⟩
  · by_contra hno
    push Not at hno
    have hc := M.2.2 r hr
    split_ifs at hc with hcond
    · exact hds hcond.1.1
    · exact absurd hc (Nat.ne_of_gt (List.countP_pos_iff.mpr
        ⟨t, ht, by simpa using ⟨Pos.looks_ds ht, hno⟩⟩))

end ZkLeanVM.Vm
