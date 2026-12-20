module

public import LeanVM.Vm.Match

@[expose] public section

/-!
# A Poseidon call

The row of a Poseidon call is a step of the VM (`poseidon_step`): the Poseidon row that answers
it reads the 16 input cells and the 16 cells at the result where the call says, and its
constraints make the cells at the result the permutation's, or the compression's.

That the table's constraints compute the permutation is the assumption `PoseidonAirComputes`: it
is a statement about the constraints alone, with no randomness in it.
-/

namespace LeanVM.Vm

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Logup

/-- **The Poseidon table's constraints compute `permute`.** On a row of base-field cells on which
they vanish, with `s` the permutation of the 16 input cells (10 to 25) and `v` what the row is to
output, `s` for a permutation (cell 9 is 1) and `s` plus the input for a compression: the first 4
output cells (from 94) are `v`'s; so are the first 8 unless the row outputs 4 (cell 3); and all 16
are `s`'s if it outputs neither 4 nor 8 (cell 4). -/
def PoseidonAirComputes (permute : List F → List F) : Prop :=
  ∀ (g : List F) (b : List EF),
    (∀ k, 2 ≤ k → k < 96 → (poseidonConstraints (castRow 110 g) [] b).getD k 0 = 0) →
    let input := (List.range 16).map fun i => g.getD (10 + i) 0
    let out := (List.range 16).map fun i => g.getD (94 + i) 0
    let s := permute input
    let v := if g.getD 9 0 = 1 then s else List.zipWith (· + ·) s input
    out.take 4 = v.take 4 ∧ (g.getD 3 0 = 0 → out.take 8 = v.take 8)
      ∧ (g.getD 3 0 = 0 → g.getD 4 0 = 0 → out = s.take 16)

/-! ## Reading a slice -/

theorem readSlice_of {m : Memory} {a : F} (v : ℕ → F) : ∀ n : ℕ,
    (∀ k < n, m.read (a + natToF k) = some (v k)) →
    m.readSlice a n = some ((List.range n).map v)
  | 0, _ => rfl
  | n + 1, h => by
    rw [Memory.readSlice, readSlice_of v n (fun k hk => h k (by omega)), h n (by omega)]
    simp [List.range_succ]

/-- The cells a table's lookups read from `base`, as a slice. -/
theorem slice_of_reads {m : Memory} {base : F} {x : EF} (hx : x = EF.ofBase base) (g : List F)
    (start n : ℕ) (vals : ℕ → EF) (hvals : ∀ k < n, vals k = EF.ofBase (g.getD (start + k) 0))
    (hr : ∀ k < n, Reads m (EF.ofBase (natToF k) + x) (vals k)) :
    m.readSlice base n = some ((List.range n).map fun k => g.getD (start + k) 0) := by
  refine readSlice_of _ n fun k hk => ?_
  obtain ⟨a, v, ha, hv, hrd⟩ := hr k hk
  have ha' : a = base + natToF k := of_cast (by rw [ofBase_add, ← ha, hx]; ring)
  have hv' : v = g.getD (start + k) 0 := of_cast (hv.symm.trans (hvals k hk))
  rw [← ha', ← hv']
  exact hrd

/-! ## The Poseidon row's lookups -/

theorem Pos.mem_lo (f : List EF) {k : ℕ} (hk : k < 4) :
    memT (EF.ofBase (natToF k) + f.getD 7 0) (f.getD (10 + k) 0) ∈ Pos.looks f :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))

theorem Pos.mem_hi (f : List EF) {k : ℕ} (hk : k < 4) :
    memT (EF.ofBase (natToF k) + f.getD 8 0) (f.getD (14 + k) 0) ∈ Pos.looks f :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))

theorem Pos.mem_right (f : List EF) {k : ℕ} (hk : k < 8) :
    memT (EF.ofBase (natToF k) + f.getD 1 0) (f.getD (18 + k) 0) ∈ Pos.looks f :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem Pos.mem_out (f : List EF) {k : ℕ} (hk : k < 16) :
    memT (EF.ofBase (natToF k) + f.getD 2 0) (f.getD (94 + k) 0) ∈ Pos.looks f :=
  List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

/-! ## The step -/

/-- Where a Poseidon call's left half starts: at the offset the call gives, or at its first
argument. -/
def leftLo (off : Option F) (a : F) : F :=
  match off with
  | some o => o
  | none => a

/-- Where the left half's last four cells are: at the first argument, or four after it. -/
def leftHi (off : Option F) (a : F) : F :=
  match off with
  | some _ => a
  | none => a + 4

/-- A Poseidon call's step, from what it reads. -/
theorem step_poseidon_eq (permute : List F → List F) (m : Memory) (reg : Registers)
    (args : PrecompileArgs) (res : MemOrFpOrConstant) (half : Bool) (off : Option F) (perm : Bool)
    {va vb vc : F} {inLo inHi inRight out : List F}
    (hv : args.value m reg.fp = some (va, vb)) (hvc : res.value m reg.fp = some vc)
    (hLo : m.readSlice (leftLo off va) 4 = some inLo)
    (hHi : m.readSlice (leftHi off va) 4 = some inHi)
    (hRight : m.readSlice vb 8 = some inRight) (hOut : m.readSlice vc 16 = some out)
    (hok : (if perm then prefixEq (if half then 8 else 16) out (permute (inLo ++ inHi ++ inRight))
      else prefixEq (if half then 4 else 8) out
        (List.zipWith (· + ·) (permute (inLo ++ inHi ++ inRight)) (inLo ++ inHi ++ inRight)))
      = true) :
    step permute m reg (.poseidon16 args res half off perm)
      = some { reg with pc := reg.pc + 1 } := by
  cases off <;> simp_all [step, leftLo, leftHi]

variable {T : Trace} {program : Program}

/-- **A Poseidon call's row is a step.** -/
theorem poseidon_step {permute : List F → List F} (hpos : PoseidonAirComputes permute)
    (h : T.Ok program.bytecode) (hsize : program.code.size = 2 ^ T.lb) (L : Legit T program)
    {r : ℕ} (hr : r < 2 ^ T.he) {args : PrecompileArgs} {res : MemOrFpOrConstant} {half : Bool}
    {off : Option F} {perm : Bool} {n : List EF} {j : ℕ} {reg reg' : Registers}
    (hrow : RowOk T.memory (T.eRow r) n (Instruction.poseidon16 args res half off perm).columns j
      reg reg')
    (hwf : (off.getD 0).val < 2 ^ 26) :
    step permute T.memory reg (.poseidon16 args res half off perm) = some reg' := by
  rw [columns_poseidon] at hrow
  obtain ⟨va, vb, vc, hv, hvc, ea, eb, ec, hpre, hreg'⟩ :=
    hrow.pre (args := args) (c' := res) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨r', hr', heq, e9, e4, e5, e6, hlook⟩ :=
    h.match_poseidon hsize L hr hrow.instr.aux2 hwf hpre
  have A := h.posAir hr'
  obtain ⟨b, hair⟩ := h.pos_air r' hr'
  -- the row's cells
  have cell : ∀ i < 110, (T.pRow r').getD i 0 = EF.ofBase ((T.pos r').getD i 0) :=
    fun i hi => getD_castRow _ hi
  have rd : ∀ addr val, memT addr val ∈ Pos.looks (T.pRow r') → Reads T.memory addr val :=
    fun addr val hmem => reads_of h.logMemory_le (hlook _ hmem)
  -- the arguments
  have hA : Pos.nuA (T.pRow r') = EF.ofBase va :=
    (show Pos.nuA (T.pRow r') = Exec.nuA (T.eRow r) from congrArg (·.getD 0 0) heq).trans ea
  have hB : (T.pRow r').getD 1 0 = EF.ofBase vb :=
    (show (T.pRow r').getD 1 0 = Exec.nuB (T.eRow r) from congrArg (·.getD 1 0) heq).trans eb
  have hC : (T.pRow r').getD 2 0 = EF.ofBase vc :=
    (show (T.pRow r').getD 2 0 = Exec.nuC (T.eRow r) from congrArg (·.getD 2 0) heq).trans ec
  have h4 : EF.ofBase (4 : F) = const 4 := rfl
  -- where the left half is
  obtain ⟨lo, hi, h7, h8, hlo, hhi⟩ : ∃ lo hi : F, (T.pRow r').getD 7 0 = EF.ofBase lo
      ∧ (T.pRow r').getD 8 0 = EF.ofBase hi
      ∧ leftLo off va = lo ∧ leftHi off va = hi := by
    cases off with
    | some o =>
      have e5' : (T.pRow r').getD 5 0 = 1 := by simpa using e5
      have e6' : (T.pRow r').getD 6 0 = EF.ofBase o := e6 rfl
      have e7 := A.left_lo
      rw [e5', one_mul, e6'] at e7
      have e8 := hA
      rw [Pos.nuA, e5'] at e8
      exact ⟨o, va, by linear_combination -e7, by linear_combination e8, rfl, rfl⟩
    | none =>
      have e5' : (T.pRow r').getD 5 0 = 0 := by simpa using e5
      have e7 := A.hi_lo
      rw [e5', sub_zero, one_mul, hA] at e7
      have e8 := hA
      rw [Pos.nuA, e5'] at e8
      exact ⟨va, va + 4, by linear_combination -e7,
        by rw [ofBase_add, h4]; linear_combination e8, rfl, rfl⟩
  -- what is read
  have hLo := slice_of_reads h7 (T.pos r') 10 4 (fun k => (T.pRow r').getD (10 + k) 0)
    (fun k hk => cell _ (by omega)) fun k hk => rd _ _ (Pos.mem_lo _ hk)
  have hHi := slice_of_reads h8 (T.pos r') 14 4 (fun k => (T.pRow r').getD (14 + k) 0)
    (fun k hk => cell _ (by omega)) fun k hk => rd _ _ (Pos.mem_hi _ hk)
  have hRight := slice_of_reads hB (T.pos r') 18 8 (fun k => (T.pRow r').getD (18 + k) 0)
    (fun k hk => cell _ (by omega)) fun k hk => rd _ _ (Pos.mem_right _ hk)
  have hOut := slice_of_reads hC (T.pos r') 94 16 (fun k => (T.pRow r').getD (94 + k) 0)
    (fun k hk => cell _ (by omega)) fun k hk => rd _ _ (Pos.mem_out _ hk)
  rw [← hlo] at hLo
  rw [← hhi] at hHi
  rw [hreg']
  refine step_poseidon_eq permute T.memory reg args res half off perm hv hvc hLo hHi hRight hOut ?_
  -- the output
  obtain ⟨H1, H2, H3⟩ := hpos (T.pos r') b hair
  have hin : ((List.range 4).map fun k => (T.pos r').getD (10 + k) 0)
      ++ ((List.range 4).map fun k => (T.pos r').getD (14 + k) 0)
      ++ ((List.range 8).map fun k => (T.pos r').getD (18 + k) 0)
      = (List.range 16).map fun i => (T.pos r').getD (10 + i) 0 := rfl
  rw [hin]
  have c9 := cell 9 (by norm_num)
  have c4 := cell 4 (by norm_num)
  have c3 := cell 3 (by norm_num)
  have h10 : (0 : F) ≠ 1 := by decide
  cases perm with
  | true =>
    have g9 : (T.pos r').getD 9 0 = 1 := of_cast (by rw [← c9, e9]; simp)
    have g3 : (T.pos r').getD 3 0 = 0 := by
      have := A.perm_out4
      rw [c9, g9, ofBase_one', one_mul, c3] at this
      exact of_cast this
    rw [ite_eq_left g9] at H2
    cases half with
    | true => exact beq_iff_eq.mpr (H2 g3)
    | false =>
      have g4 : (T.pos r').getD 4 0 = 0 := of_cast (by rw [← c4, e4]; simp)
      have := H3 g3 g4
      exact beq_iff_eq.mpr (by rw [this, List.take_take]; rfl)
  | false =>
    have g9 : (T.pos r').getD 9 0 ≠ 1 := by
      have : (T.pos r').getD 9 0 = 0 := of_cast (by rw [← c9, e9]; simp)
      rw [this]
      exact h10
    rw [ite_eq_right g9] at H1 H2
    cases half with
    | true => exact beq_iff_eq.mpr H1
    | false =>
      have g4 : (T.pos r').getD 4 0 = 1 := of_cast (by rw [← c4, e4]; simp)
      have g3 : (T.pos r').getD 3 0 = 0 := by
        have := A.out8_out4
        rw [c4, g4, ofBase_one', one_mul, c3] at this
        exact of_cast this
      exact beq_iff_eq.mpr (H2 g3)

end LeanVM.Vm
