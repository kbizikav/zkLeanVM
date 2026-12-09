module

public import ZkLeanVM.Vm.Valid
public import ZkLeanVM.Vm.PoseidonComputes
public import ZkLeanVM.Stacked

@[expose] public section

/-!
# From the argument to a valid execution

A witness whose cells are of the base field holds a trace (`traceOf`), and what the argument
gives of the witness, every constraint vanishing on every row and the bus balanced, the trace is
of (`traceOf_ok`). For the witness read from the stacked polynomial, whose cells are of the base
field, the program has a valid execution (`stacked_valid`).

That the polynomial is over the base field is a hypothesis here: the opening gives it, the
codeword's leaves being of the base field.
-/

namespace ZkLeanVM.Vm

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air

/-- An extension element that is of the base field. -/
def IsBase (x : EF) : Prop := x = EF.ofBase x.c0

theorem isBase_zero : IsBase 0 := rfl

/-- The trace a witness holds: each cell's base-field coordinate. -/
def traceOf (W : Witness) (logMemory lb he hx hp : ℕ) : Trace where
  logMemory := logMemory
  lb := lb
  he := he
  hx := hx
  hp := hp
  mem := fun row => (W.memory.getD row 0).c0
  exec := fun r => (flatRow (W.table "execution") executionTable r).map (·.c0)
  ext := fun r => (flatRow (W.table "extension") extensionTable r).map (·.c0)
  pos := fun r => (flatRow (W.table "poseidon") poseidonTable r).map (·.c0)

theorem flat_c0 (w : TableWitness) (t : Table) (r : ℕ) {i : ℕ} (hi : i < t.nColumns) :
    ((flatRow w t r).map (·.c0)).getD i 0 = ((w.cols i).getD r 0).c0 := by
  simp [flatRow, List.getD, hi]

theorem castRow_flat {w : TableWitness} {t : Table} {n r : ℕ} (hn : t.nColumns = n)
    (hb : ∀ i, IsBase ((w.cols i).getD r 0)) :
    castRow n ((flatRow w t r).map (·.c0)) = flatRow w t r := by
  subst hn
  refine List.map_congr_left fun i hi => ?_
  rw [flat_c0 w t r (List.mem_range.mp hi)]
  exact (hb i).symm

theorem castRow_next {w : TableWitness} {t : Table} {m r ρ : ℕ} (hm : t.nShift = m)
    (hmn : m ≤ t.nColumns) (hb : ∀ i, IsBase ((w.cols i).getD ρ 0))
    (hnext : ∀ i, (w.next i).getD r 0 = (w.cols i).getD ρ 0) :
    castRow m ((flatRow w t ρ).map (·.c0)) = nextRow w t r := by
  subst hm
  refine List.map_congr_left fun i hi => ?_
  rw [flat_c0 w t ρ (by have := List.mem_range.mp hi; omega), hnext i]
  exact (hb i).symm

/-- The witness's cells are of the base field, and a next-row column is the column a row on. -/
structure WitnessBase (W : Witness) (he hx hp : ℕ) : Prop where
  mem : ∀ row, IsBase (W.memory.getD row 0)
  cols : ∀ x ∈ wh3 he hx hp, ∀ i r, IsBase (((W.table x.1.name).cols i).getD r 0)
  next : ∀ x ∈ wh3 he hx hp, ∀ i, ∀ r < 2 ^ x.2,
    ((W.table x.1.name).next i).getD r 0 = ((W.table x.1.name).cols i).getD (nx x.2 r) 0

variable {W : Witness} {beta : List EF} {bytecode : List F} {logMemory lb he hx hp : ℕ}

/-- **The trace of a witness the argument accepts.** -/
theorem traceOf_ok (hB : WitnessBase W he hx hp) (hlog : logMemory ≤ 26)
    (hbus : BusOk W beta bytecode logMemory lb he hx hp)
    (hair : ∀ x ∈ wh3 he hx hp, ∀ k, 2 ≤ k → k < x.1.nConstraints → ∀ r < 2 ^ x.2,
      (rowVals (evalEq beta) (W.table x.1.name) x.1 r).getD k 0 = 0) :
    (traceOf W logMemory lb he hx hp).Ok bytecode := by
  have me : (executionTable, he) ∈ wh3 he hx hp := by simp [wh3]
  have mx : (extensionTable, hx) ∈ wh3 he hx hp := by simp [wh3]
  have mp : (poseidonTable, hp) ∈ wh3 he hx hp := by simp [wh3]
  have e0 : (fun row => EF.ofBase ((traceOf W logMemory lb he hx hp).mem row))
      = fun row => W.memory.getD row 0 := funext fun row => (hB.mem row).symm
  have e1 : (traceOf W logMemory lb he hx hp).eRow
      = fun r => flatRow (W.table "execution") executionTable r :=
    funext fun r => castRow_flat rfl fun i => hB.cols _ me i r
  have e2 : (traceOf W logMemory lb he hx hp).xRow
      = fun r => flatRow (W.table "extension") extensionTable r :=
    funext fun r => castRow_flat rfl fun i => hB.cols _ mx i r
  have e3 : (traceOf W logMemory lb he hx hp).pRow
      = fun r => flatRow (W.table "poseidon") poseidonTable r :=
    funext fun r => castRow_flat rfl fun i => hB.cols _ mp i r
  refine ⟨hlog, hbus.hx_le, ?_, fun r hr => ⟨evalEq beta, fun k hk hk' => ?_⟩,
    fun r hr => ⟨evalEq beta, fun k hk hk' => ?_⟩, fun r hr => ⟨evalEq beta, fun k hk hk' => ?_⟩⟩
  · rw [e0, e1, e2, e3]
    exact hbus.count
  · have n1 : (traceOf W logMemory lb he hx hp).eNext r
        = nextRow (W.table "execution") executionTable r :=
      castRow_next rfl (by decide) (fun i => hB.cols _ me i _) fun i => hB.next _ me i r hr
    have h' : (rowVals (evalEq beta) (W.table "execution") executionTable r).getD k 0 = 0 :=
      hair _ me k hk hk' r hr
    rw [rowVals_eq, show executionTable.constraints = executionConstraints from rfl] at h'
    rw [e1, n1]
    exact h'
  · have n1 : (traceOf W logMemory lb he hx hp).xNext r
        = nextRow (W.table "extension") extensionTable r :=
      castRow_next rfl (by decide) (fun i => hB.cols _ mx i _) fun i => hB.next _ mx i r hr
    have h' : (rowVals (evalEq beta) (W.table "extension") extensionTable r).getD k 0 = 0 :=
      hair _ mx k hk hk' r hr
    rw [rowVals_eq, show extensionTable.constraints = extensionConstraints from rfl] at h'
    rw [e2, n1]
    exact h'
  · have h' : (rowVals (evalEq beta) (W.table "poseidon") poseidonTable r).getD k 0 = 0 :=
      hair _ mp k hk hk' r hr
    rw [rowVals_eq, show poseidonTable.constraints = poseidonConstraints from rfl,
      show nextRow (W.table "poseidon") poseidonTable r = [] from rfl] at h'
    rw [e3]
    exact h'

/-! ## The witness read from the stacked polynomial -/

theorem blockAt_getD (Pol : List EF) (k sel r : ℕ) :
    (blockAt Pol k sel).getD r 0 = if r < 2 ^ k then Pol.getD (sel * 2 ^ k + r) 0 else 0 := by
  unfold blockAt
  by_cases h : r < 2 ^ k <;> simp [List.getD, h]

theorem nextBlock_getD (Pol : List EF) (k sel : ℕ) {r : ℕ} (hr : r < 2 ^ k) :
    (nextBlock Pol k sel).getD r 0 = (blockAt Pol k sel).getD (nx k r) 0 := by
  have hm : min (r + 1) (2 ^ k - 1) = nx k r := by
    unfold nx
    split_ifs <;> omega
  have hn := nx_lt hr
  simp [nextBlock, blockAt, List.getD, hr, hn, hm]

theorem isBase_blockAt {Pol : List EF} (hP : ∀ i, IsBase (Pol.getD i 0)) (k sel r : ℕ) :
    IsBase ((blockAt Pol k sel).getD r 0) := by
  rw [blockAt_getD]
  split_ifs
  · exact hP _
  · exact isBase_zero

theorem wh3_nodup (he hx hp : ℕ) : ((wh3 he hx hp).map (·.1.name)).Nodup := tables_nodup

/-- **The witness read from a polynomial over the base field is of the base field.** -/
theorem stacked_base {Pol : List EF} (hP : ∀ i, IsBase (Pol.getD i 0)) (gamma : EF)
    (betaEq : List EF) (logMemory lb he hx hp : ℕ) :
    WitnessBase (stackedWitness Pol gamma betaEq logMemory lb (wh3 he hx hp)) he hx hp where
  mem := fun row => isBase_blockAt hP _ _ _
  cols := fun x hx' i r => by
    rw [stackedWitness_table Pol gamma betaEq logMemory lb (wh3_nodup he hx hp) hx']
    exact isBase_blockAt hP _ _ _
  next := fun x hx' i r hr => by
    rw [stackedWitness_table Pol gamma betaEq logMemory lb (wh3_nodup he hx hp) hx']
    exact nextBlock_getD Pol _ _ hr

/-! ## The columns' offsets -/

/-- The layout's pass over the tables, tallest first: each offset is a multiple of its table's
height. -/
theorem foldl_layout_dvd : ∀ (l : List (Table × ℕ)) (s : List (String × ℕ) × ℕ),
    l.Pairwise (fun a b => b.2 ≤ a.2) → (∀ y ∈ l, 2 ^ y.2 ∣ s.2) →
    ∀ e ∈ (l.foldl (fun (s : List (String × ℕ) × ℕ) x =>
        (s.1 ++ [(x.1.name, s.2)], s.2 + x.1.nColumns * 2 ^ x.2)) s).1,
      e ∈ s.1 ∨ ∃ x ∈ l, x.1.name = e.1 ∧ 2 ^ x.2 ∣ e.2
  | [], _, _, _ => fun _ he => Or.inl he
  | x :: l, s, hp, hd => by
    intro e he
    rw [List.foldl_cons] at he
    obtain ⟨hx, hp'⟩ := List.pairwise_cons.mp hp
    have hd' : ∀ y ∈ l, 2 ^ y.2 ∣ s.2 + x.1.nColumns * 2 ^ x.2 := fun y hy =>
      Nat.dvd_add (hd y (List.mem_cons_of_mem _ hy))
        (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (hx y hy)) _)
    rcases foldl_layout_dvd l _ hp' hd' e he with h | ⟨y, hy, h⟩
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · rw [List.mem_singleton] at h
        subst h
        exact Or.inr ⟨x, List.mem_cons_self, rfl, hd x List.mem_cons_self⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- **A table's columns start at a multiple of its height.** -/
theorem tableOffset_dvd {logMemory lb : ℕ} {wh : List (Table × ℕ)}
    (hnodup : (wh.map (·.1.name)).Nodup) (hle : ∀ y ∈ wh, y.2 ≤ logMemory) {x : Table × ℕ}
    (hx : x ∈ wh) : 2 ^ x.2 ∣ tableOffset logMemory lb wh x.1.name := by
  have hperm : (sortTablesByHeight wh).Perm wh := List.mergeSort_perm _ _
  unfold tableOffset
  cases hfind : (colLayout logMemory lb wh).find? (·.1 == x.1.name) with
  | none => simp
  | some e =>
    have he := List.mem_of_find?_eq_some hfind
    have hname : e.1 = x.1.name := by simpa using List.find?_some hfind
    have hstart : ∀ y ∈ sortTablesByHeight wh,
        2 ^ y.2 ∣ 2 * 2 ^ logMemory + 2 ^ max lb ((wh.map (·.2)).foldl max 0) := fun y hy => by
      have hy' := hperm.mem_iff.mp hy
      have h1 : y.2 ≤ (wh.map (·.2)).foldl max 0 :=
        (le_foldl_max _ 0).2 _ (List.mem_map_of_mem hy')
      exact Nat.dvd_add (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (hle y hy')) _)
        (Nat.pow_dvd_pow 2 (h1.trans (le_max_right _ _)))
    rcases foldl_layout_dvd _ _ (sortTables_pairwise wh) hstart e he with h | ⟨y, hy, hn, hdvd⟩
    · simp at h
    · have hyx : y = x := List.inj_on_of_nodup_map hnodup (hperm.mem_iff.mp hy) hx
        (hn.trans hname)
      subst hyx
      simpa using hdvd

/-- A cell of a table's first column. -/
theorem stacked_col0 (Pol : List EF) {h off r : ℕ} (hdvd : 2 ^ h ∣ off) (hr : r < 2 ^ h) :
    (blockAt Pol h (off >>> h + 0)).getD r 0 = Pol.getD (off + r) 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : (2 ^ h * q) >>> h + 0 = q := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity), Nat.add_zero]
  rw [blockAt_getD, hq]
  simp only [hr, ↓reduceIte, Nat.mul_comm]

/-! ## The program has a valid execution -/

/-- **What the argument gives of the stacked polynomial is a valid execution**, the one the
polynomial holds. The polynomial is
over the base field; every constraint vanishes on every row and the bus is balanced, which the
argument gives but for bad challenges (`piop_sound_stacked`); the execution table's first program
counter is 0 and its last the program's ending one, which the statements give
(`statements_sound`); and the memory starts with the public input. -/
theorem stacked_valid {program : Program} (hwf : program.WellFormed) {Pol : List EF}
    (hP : ∀ i, IsBase (Pol.getD i 0)) {gamma : EF} {beta : List EF}
    {logMemory lb he hx hp lbPad nVars : ℕ}
    (hlog : 16 ≤ logMemory) (hlog' : logMemory ≤ 26) (hlb : lb ≤ logMemory)
    (hhe : he ≤ 26) (hhx : hx ≤ 22) (hhp : hp ≤ 22)
    (hpad : ∀ y ∈ wh3 he hx hp, y.2 ≤ logMemory)
    (hsize : program.code.size = 2 ^ lb)
    (hair : ∀ x ∈ wh3 he hx hp, ∀ k, 2 ≤ k → k < x.1.nConstraints → ∀ r < 2 ^ x.2,
      (rowVals (evalEq beta)
        ((stackedWitness Pol gamma (evalEq beta) logMemory lb (wh3 he hx hp)).table x.1.name)
        x.1 r).getD k 0 = 0)
    (hbal : Balanced ((allCells (stackedWitness Pol gamma (evalEq beta) logMemory lb (wh3 he hx hp))
      (ptup (stackedWitness Pol gamma (evalEq beta) logMemory lb (wh3 he hx hp)))
      logMemory lb lbPad nVars program.bytecode
      (sortTablesByHeight (wh3 he hx hp))).filterMap id))
    (hfirst : Pol.getD (tableOffset logMemory lb (wh3 he hx hp) "execution") 0 = 0)
    (hlast : Pol.getD (tableOffset logMemory lb (wh3 he hx hp) "execution" + 2 ^ he - 1) 0
      = EF.ofBase (natToF (2 ^ lb - 1)))
    {publicInput : List F} (hlen : publicInput.length = publicInputLen)
    (hpub : ∀ i, (hi : i < publicInput.length) → Pol.getD i 0 = EF.ofBase publicInput[i]) :
    (traceOf (stackedWitness Pol gamma (evalEq beta) logMemory lb (wh3 he hx hp)) logMemory lb
      he hx hp).execution.Valid Poseidon.permute program publicInput := by
  have hPval : P = 2130706433 := rfl
  have me : (executionTable, he) ∈ wh3 he hx hp := by simp [wh3]
  have hT := fun {x : Table × ℕ} (hx' : x ∈ wh3 he hx hp) =>
    stackedWitness_table Pol gamma (evalEq beta) logMemory lb (wh3_nodup he hx hp) hx'
  have hbus : BusOk (stackedWitness Pol gamma (evalEq beta) logMemory lb (wh3 he hx hp)) beta
      program.bytecode logMemory lb he hx hp :=
    { he_le := hhe
      hx_le := hhx
      hp_le := hhp
      pnum := fun x hx' => by simp only [hT hx']; rfl
      balanced := ⟨lbPad, nVars, _, List.mergeSort_perm _ _, hbal⟩ }
  have hok := traceOf_ok (stacked_base hP gamma (evalEq beta) logMemory lb he hx hp) hlog' hbus hair
  have h26 : (2 : ℕ) ^ lb ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (hlb.trans hlog')
  have hpow : 0 < 2 ^ he := by positivity
  -- the execution table's first column
  have hdvd : 2 ^ he ∣ tableOffset logMemory lb (wh3 he hx hp) "execution" :=
    tableOffset_dvd (wh3_nodup he hx hp) hpad me
  have hcol : ∀ r < 2 ^ he,
      ((traceOf (stackedWitness Pol gamma (evalEq beta) logMemory lb (wh3 he hx hp)) logMemory lb
        he hx hp).exec r).getD 0 0
        = (Pol.getD (tableOffset logMemory lb (wh3 he hx hp) "execution" + r) 0).c0 := by
    intro r hr
    have h0 := flat_c0 ((stackedWitness Pol gamma (evalEq beta) logMemory lb
      (wh3 he hx hp)).table "execution") executionTable r (i := 0) (by decide)
    have h1 : (stackedWitness Pol gamma (evalEq beta) logMemory lb (wh3 he hx hp)).table
        "execution" = _ := hT me
    rw [h1] at h0
    exact h0.trans (congrArg (·.c0) (stacked_col0 Pol hdvd hr))
  have hf : ((traceOf (stackedWitness Pol gamma (evalEq beta) logMemory lb (wh3 he hx hp))
      logMemory lb he hx hp).exec 0).getD 0 0 = 0 := by
    rw [hcol 0 hpow, Nat.add_zero, hfirst]
    rfl
  have hl : ((traceOf (stackedWitness Pol gamma (evalEq beta) logMemory lb (wh3 he hx hp))
      logMemory lb he hx hp).exec (2 ^ he - 1)).getD 0 0 = natToF program.endingPc := by
    rw [hcol _ (by omega), show tableOffset logMemory lb (wh3 he hx hp) "execution" + (2 ^ he - 1)
      = tableOffset logMemory lb (wh3 he hx hp) "execution" + 2 ^ he - 1 by omega, hlast,
      Program.endingPc, hsize]
    rfl
  refine hok.valid poseidonAirComputes hsize (by omega) hwf hlog hf hl hlen fun i hi => ?_
  · have hi8 : i < 2 ^ logMemory := by
      have : (2 : ℕ) ^ 16 ≤ 2 ^ logMemory := Nat.pow_le_pow_right (by norm_num) hlog
      have : publicInput.length = 8 := hlen
      omega
    show ((blockAt Pol logMemory 0).getD i 0).c0 = publicInput[i]
    rw [blockAt_getD]
    simp only [hi8, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    rw [hpub i hi]
    rfl

end ZkLeanVM.Vm
