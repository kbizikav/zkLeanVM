module

public import ZkLeanVM.Vm.Rows

@[expose] public section

/-!
# Counting on the VM's bus

The bus of the three tables, the memory and the bytecode, as `bus_count` takes it (`vm_count`):
for a set `X` of tuples that no cell of the memory or of the bytecode has, in which an execution
row's call is made at most once, no extension row answers, and a Poseidon row that answers has a
lookup, no execution row calls, no lookup of the execution or extension table is in `X`, and a
Poseidon row has one lookup in `X` if it answers there and none otherwise.
-/

namespace ZkLeanVM.Vm

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air Finset

/-- The three tables with their heights. -/
def wh3 (he hx hp : ℕ) : List (Table × ℕ) :=
  [(executionTable, he), (extensionTable, hx), (poseidonTable, hp)]

/-- The tuple of each row of each table's precompile bus. -/
noncomputable def ptup (W : Witness) (x : Table × ℕ) (r : ℕ) : List EF :=
  busTuple x.1 (flatRow (W.table x.1.name) x.1 r) (nextRow (W.table x.1.name) x.1 r)

/-- What the bus's argument gives of a witness: the bus is balanced, the precompile bus's
numerators are the multiplicities the constraints begin with, and the tables are no taller than
they may be. -/
structure BusOk (W : Witness) (beta : List EF) (bytecode : List F) (logMemory lb he hx hp : ℕ) :
    Prop where
  he_le : he ≤ 26
  hx_le : hx ≤ 22
  hp_le : hp ≤ 22
  pnum : ∀ x ∈ wh3 he hx hp, (W.table x.1.name).pnum
    = (constraintTable (evalEq beta) (W.table x.1.name) x 0).map fun a =>
        (if x.1.pushes then 1 else 0 - 1) * a
  balanced : ∃ (lbPad nVars : ℕ) (sorted : List (Table × ℕ)), sorted.Perm (wh3 he hx hp)
    ∧ Balanced ((allCells W (ptup W) logMemory lb lbPad nVars bytecode sorted).filterMap id)

/-- A table's rows on the bus. -/
noncomputable def tableBus (W : Witness) (x : Table × ℕ) : RowBus where
  height := x.2
  num := fun r => (W.table x.1.name).pnum.getD r 0
  tup := ptup W x
  looks := fun r => (busTerms x.1.buses.tail).map (lookupCell · (W.table x.1.name) r)

variable {W : Witness} {beta : List EF} {bytecode : List F} {logMemory lb he hx hp : ℕ}

theorem BusOk.pnum_getD (h : BusOk W beta bytecode logMemory lb he hx hp) {x : Table × ℕ}
    (hx' : x ∈ wh3 he hx hp) {r : ℕ} (hr : r < 2 ^ x.2) :
    (W.table x.1.name).pnum.getD r 0 = (if x.1.pushes then 1 else 0 - 1)
      * (x.1.constraints (flatRow (W.table x.1.name) x.1 r) (nextRow (W.table x.1.name) x.1 r)
        (evalEq beta)).getD 0 0 := by
  rw [h.pnum x hx']
  simp [constraintTable, List.getD, hr, rowVals, flatRow, nextRow]

theorem BusOk.num_eq (h : BusOk W beta bytecode logMemory lb he hx hp) {x : Table × ℕ}
    (hx' : x ∈ wh3 he hx hp) {r : ℕ} (hr : r < 2 ^ x.2) {m ds : EF} {data : List EF}
    (hb : busColumns m ds data (evalEq beta) <+: x.1.constraints
      (flatRow (W.table x.1.name) x.1 r) (nextRow (W.table x.1.name) x.1 r) (evalEq beta)) :
    (tableBus W x).num r = (if x.1.pushes then 1 else 0 - 1) * m := by
  rw [← busMult_eq _ _ _ hb]
  exact h.pnum_getD hx' hr

/-- **Counting on the VM's bus.** -/
theorem vm_count (h : BusOk W beta bytecode logMemory lb he hx hp) (X : List EF → Prop)
    (hmem : ∀ row < 2 ^ logMemory,
      ¬ X (memT (EF.ofBase (natToF row)) (W.memory.getD row 0)))
    (hbc : ∀ row < 2 ^ lb, ¬ X (bytecodeTuple bytecode row))
    (hE : ∀ r < 2 ^ he, X (Exec.pushT (flatRow (W.table "execution") executionTable r)) →
      Exec.flagPre (flatRow (W.table "execution") executionTable r) = 0
        ∨ Exec.flagPre (flatRow (W.table "execution") executionTable r) = 1)
    (hX : ∀ r < 2 ^ hx, X (Ext.pushT (flatRow (W.table "extension") extensionTable r)) →
      Ext.mult (flatRow (W.table "extension") extensionTable r) = 0)
    (hP : ∀ r < 2 ^ hp, X (Pos.pushT (flatRow (W.table "poseidon") poseidonTable r)) →
      (flatRow (W.table "poseidon") poseidonTable r).getD 0 0 = 0
        ∨ ((flatRow (W.table "poseidon") poseidonTable r).getD 0 0 = 1
          ∧ ∃ t ∈ Pos.looks (flatRow (W.table "poseidon") poseidonTable r), X t)) :
    (∀ r < 2 ^ he,
        ¬ (X (Exec.pushT (flatRow (W.table "execution") executionTable r))
          ∧ Exec.flagPre (flatRow (W.table "execution") executionTable r) = 1)
        ∧ ∀ t ∈ Exec.looks (flatRow (W.table "execution") executionTable r), ¬ X t)
      ∧ (∀ r < 2 ^ hx, ∀ t ∈ Ext.looks (flatRow (W.table "extension") extensionTable r), ¬ X t)
      ∧ (∀ r < 2 ^ hp, (open Classical in
          (Pos.looks (flatRow (W.table "poseidon") poseidonTable r)).countP fun t => decide (X t))
        = (open Classical in
          if X (Pos.pushT (flatRow (W.table "poseidon") poseidonTable r))
            ∧ (flatRow (W.table "poseidon") poseidonTable r).getD 0 0 = 1 then 1 else 0)) := by
  classical
  obtain ⟨lbPad, nVars, sorted, hperm, hbal⟩ := h.balanced
  -- each table's numerator, tuple and lookups
  have hnE : ∀ r < 2 ^ he, (tableBus W (executionTable, he)).num r
      = Exec.flagPre (flatRow (W.table "execution") executionTable r) := fun r hr => by
    refine (h.num_eq (x := (executionTable, he)) (by simp [wh3]) hr (by
      show _ <+: executionConstraints _ _ _
      rw [Exec.constraints_eq]
      exact List.prefix_append _ _)).trans ?_
    have hpush : executionTable.pushes = true := rfl
    have hname : executionTable.name = "execution" := rfl
    simp only [hpush, hname, ↓reduceIte, one_mul]
  have hnX : ∀ r < 2 ^ hx, (tableBus W (extensionTable, hx)).num r
      = -Ext.mult (flatRow (W.table "extension") extensionTable r) := fun r hr => by
    refine (h.num_eq (x := (extensionTable, hx)) (by simp [wh3]) hr (ext_bus _ _ _)).trans ?_
    have hpush : extensionTable.pushes = false := rfl
    have hname : extensionTable.name = "extension" := rfl
    simp only [hpush, hname, Bool.false_eq_true, ↓reduceIte, zero_sub, neg_one_mul]
  have hnP : ∀ r < 2 ^ hp, (tableBus W (poseidonTable, hp)).num r
      = -(flatRow (W.table "poseidon") poseidonTable r).getD 0 0 := fun r hr => by
    refine (h.num_eq (x := (poseidonTable, hp)) (by simp [wh3]) hr
      (pos_bus (flatRow (W.table "poseidon") poseidonTable r)
        (nextRow (W.table "poseidon") poseidonTable r) (evalEq beta))).trans ?_
    have hpush : poseidonTable.pushes = false := rfl
    simp only [hpush, Bool.false_eq_true, ↓reduceIte, zero_sub, neg_one_mul]
  have htE : ∀ r, (tableBus W (executionTable, he)).tup r
      = Exec.pushT (flatRow (W.table "execution") executionTable r) := fun r => exec_tuple _ _
  have htX : ∀ r, (tableBus W (extensionTable, hx)).tup r
      = Ext.pushT (flatRow (W.table "extension") extensionTable r) := fun r => ext_tuple _ _
  have htP : ∀ r, (tableBus W (poseidonTable, hp)).tup r
      = Pos.pushT (flatRow (W.table "poseidon") poseidonTable r) := fun r => pos_tuple _ _
  have hlE : ∀ r, (tableBus W (executionTable, he)).looks r
      = Exec.looks (flatRow (W.table "execution") executionTable r) := fun r => exec_looks _ r
  have hlX : ∀ r, (tableBus W (extensionTable, hx)).looks r
      = Ext.looks (flatRow (W.table "extension") extensionTable r) := fun r => ext_looks _ r
  have hlP : ∀ r, (tableBus W (poseidonTable, hp)).looks r
      = Pos.looks (flatRow (W.table "poseidon") poseidonTable r) := fun r => pos_looks _ r
  have hh : ∀ x : Table × ℕ, (tableBus W x).height = x.2 := fun _ => rfl
  have l1 : ∀ r, ((tableBus W (executionTable, he)).looks r).length = 4 := fun r => by
    rw [hlE]; rfl
  have l2 : ∀ r, ((tableBus W (extensionTable, hx)).looks r).length = 15 := fun r => by
    rw [hlX]; simp [Ext.looks]
  have l3 : ∀ r, ((tableBus W (poseidonTable, hp)).looks r).length = 32 := fun r => by
    rw [hlP]; simp [Pos.looks]
  have key := bus_count
    (fun row => pad16 [EF.ofBase (natToF row), W.memory.getD row 0] 1) (bytecodeTuple bytecode)
    (fun row => -(W.memoryAcc.getD row 0)) (fun row => -(W.bytecodeAcc.getD row 0))
    (sorted.map (tableBus W))
    (fun X => by
      have := wsum_eq_zero hbal X
      rw [wsum_allCells] at this
      refine Eq.trans ?_ this
      rw [List.map_map]
      congr 2
      refine List.map_congr_left fun x _ => Finset.sum_congr rfl fun r _ => ?_
      simp only [RowBus.rowSum, rowSum, tableBus, List.map_map, Function.comp_def])
    (by
      rw [List.map_map, (hperm.map _).sum_eq]
      simp only [wh3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp,
        hh, l1, l2, l3, Finset.sum_const, card_range, smul_eq_mul]
      have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h.he_le
      have h2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h.hx_le
      have h3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h.hp_le
      have hPval : P = 2130706433 := rfl
      norm_num at h1 h2 h3
      omega)
    X hmem hbc
    (fun B hB r hr hXB => by
      obtain ⟨x, hxs, rfl⟩ := List.mem_map.mp hB
      have hxw := hperm.subset hxs
      simp only [wh3, List.mem_cons, List.not_mem_nil, or_false] at hxw
      rcases hxw with rfl | rfl | rfl
      · rw [htE] at hXB
        rw [hnE r hr]
        rcases hE r hr hXB with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
      · rw [htX] at hXB
        rw [hnX r hr, hX r hr hXB]
        exact Or.inl neg_zero
      · rw [htP] at hXB
        rw [hnP r hr, hlP]
        rcases hP r hr hXB with h0 | ⟨h1, hl⟩
        · exact Or.inl (by rw [h0, neg_zero])
        · exact Or.inr (Or.inr ⟨by rw [h1], hl⟩))
  have hin : ∀ x ∈ wh3 he hx hp, tableBus W x ∈ sorted.map (tableBus W) := fun x hx' =>
    List.mem_map_of_mem (hperm.symm.subset hx')
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := key _ (hin (executionTable, he) (by simp [wh3])) r hr
    rw [htE, hnE r hr] at h1 h2
    refine ⟨h1, ?_⟩
    have hcond : ¬ (X (Exec.pushT (flatRow (W.table "execution") executionTable r))
        ∧ Exec.flagPre (flatRow (W.table "execution") executionTable r) = -1) := by
      rintro ⟨hXt, hm⟩
      rcases hE r hr hXt with h0 | h1'
      · exact one_ne_zero (neg_eq_zero.mp (hm.symm.trans h0))
      · exact one_ne_neg_one (h1'.symm.trans hm)
    rw [ite_eq_right hcond, RowBus.count, hlE] at h2
    intro t ht hXt
    exact absurd h2 (Nat.ne_of_gt (List.countP_pos_iff.mpr ⟨t, ht, by simpa using hXt⟩))
  · obtain ⟨-, h2⟩ := key _ (hin (extensionTable, hx) (by simp [wh3])) r hr
    rw [htX, hnX r hr] at h2
    have hcond : ¬ (X (Ext.pushT (flatRow (W.table "extension") extensionTable r))
        ∧ -Ext.mult (flatRow (W.table "extension") extensionTable r) = -1) := by
      rintro ⟨hXt, hm⟩
      rw [hX r hr hXt, neg_zero] at hm
      exact one_ne_zero (neg_eq_zero.mp hm.symm)
    rw [ite_eq_right hcond, RowBus.count, hlX] at h2
    intro t ht hXt
    exact absurd h2 (Nat.ne_of_gt (List.countP_pos_iff.mpr ⟨t, ht, by simpa using hXt⟩))
  · obtain ⟨-, h2⟩ := key _ (hin (poseidonTable, hp) (by simp [wh3])) r hr
    rw [htP, hnP r hr, RowBus.count, hlP] at h2
    rw [h2]
    simp only [neg_inj]

end ZkLeanVM.Vm
