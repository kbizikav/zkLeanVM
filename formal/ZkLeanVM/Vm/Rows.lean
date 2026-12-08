module

public import ZkLeanVM.Vm.Balance
public import ZkLeanVM.Tables

@[expose] public section

/-!
# The three tables' rows

What a row of each table puts on the bus, written out: its precompile bus's numerator and tuple
and its lookups' tuples, as functions of the row's values (`Exec`, `Ext`, `Pos`), and that these
are the cells of the fractions (`exec_row`, `ext_row`, `pos_row`).
-/

namespace ZkLeanVM.Vm

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air Finset

/-- A row of a table: its columns' values. -/
def flatRow (w : TableWitness) (t : Table) (r : ℕ) : List EF :=
  (List.range t.nColumns).map fun i => (w.cols i).getD r 0

/-- The next row's values of the columns the AIR reads the next row of. -/
def nextRow (w : TableWitness) (t : Table) (r : ℕ) : List EF :=
  (List.range t.nShift).map fun i => (w.next i).getD r 0

theorem rowVals_eq (betaEq : List EF) (w : TableWitness) (t : Table) (r : ℕ) :
    rowVals betaEq w t r = t.constraints (flatRow w t r) (nextRow w t r) betaEq := rfl

/-- The tuple of a memory cell, or of a lookup of one: the address and the value. -/
def memT (a v : EF) : List EF := pad16 [a, v] 1

/-- A list of 16 entries is the tuple a fingerprint is the extension of. -/
theorem tuple_unique {tup data : List EF} {ds : EF} (htup : tup.length = 16)
    (hdata : data.length ≤ 15)
    (h : ∀ beta : List EF, beta.length = 4 →
      fingerPrint ds data (evalEq beta) = evalMultilinearByEvals tup beta) :
    tup = pad16 data ds :=
  evalML_injective 4 htup (by simp [pad16]; omega) fun beta hbeta => by
    rw [← h beta hbeta, fingerPrint_eq hbeta data hdata]

/-- The tuple of a table's precompile bus, from the head of its constraints. -/
theorem busTuple_eq {t : Table} (ht : t ∈ tables) (flat next : List EF) {m ds : EF}
    {data : List EF} (hdata : data.length ≤ 15)
    (h : ∀ betaEq : List EF, busColumns m ds data betaEq <+: t.constraints flat next betaEq) :
    busTuple t flat next = pad16 data ds := by
  obtain ⟨hlen, hspec⟩ := busTuple_spec ht flat next
  refine tuple_unique hlen hdata fun beta hbeta => ?_
  rw [← hspec beta hbeta]
  obtain ⟨rest, hrest⟩ := h (evalEq beta)
  rw [← hrest]
  rfl

/-- The multiplicity of a table's precompile bus, from the head of its constraints. -/
theorem busMult_eq {t : Table} (flat next betaEq : List EF) {m ds : EF} {data : List EF}
    (h : busColumns m ds data betaEq <+: t.constraints flat next betaEq) :
    (t.constraints flat next betaEq).getD 0 0 = m := by
  obtain ⟨rest, hrest⟩ := h
  rw [← hrest]
  rfl

/-! ## The execution table -/

namespace Exec

def nuA (f : List EF) : EF :=
  f.getD 11 0 * f.getD 8 0 + (1 - f.getD 11 0 - f.getD 15 0) * f.getD 5 0
    + f.getD 15 0 * (f.getD 1 0 + f.getD 8 0)

def nuB (f : List EF) : EF :=
  f.getD 12 0 * f.getD 9 0 + (1 - f.getD 12 0 - f.getD 15 0) * f.getD 6 0
    + f.getD 15 0 * (f.getD 1 0 + f.getD 9 0)

def nuC (f : List EF) : EF :=
  f.getD 13 0 * f.getD 10 0 + (1 - f.getD 13 0 - f.getD 14 0) * f.getD 7 0
    + f.getD 14 0 * (f.getD 1 0 + f.getD 10 0)

def flagAdd (f : List EF) : EF := f.getD 18 0 * const 2 - f.getD 18 0 * f.getD 18 0

def flagDeref (f : List EF) : EF := f.getD 18 0 * (f.getD 18 0 - 1) * const ((P + 1) / 2)

/-- The row calls a precompile. -/
def flagPre (f : List EF) : EF := 1 - flagAdd f - f.getD 16 0 - flagDeref f - f.getD 17 0

/-- The tuple the row pushes on the precompile bus. -/
def pushT (f : List EF) : List EF := pad16 [nuA f, nuB f, nuC f] (f.getD 19 0)

/-- The tuple the row looks up in the bytecode: its 12 instruction columns and `pc`. -/
def bcT (f : List EF) : List EF :=
  pad16 ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0].map fun c => f.getD c 0)
    (EF.ofBase (natToF 2))

/-- The row's lookups: the bytecode, and three memory cells. -/
def looks (f : List EF) : List (List EF) :=
  [bcT f, memT (f.getD 2 0) (f.getD 5 0), memT (f.getD 3 0) (f.getD 6 0),
    memT (f.getD 4 0) (f.getD 7 0)]

/-- The constraints, but the bus's two columns. -/
def rest (f n : List EF) : List EF :=
  [ (1 - f.getD 11 0 - f.getD 15 0) * (f.getD 2 0 - (f.getD 1 0 + f.getD 8 0)),
    (1 - f.getD 12 0 - f.getD 15 0) * (f.getD 3 0 - (f.getD 1 0 + f.getD 9 0)),
    (1 - f.getD 13 0 - f.getD 14 0) * (f.getD 4 0 - (f.getD 1 0 + f.getD 10 0)),
    flagAdd f * (nuB f - (nuA f + nuC f)),
    f.getD 16 0 * (nuB f - nuA f * nuC f),
    flagDeref f * (f.getD 3 0 - (f.getD 5 0 + f.getD 9 0)),
    flagDeref f * (f.getD 6 0 - nuC f),
    f.getD 17 0 * nuA f * (nuA f - 1),
    f.getD 17 0 * nuA f * (n.getD 0 0 - nuB f),
    f.getD 17 0 * nuA f * (n.getD 1 0 - nuC f),
    (1 - f.getD 17 0 * nuA f) * (n.getD 0 0 - (f.getD 0 0 + 1)),
    (1 - f.getD 17 0 * nuA f) * (n.getD 1 0 - f.getD 1 0) ]

theorem constraints_eq (f n betaEq : List EF) :
    executionConstraints f n betaEq
      = busColumns (flagPre f) (f.getD 19 0) [nuA f, nuB f, nuC f] betaEq ++ rest f n := by
  simp only [executionConstraints, rest, flagPre, flagAdd, flagDeref, nuA, nuB, nuC]

end Exec

/-- A lookup's cell, entry by entry. -/
theorem lookupCell_eq (bus : Bus) (i : ℕ) (w : TableWitness) (row : ℕ) :
    lookupCell (bus, i) w row
      = pad16 ((bus.columnsAt i).zipIdx.map fun x =>
          (if x.2 = 0 then EF.ofBase (natToF i) else 0) + (w.cols x.1).getD row 0)
        (EF.ofBase (natToF bus.domainSep)) := by
  simp only [lookupCell, lookupData, List.map_map]
  rfl

theorem ofBase_natToF_zero : EF.ofBase (natToF 0) = 0 := rfl

theorem ofBase_natToF_one : EF.ofBase (natToF 1) = 1 := rfl

/-- **The execution table's lookups on a row.** -/
theorem exec_looks (w : TableWitness) (r : ℕ) :
    (busTerms executionTable.buses.tail).map (lookupCell · w r)
      = Exec.looks (flatRow w executionTable r) := by
  simp [busTerms, executionTable, lookupCell_eq, Bus.columnsAt, Exec.looks, Exec.bcT, memT,
    flatRow, List.zipIdx, ofBase_natToF_zero, ofBase_natToF_one, List.range', List.getD,
    List.range_succ]

/-- **The execution table's precompile tuple on a row.** -/
theorem exec_tuple (f n : List EF) : busTuple executionTable f n = Exec.pushT f :=
  busTuple_eq (by simp [tables]) f n (by simp) fun betaEq => by
    show _ <+: executionConstraints f n betaEq
    rw [Exec.constraints_eq]
    exact List.prefix_append _ _

/-! ## The extension-operation table -/

namespace Ext

/-- How many calls the row answers: 1 on a group's first row, if exactly one operation is
flagged. -/
def mult (f : List EF) : EF := f.getD 1 0 * (f.getD 3 0 + f.getD 4 0 + f.getD 5 0)

/-- The domain separator: the flags and the length. -/
def aux2 (f : List EF) : EF :=
  f.getD 0 0 * const 4 + f.getD 3 0 * const 8 + f.getD 4 0 * const 16 + f.getD 5 0 * const 32
    + f.getD 2 0 * const 64

/-- The tuple the row pulls from the precompile bus. -/
def pushT (f : List EF) : List EF := pad16 [f.getD 6 0, f.getD 7 0, f.getD 13 0] (aux2 f)

/-- The row's lookups: five memory cells at each operand and at the result. -/
def looks (f : List EF) : List (List EF) :=
  ((List.range 5).map fun k => memT (EF.ofBase (natToF k) + f.getD 6 0) (f.getD (14 + k) 0))
    ++ ((List.range 5).map fun k => memT (EF.ofBase (natToF k) + f.getD 7 0) (f.getD (19 + k) 0))
    ++ ((List.range 5).map fun k => memT (EF.ofBase (natToF k) + f.getD 13 0) (f.getD (24 + k) 0))

end Ext

/-- **The extension-operation table's lookups on a row.** -/
theorem ext_looks (w : TableWitness) (r : ℕ) :
    (busTerms extensionTable.buses.tail).map (lookupCell · w r)
      = Ext.looks (flatRow w extensionTable r) := by
  simp [busTerms, extensionTable, lookupCell_eq, Bus.columnsAt, Ext.looks, memT,
    flatRow, List.zipIdx, ofBase_natToF_zero, ofBase_natToF_one, List.range', List.getD,
    List.range_succ]

/-- **The extension-operation table's precompile bus on a row.** -/
theorem ext_bus (f n betaEq : List EF) :
    busColumns (Ext.mult f) (Ext.aux2 f) [f.getD 6 0, f.getD 7 0, f.getD 13 0] betaEq
      <+: extensionConstraints f n betaEq := by
  simp only [extensionConstraints, Ext.mult, Ext.aux2]
  repeat apply prefix_append_right
  exact List.prefix_rfl

theorem ext_tuple (f n : List EF) : busTuple extensionTable f n = Ext.pushT f :=
  busTuple_eq (by simp [tables]) f n (by simp) fun betaEq => ext_bus f n betaEq

/-! ## The Poseidon table -/

namespace Pos

/-- The first argument: where the left input's second half is, less 4 if the first half is
before it. -/
def nuA (f : List EF) : EF := f.getD 8 0 - (1 - f.getD 5 0) * const 4

/-- The domain separator: the flags and the first half's address, if it is given. -/
def ds (f : List EF) : EF :=
  const 3 + f.getD 9 0 * const 2 + f.getD 4 0 * const 4 + f.getD 5 0 * const 8
    + f.getD 5 0 * f.getD 6 0 * const 16

/-- The tuple the row pulls from the precompile bus. -/
def pushT (f : List EF) : List EF := pad16 [nuA f, f.getD 1 0, f.getD 2 0] (ds f)

/-- The row's lookups: the 4 + 4 + 8 input cells and the 16 cells at the result. -/
def looks (f : List EF) : List (List EF) :=
  ((List.range 4).map fun k => memT (EF.ofBase (natToF k) + f.getD 7 0) (f.getD (10 + k) 0))
    ++ ((List.range 4).map fun k => memT (EF.ofBase (natToF k) + f.getD 8 0) (f.getD (14 + k) 0))
    ++ ((List.range 8).map fun k => memT (EF.ofBase (natToF k) + f.getD 1 0) (f.getD (18 + k) 0))
    ++ ((List.range 16).map fun k => memT (EF.ofBase (natToF k) + f.getD 2 0) (f.getD (94 + k) 0))

end Pos

/-- **The Poseidon table's lookups on a row.** -/
theorem pos_looks (w : TableWitness) (r : ℕ) :
    (busTerms poseidonTable.buses.tail).map (lookupCell · w r)
      = Pos.looks (flatRow w poseidonTable r) := by
  simp [busTerms, poseidonTable, lookupCell_eq, Bus.columnsAt, Pos.looks, memT,
    flatRow, List.zipIdx, ofBase_natToF_zero, ofBase_natToF_one, List.range', List.getD,
    List.range_succ]

/-- **The Poseidon table's precompile bus on a row.** -/
theorem pos_bus (f n betaEq : List EF) :
    busColumns (f.getD 0 0) (Pos.ds f) [Pos.nuA f, f.getD 1 0, f.getD 2 0] betaEq
      <+: poseidonConstraints f n betaEq := by
  simp only [poseidonConstraints, Id.run, bind, pure, Pos.ds, Pos.nuA]
  refine prefix_forIn_single (prefix_append_right _ (prefix_forIn_fst (prefix_forIn_fst ?_
    fun r s => List.prefix_append _ _) fun r s => List.prefix_append _ _))
    fun r s => List.prefix_append _ _
  repeat apply prefix_append_right
  exact List.prefix_rfl

theorem pos_tuple (f n : List EF) : busTuple poseidonTable f n = Pos.pushT f :=
  busTuple_eq (by simp [tables]) f n (by simp) fun betaEq => pos_bus f n betaEq

end ZkLeanVM.Vm
