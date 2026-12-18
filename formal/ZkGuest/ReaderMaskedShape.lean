module

public import ZkGuest.ReaderMaskedStack
public import ZkGuest.ReaderStackTerms

@[expose] public section

/-! The opening checks sizes, nonempty groups and selectors before reading its first root. These checks depend on the schedule, independently of the field evaluations. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def selectors (s : SparseStatement) := (s.totalNumVariables, s.point.length, s.values.map Prod.fst)

def validSelectors (s : ℕ × ℕ × List ℕ) : Bool :=
  s.1 == 25 && !s.2.2.isEmpty && s.2.1 ≤ 25 && s.2.2.all fun v => v < 2 ^ (25 - s.2.1)

theorem valid_selectors (ss : List SparseStatement) :
    validInitialStatement ss 25 = (!(ss.map selectors).isEmpty &&
      (ss.map selectors).all validSelectors) := by
  simp [validInitialStatement, selectors, validSelectors, Function.comp_def]
  rfl

theorem table_layout : colLayout 20 17 stepTables = [(executionTable.name, 2621440),
    (extensionTable.name, 13107200), (poseidonTable.name, 20709376)] := by
  have order : sortTablesByHeight stepTables = stepTables := by
    apply List.mergeSort_of_pairwise
    simp [stepTables, tables, List.pairwise_cons]
  rw [colLayout, order]
  rfl

theorem public_selectors (t : EF) :
    (firstStatements 25 20 17 (columnsFor m fp t) (publicPoint m fp) (fieldAt m fp 16010)).map
      selectors = [(25, 20, [0, 1]), (25, 3, [0]), (25, 17, [16])] := by
  have len : (columnsFor m fp t).gkrPoint.length = 24 := length_efs _ _ _
  have pub : (publicPoint m fp).length = 3 := length_efs _ _ _
  simp only [firstStatements, selectors, List.map_cons, List.map_nil, lastN, List.length_drop,
    len, pub]
  rfl

def selected (h base : ℕ) (ids : List ℕ) := (25, h, ids.map (base + ·))

theorem table_selectors (z sc : List EF) (off : ℕ) (tab : Table) (h : ℕ)
    (known : List (ℕ × EF)) (vs : List EF)
    (hz : h ≤ z.length) (hr : h ≤ sc.length) (n : tab.nColumns ≤ vs.length) :
    (tableStatements 25 17 z sc off (tab, h) known vs).map selectors =
      (if tab.name == "execution" then [(25, 0, [off]), (25, 0, [off + 2 ^ h - 1])] else []) ++
      [selected h (off >>> h) (columnIndices known)] ++
      (if vs.length = tab.nColumns then [] else
        [selected h (off >>> h) (List.range (vs.length - tab.nColumns))]) ++
      [selected h (off >>> h) (List.range tab.nColumns)] := by
  have lz : (lastN z h).length = h := by rw [lastN, List.length_drop]; omega
  have lr : (lastN sc h).reverse.length = h := by
    rw [List.length_reverse, lastN, List.length_drop]; omega
  have empty : (ZkLeanVM.indexed (vs.drop tab.nColumns)).isEmpty = true ↔ vs.length = tab.nColumns := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff]
    simp only [ZkLeanVM.indexed, List.length_map, List.length_zipIdx, List.length_drop]
    omega
  rw [tableStatements, List.map_append, List.map_append, List.map_append]
  simp only [empty]
  simp only [apply_ite (List.map selectors), selectors, selected, List.map_nil, List.map_cons, lz, lr,
    List.length_nil, shifted_indices, all_indices, List.length_take, List.length_drop,
    Nat.min_eq_left n]

theorem lookup_indices (t : EF) (k : ℕ) (tab : Table) :
    columnIndices (lookup m fp t tab k) =
      (tableKeys tab).mergeSort (fun i j => decide (i ≤ j)) := by
  simp [columnIndices, lookup, List.map_map, Function.comp_def]

def groups : List (ℕ × ℕ × List ℕ) :=
  [(25, 20, [0, 1]), (25, 3, [0]), (25, 17, [16]), (25, 0, [2621440]), (25, 0, [3145727]),
   selected 19 5 execIndices, selected 19 5 (List.range 2), selected 19 5 (List.range 20),
   selected 18 50 extIndices, selected 18 50 (List.range 13), selected 18 50 (List.range 29),
   selected 15 632 permIndices, selected 15 632 (List.range 110)]

theorem statement_groups (b : Blocks m fp) (t : EF) :
    (sparse m fp t).map selectors = groups := by
  have z : (point m fp).length = 24 := length_efs _ _ _
  have r : (scPoint m fp).length = 19 := by simp [scPoint, efs]
  rw [sparse_eq b, List.map_append, List.map_append, List.map_append, public_selectors]
  unfold tablePartAt
  rw [table_selectors _ _ _ _ _ _ _ (by rw [z]; decide) (by rw [r]) (by rw [airs_length]; decide),
    table_selectors _ _ _ _ _ _ _ (by rw [z]; decide) (by rw [r]; decide)
      (by rw [airs_length]; decide),
    table_selectors _ _ _ _ _ _ _ (by rw [z]; decide) (by rw [r]; decide)
      (by rw [airs_length]; decide)]
  simp only [lookup_indices, execution_keys, extension_keys, poseidon_keys, airs_length,
    tableOffset, table_layout]
  rw [sorted_keys (sorted := execIndices) (by decide +kernel) (by decide +kernel),
    sorted_keys (sorted := extIndices) (by decide +kernel) (by decide +kernel),
    sorted_keys (sorted := permIndices) (by decide +kernel) (by decide +kernel)]
  rfl

def constants (m : Memory) (fp : F) := (statements m fp).map Statement.constants

theorem constants_eq : constants m fp = sparse m fp 0 := by
  refine List.map_congr_left fun s _ => ?_
  simp [Statement.constants, stmtSem, sem, LinearSem.pads, padEval, scale]

theorem checks (b : Blocks m fp) :
    validInitialStatement (constants m fp) 25 = true ∧
    (Whir.valuesOf (constants m fp)).length = 253 := by
  rw [constants_eq, valid_selectors, statement_groups b]
  have count (ss : List SparseStatement) :
      (Whir.valuesOf ss).length = ((ss.map selectors).map fun s => s.2.2.length).sum := by
    simp [Whir.valuesOf, List.length_flatMap, List.map_map, selectors, Function.comp_def]
  rw [count, statement_groups b]
  decide +kernel

end ZkGuest.Reader.Masked
