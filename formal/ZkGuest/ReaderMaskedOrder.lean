module

public import ZkGuest.MaskedStart
public import ZkGuest.ReaderMaskedBatched

@[expose] public section

/-! The two program counters are public. All other table values use the order of the power cursor, including the shifted columns before the current ones. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def headerValues (m : Memory) (fp : F) (t : EF) :=
  [fieldAt m fp 9558 - t * fieldAt m fp 9560,
   fieldAt m fp 9552 - t * fieldAt m fp 9554, fieldAt m fp 16010,
   fieldAt m fp 9764 - t * fieldAt m fp 9766] ++ counters

theorem header_values (b : Blocks m fp) (t : EF) :
    flatten (firstStatements 25 20 17 (columnsFor m fp t) (publicPoint m fp)
      (fieldAt m fp 16010)) ++ counters = headerValues m fp t := by
  simp only [flatten, firstStatements, Reader.values, columnsFor, sem, claimsSem, columnsAt,
    List.flatMap_cons, List.map_cons, List.map_nil, List.flatMap_nil, List.cons_append,
    List.nil_append, sample_eval, sample, scale, headerValues, b.memory.accMask,
    b.memory.evalMask, b.code.mask b.memory.count]
  rfl

def ordered (m : Memory) (fp : F) (t : EF) (base : ℕ) (ks : List ℕ) :=
  (ks.map (base + ·)).map (wired m fp t)

def rowValues (m : Memory) (fp : F) (t : EF) (pad : ℕ) (p : F) (cols shifts : ℕ) :=
  airs m fp t (pad + cols) (p + natToF (5 * cols)) shifts ++ airs m fp t pad p cols

theorem row_order (tab : Table) (p : F) (t : EF) (pad cols shifts : ℕ) (count : tab.nColumns = cols) :
    airOrder tab (airs m fp t pad p (cols + shifts)) = rowValues m fp t pad p cols shifts := by
  rw [airOrder, airs_append, count, List.drop_left' (airs_length _ _ _ _),
    List.take_left' (airs_length _ _ _ _)]
  rfl

def initialValues (m : Memory) (fp : F) (t : EF) :=
  headerValues m fp t ++ ordered m fp t 9858 execIndices ++
  rowValues m fp t 1584 (cell m (fp + 15912)) 20 2 ++ ordered m fp t 9968 extIndices ++
  rowValues m fp t 1606 (cell m (fp + 15937)) 29 13 ++ ordered m fp t 10078 permIndices ++
  airs m fp t 1648 (cell m (fp + 15961)) 110

theorem sorted_lookup (t : EF) (tab : Table) (base off : ℕ) (ids : List ℕ)
    (perm : (tableKeys tab).Perm ids) (asc : ids.Pairwise (· ≤ ·)) :
    Reader.values (valuesAt (lookup m fp t tab base) off) = ordered m fp t base ids := by
  rw [lookup, sorted_map _ _ perm asc, ordered, List.map_map]
  rfl

theorem initial_values (b : Blocks m fp) (h : MaskedAir.Line.Post Poseidon.permute m fp) (t : EF) :
    flatten (sparse m fp t) = initialValues m fp t := by
  have ex := sorted_lookup (m := m) (fp := fp) t executionTable 9858
  have ext := sorted_lookup (m := m) (fp := fp) t extensionTable 9968
  have pos := sorted_lookup (m := m) (fp := fp) t poseidonTable 10078
  have rows := row_order (m := m) (fp := fp)
  rw [sparse_eq b, tablePartAt, tablePartAt, tablePartAt,
    flatten_append, flatten_append, flatten_append, table_values, table_values, table_values,
    ex _ execIndices (by rw [execution_keys]; decide +kernel) (by decide +kernel),
    ext _ extIndices (by rw [extension_keys]; decide +kernel) (by decide +kernel),
    pos _ permIndices (by rw [poseidon_keys]; decide +kernel) (by decide +kernel)]
  have exec := rows executionTable (cell m (fp + 15912)) t 1584 20 2 rfl
  have ext' := rows extensionTable (cell m (fp + 15937)) t 1606 29 13 rfl
  rw [initialValues, ← header_values b, ← exec, ← ext',
    (afterFacts h 38).1, (afterFacts h 59).1]
  simp only [show (executionTable.name == "execution") = true from rfl,
    show (extensionTable.name == "execution") = false from rfl,
    show (poseidonTable.name == "execution") = false from rfl, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_assoc, Nat.mul_zero, natToF_zero, add_zero]
  rfl

end ZkGuest.Reader.Masked
