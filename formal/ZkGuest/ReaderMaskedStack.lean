module

public import ZkGuest.ReaderMaskedOpening
public import ZkGuest.ReaderWhirValues

@[expose] public section

/-! The sealed column pointers are ordered by first use. In the opening they are sorted by column index, ahead of shifted and current AIR evaluations. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedInput (execSlots extSlots permSlots)

variable {m : Memory} {fp : F}

def sem (m : Memory) (fp : F) (t : EF) := LinearSem.pads (scale m fp t)

def columnsFor (m : Memory) (fp : F) (t : EF) := claimsSem (sem m fp t) (columnsAt m fp)

def sparse (m : Memory) (fp : F) (t : EF) := (statements m fp).map (stmtSem (sem m fp t))

def lookup (m : Memory) (fp : F) (t : EF) (tab : Table) (base : ℕ) :=
  (tableKeys tab).map fun i => (i, wired m fp t (base + i))

private theorem mapped {ks : List ℕ} {vs : List Affine} (f : Affine → EF) (g : ℕ → EF)
    (eq : vs.map f = ks.map g) :
    (ks.zip vs).map (fun e => (e.1, f e.2)) = ks.map fun i => (i, g i) := by
  induction ks generalizing vs with
  | nil => simp
  | cons k ks ih =>
    cases vs with
    | nil => simp at eq
    | cons v vs =>
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [List.zip_cons_cons, List.map_cons, List.map_cons, ih eq.2]
      simp only [eq.1]

theorem TableData.known {s : Section} {tab : Table} {base : ℕ} {slots : List ℕ}
    {rows : List RowSpec} {stop : F} {final : Partial} (t : EF)
    (data : TableData m fp s tab base slots rows stop final)
    (fromCode : cell m (fp + 9831) = cell m (fp + 9542) + 25)
    (counter : s.counter = natToF s.index) :
    stop = natToF (s.index + 2 + (slots.drop 2).length) ∧
    ((tableKeys tab).zip (tableValues m fp (s.index + 2) slots)).map
      (fun e => (e.1, (sem m fp t).sem e.2)) = lookup m fp t tab base := by
  have start := (data.1.2 fromCode counter).1
  have assign := data.2.1
  refine ⟨by rw [assign.counter, start, natToF_add _ (slots.drop 2).length], ?_⟩
  apply mapped
  rw [tableValues, sem, assign.agrees t _ start, List.map_map]
  rfl

theorem lookups (b : Blocks m fp) (t : EF) :
    (columnsFor m fp t).columnEvals = [lookup m fp t executionTable 9858,
      lookup m fp t extensionTable 9968, lookup m fp t poseidonTable 10078] := by
  have start := b.code.step b.memory.count
  obtain ⟨next, ex⟩ := TableData.known t b.exec b.code.prefixPoint start
  obtain ⟨more, ext⟩ := TableData.known t b.ext b.code.prefixPoint next
  obtain ⟨_, perm⟩ := TableData.known t b.perm b.code.prefixPoint more
  rw [← ex, ← ext, ← perm]
  rfl

def lineScale (m : Memory) (fp : F) := ef m (cell m (fp + 15907) + 8)

def airs (m : Memory) (fp : F) (t : EF) (i : ℕ) (p : F) (count : ℕ) :=
  (values i (lineScale m fp) (efs m p count)).map (sem m fp t).sem

theorem airs_length (t : EF) (i : ℕ) (p : F) (count : ℕ) :
    (airs m fp t i p count).length = count := by simp [airs, values, efs]

theorem airs_append (t : EF) (i : ℕ) (p : F) (k n : ℕ) :
    airs m fp t i p (k + n) =
      airs m fp t i p k ++ airs m fp t (i + k) (p + natToF (5 * k)) n := by
  rw [airs, efs_add, values_append, List.map_append,
    show (efs m p k).length = k by simp [efs]]
  rfl

theorem airs_slice (t : EF) (i : ℕ) (p : F) {len : ℕ} (k n : ℕ) (le : k + n ≤ len) :
    ((airs m fp t i p len).drop k).take n =
      airs m fp t (i + k) (p + natToF (5 * k)) n := by
  rw [← Nat.add_sub_of_le (show k ≤ len by omega), airs_append, List.drop_left' (airs_length _ _ _ _)]
  rw [← Nat.add_sub_of_le (show n ≤ len - k by omega), airs_append,
    List.take_left' (airs_length _ _ _ _)]

def tablePartAt (m : Memory) (fp : F) (t : EF) (tab : Table) (h base idx pad len : ℕ) :=
  tableStatements 25 17 (point m fp) (scPoint m fp) (tableOffset 20 17 stepTables tab.name)
    (tab, h) (lookup m fp t tab base)
    (airs m fp t pad (cell m (fp + 15912) + natToF (5 * idx)) len)

theorem sparse_eq (b : Blocks m fp) (t : EF) :
    sparse m fp t =
      firstStatements 25 20 17 (columnsFor m fp t) (publicPoint m fp) (fieldAt m fp 16010) ++
      tablePartAt m fp t executionTable 19 9858 0 1584 22 ++
      tablePartAt m fp t extensionTable 18 9968 22 1606 42 ++
      tablePartAt m fp t poseidonTable 15 10078 64 1648 110 := by
  let c := columnsFor m fp t
  let p := cell m (fp + 15912)
  let vs := airs m fp t 1584 p 174
  let entry := fun (tab : Table) h i j k =>
    tableStatements 25 17 (point m fp) (scPoint m fp) (tableOffset 20 17 stepTables tab.name)
      (tab, h) (c.columnEvals.getD i []) ((vs.drop j).take k)
  have eq : sparse m fp t =
      firstStatements 25 20 17 c (publicPoint m fp) (fieldAt m fp 16010) ++
      entry executionTable 19 0 0 22 ++ entry extensionTable 18 1 22 42 ++
      entry poseidonTable 15 2 64 110 := by
    rw [sparse, statements, globalStatements_sem, globalStatements_eq]
    rfl
  rw [eq]
  dsimp only [entry, c, vs]
  rw [lookups b t, airs_slice _ _ _ 0 22 (by decide), airs_slice _ _ _ 22 42 (by decide),
    airs_slice _ _ _ 64 110 (by decide)]
  rfl

end ZkGuest.Reader.Masked
