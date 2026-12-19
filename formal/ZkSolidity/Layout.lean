module

public import ZkSolidity.Order
public import ZkLeanVM.Terminal.Grouped

@[expose] public section

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

/-- The five dimensions read from the transcript and the log size pinned by the program. -/
structure Dimensions where
  rate : Nat
  memoryLog : Nat
  bytecodeLog : Nat
  execution : Nat
  extension : Nat
  poseidon : Nat

namespace Dimensions

def read (code : Nat) (xs : List F) : Dimensions :=
  ⟨(xs.getD 0 0).val, (xs.getD 1 0).val, code,
    (xs.getD 2 0).val, (xs.getD 3 0).val, (xs.getD 4 0).val⟩

def height (d : Dimensions) : Nat → Nat
  | 0 => d.memoryLog - 3
  | 1 => d.bytecodeLog - 3
  | 2 => d.execution
  | 3 => d.extension
  | _ => d.poseidon

def maximumTable (d : Dimensions) : Nat := max (max d.execution d.extension) d.poseidon

def order (d : Dimensions) : List Nat := Order.sort d.height 5 [0, 1, 2, 3, 4]

def maximum (d : Dimensions) : Nat := d.height (d.order.headD 0)

def table (kind : Nat) : Table :=
  if kind = 2 then executionTable else if kind = 3 then extensionTable else poseidonTable

def entry (d : Dimensions) (i : Nat) : Section where
  kind := i
  table := if i < 2 then none else some (table i)
  logRows := d.height i
  groups := match i with
    | 2 => [5]
    | 3 => [8, 8]
    | 4 => [8, 8, 8, 8, 1]
    | _ => [8]

def assign (acc : List Section × Nat) (s : Section) : List Section × Nat :=
  (acc.1 ++ [{ s with helperOffset := acc.2 }], acc.2 + ((5 * s.groups.length) <<< s.logRows))

def helpers (d : Dimensions) : List Section × Nat :=
  (d.order.map d.entry).foldl assign ([], 0)

def tableOrder (d : Dimensions) : List (Table × Nat) :=
  (d.order.filter (· ≥ 2)).map fun i => (table i, d.height i)

def tableStart (d : Dimensions) : Nat :=
  (2 <<< d.memoryLog) + (1 <<< max d.maximumTable d.bytecodeLog)

def place (acc : List (String × Nat) × Nat) (t : Table × Nat) : List (String × Nat) × Nat :=
  (acc.1 ++ [(t.1.name, acc.2)], acc.2 + (t.1.nColumns <<< t.2))

def offsets (d : Dimensions) : List (String × Nat) × Nat :=
  d.tableOrder.foldl place ([], d.tableStart)

def heights (d : Dimensions) : List (Table × Nat) :=
  [(executionTable, d.execution), (extensionTable, d.extension), (poseidonTable, d.poseidon)]

-- BEGIN solc (tools/gen_solidity.py)
def columns (table : Nat) : Nat :=
  if table = 0 then 20 else (if table = 1 then 29 else 110)

def shifts (table : Nat) : Nat :=
  if table = 0 then 2 else (if table = 1 then 13 else 0)

def groups (kind : Nat) : Nat :=
  if kind = 3 then 2 else (if kind = 4 then 5 else 1)

def helperStart (kind : Nat) : Nat := if kind < 2 then 16 else columns (kind - 2)

def claimCount (kind : Nat) : Nat :=
  helperStart kind + 5 * groups kind + (if kind < 2 then 0 else shifts (kind - 2))

def valid (d : Dimensions) (n : Nat) : Bool :=
  16 ≤ d.memoryLog && d.memoryLog ≤ 26 && 8 ≤ d.bytecodeLog && d.bytecodeLog ≤ 22 &&
  8 ≤ d.execution && d.execution ≤ 26 &&
  8 ≤ d.extension && d.extension ≤ 22 &&
  8 ≤ d.poseidon && d.poseidon ≤ 22 &&
  max d.maximumTable d.bytecodeLog ≤ d.memoryLog &&
  0 < n && n < 32 && d.helpers.2 ≤ 1 <<< n &&
  1 <<< (n - 1) < d.offsets.2 && d.offsets.2 ≤ 1 <<< n
-- END solc

theorem order_perm (d : Dimensions) : d.order.Perm [0,1,2,3,4] := Order.sort_perm ..

theorem ordered (d : Dimensions) :
    d.order.Pairwise (fun a b => Order.before d.height a b = true) :=
  Order.sorted _ _ _ (Nat.le_refl 5)

private theorem entries_sorted (d : Dimensions) :
    d.order.map d.entry = ([0,1,2,3,4].map d.entry).mergeSort
      (fun a b => a.logRows > b.logRows || (a.logRows == b.logRows && a.kind ≤ b.kind)) := by
  rw [Order.eq_mergeSort d.height d.ordered d.order_perm]
  exact List.map_mergeSort fun _ _ _ _ => rfl

theorem helpers_eq (d : Dimensions) :
    d.helpers = layout d.memoryLog d.bytecodeLog d.heights := by
  have e : assign = fun (acc : List Section × Nat) (s : Section) =>
      (acc.1 ++ [{s with helperOffset := acc.2}], acc.2 + s.groups.length * 2 ^ s.logRows * 5) := by
    funext acc s
    simp [assign, Nat.shiftLeft_eq, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [helpers, entries_sorted, e]
  rfl

theorem tableOrder_eq (d : Dimensions) :
    d.tableOrder = sortTablesByHeight d.heights := by
  have p : (d.order.filter (· ≥ 2)).Perm [2,3,4] :=
    d.order_perm.filter (fun i => decide (i ≥ 2))
  have h := Order.eq_mergeSort d.height (d.ordered.filter _) p
  rw [tableOrder, h]
  let f := fun i => (table i, d.height i)
  change _ = ([2,3,4].map f).mergeSort _
  apply List.map_mergeSort
  intro a ha b hb
  have names : decide (a ≤ b) = decide ((table a).name ≤ (table b).name) := by
    rw [decide_eq_decide, ← Std.not_lt (α := String), ← String.toList_lt_toList_iff]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide +kernel
  unfold Order.before
  rw [names]

private theorem assigned (field : Section → Nat)
    (keep : ∀ s off, field { s with helperOffset := off } = field s)
    (xs : List Section) (acc : List Section × Nat) :
    (xs.foldl assign acc).1.map field = acc.1.map field ++ xs.map field := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, assign, keep]

theorem kinds (d : Dimensions) : d.helpers.1.map Section.kind = d.order := by
  rw [helpers, assigned Section.kind (fun _ _ => rfl), List.map_map]
  exact List.map_id _

private theorem maximum_aux (xs : List Nat) (bound : Nat) (h : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl max bound = bound := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, Nat.max_eq_left (h x List.mem_cons_self)]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem maximum_eq (d : Dimensions) :
    d.maximum = (d.helpers.1.map Section.logRows).foldl max 0 := by
  rw [maximum, helpers, assigned Section.logRows (fun _ _ => rfl), List.map_map]
  have len := d.order_perm.length_eq
  have sorted := d.ordered
  generalize d.order = xs at len sorted ⊢
  cases xs with
  | nil => contradiction
  | cons k ks =>
    have h := (List.pairwise_cons.mp sorted).1
    change d.height k = (ks.map d.height).foldl max (max 0 (d.height k))
    rw [Nat.zero_max]
    symm
    apply maximum_aux
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    specialize h i hi
    simp only [Order.before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    omega

private theorem assigned_mem {s : Section} (xs : List Section) (acc : List Section × Nat)
    (h : s ∈ (xs.foldl assign acc).1) :
    s ∈ acc.1 ∨ ∃ x ∈ xs, ∃ off, s = { x with helperOffset := off } := by
  induction xs generalizing acc with
  | nil => exact .inl h
  | cons x xs ih =>
    rcases ih (assign acc x) h with hm | ⟨y, hy, off, eq⟩
    · simp [assign] at hm
      exact hm.imp_right fun eq => ⟨x, List.mem_cons_self, acc.2, eq⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, off, eq⟩

theorem member {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1) :
    ∃ i ∈ [0,1,2,3,4], ∃ off, s = { d.entry i with helperOffset := off } := by
  obtain h | ⟨x, hx, off, eq⟩ := assigned_mem (d.order.map d.entry) ([], 0) h
  · contradiction
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact ⟨i, d.order_perm.mem_iff.mp hi, off, eq⟩

theorem counts {d : Dimensions} {s : Section} (h : s ∈ d.helpers.1) :
    claimCount s.kind = s.claimCount ∧ groups s.kind = s.groups.length ∧
    helperStart s.kind = (match s.table with | some t => t.nColumns | none => 16) := by
  obtain ⟨i, hi, off, rfl⟩ := member h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

def stackSize (d : Dimensions) : Nat :=
  2 * 2 ^ d.memoryLog + 2 ^ max d.bytecodeLog d.maximumTable +
    (d.heights.map fun (t,h) => t.nColumns * 2 ^ h).foldl (· + ·) 0

theorem tableStart_eq (d : Dimensions) :
    d.tableStart = 2 * 2 ^ d.memoryLog + 2 ^ max d.bytecodeLog d.maximumTable := by
  simp [tableStart, Nat.shiftLeft_eq, Nat.max_comm]

private theorem placed_size (xs : List (Table × Nat)) (acc : List (String × Nat) × Nat) :
    (xs.foldl place acc).2 =
      (xs.map fun (t,h) => t.nColumns * 2 ^ h).foldl (· + ·) acc.2 := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, ih, place, Nat.shiftLeft_eq]

theorem stackSize_eq (d : Dimensions) : d.offsets.2 = d.stackSize := by
  have perm : d.tableOrder.Perm d.heights := by
    rw [tableOrder_eq, sortTablesByHeight]
    exact List.mergeSort_perm ..
  rw [offsets, placed_size, tableStart_eq, stackSize]
  rw [(perm.map fun t : Table × Nat => t.1.nColumns * 2 ^ t.2).foldl_eq' (f := (· + ·))
    (fun _ _ _ _ _ => by omega)]
  simp only [heights, List.map_cons, List.foldl_cons, List.map_nil, List.foldl_nil]
  omega

theorem offsetList_eq (d : Dimensions) : d.offsets =
    (sortTablesByHeight d.heights).foldl
      (fun (acc : List (String × Nat) × Nat) (t,h) =>
        (acc.1 ++ [(t.name, acc.2)], acc.2 + t.nColumns * 2 ^ h))
      ([], 2 * 2 ^ d.memoryLog + 2 ^ max d.bytecodeLog d.maximumTable) := by
  rw [offsets, tableOrder_eq, tableStart_eq]
  unfold place
  simp only [Nat.shiftLeft_eq]

end Dimensions

end ZkSolidity
