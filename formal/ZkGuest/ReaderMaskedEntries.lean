module

public import ZkGuest.ReaderMaskedDirectory

@[expose] public section

/-! The keys in the guest's two directories must be exactly the keys the host visits. The proof uses the same bus enumeration as the unmasked reader. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Logup

variable {m : Memory} {fp : F}

theorem evaluated (weights : ℕ → EF) (keys : List ℕ) (xs : List Affine) :
    valOf (LinearSem.pads weights) (keys.zip xs) =
      valOf LinearSem.id (keys.zip (xs.map (LinearSem.pads weights).sem)) := by
  funext col
  induction keys generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [valOf, List.map_cons, List.zip_cons_cons, List.find?_cons]
      split
      · rfl
      · exact ih xs

def wiredEntries (m : Memory) (fp : F) (t : EF) (tab : Table) (base : ℕ) :=
  let keys := (tableKeys tab).map (base + ·)
  entries (byColumn tab (keys.map (wired m fp t))) (busTerms tab.buses.tail)

theorem exec_entries (t : EF) :
    wiredEntries m fp t executionTable 9858 = execRows.map (rowValue m fp t) := by
  simp only [wiredEntries]
  rw [execution_terms, byColumn, execution_keys]
  simp only [entries, execRows, List.map_cons, List.map_nil, lookup_zero, rowValue,
    show EF.ofBase (natToF 0) = (0 : EF) from rfl, zero_add]
  rfl

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1000000 in
theorem ext_entries (t : EF) :
    wiredEntries m fp t extensionTable 9968 = extRows.map (rowValue m fp t) := by
  simp only [wiredEntries]
  rw [extension_terms, byColumn, extension_keys]
  simp only [entries, extRows, pairs, busPairs, List.range'_succ, List.range'_zero,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.reduceAdd, lookup_two,
    rowValue]
  rfl

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1500000 in
theorem perm_entries (t : EF) :
    wiredEntries m fp t poseidonTable 10078 = permRows.map (rowValue m fp t) := by
  simp only [wiredEntries]
  rw [poseidon_terms, byColumn, poseidon_keys]
  simp only [entries, permRows, pairs, busPairs, List.range'_succ, List.range'_zero,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.reduceAdd, lookup_two,
    rowValue]
  rfl

def tablePart (m : Memory) (fp : F) (t : EF) (s : Section)
    (tab : Table) (slots : List ℕ) :=
  let val := valOf (LinearSem.pads (scale m fp t))
    ((tableKeys tab).zip (tableValues m fp (s.index + 2) slots))
  firstTerm m fp s t + (busesAt m fp).subtotal s.height
    (s.block * 2 ^ s.height + 2 ^ s.height) (entries val (busTerms tab.buses.tail))

theorem TableData.result {s : Section} {tab : Table} {base : ℕ} {slots : List ℕ}
    {rows : List RowSpec} {stop : F} {final : Partial}
    (data : TableData m fp s tab base slots rows stop final)
    (entriesEq : ∀ t, wiredEntries m fp t tab base = rows.map (rowValue m fp t))
    (w : Weights m fp) (fromCode : cell m (fp + 9831) = cell m (fp + 9542) + 25)
    (counter : s.counter = natToF s.index) :
    stop = natToF (s.index + 2 + (slots.drop 2).length) ∧ directory m fp s ∧
    ∀ t, final.eval t s.numWeight = s.before t + tablePart m fp t s tab slots := by
  obtain ⟨⟨offset, head⟩, assigned, subtotal⟩ := data
  obtain ⟨start, ptr, first⟩ := head fromCode counter
  refine ⟨by rw [assigned.counter, start, natToF_add _ (slots.drop 2).length],
    ptr, fun t => ?_⟩
  obtain ⟨_, total⟩ := subtotal offset
  rw [total w, first, add_assoc, tablePart, evaluated, tableValues, assigned.agrees t _ start,
    Nat.succ_mul, ← entriesEq t]
  rfl

end ZkGuest.Reader.Masked
