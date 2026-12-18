module

public import ZkGuest.ReaderReceipts
public import ZkGuest.ReaderBuses
public import ZkLeanVM.Tables

@[expose] public section

/-! The returned LogUp claims identify each frame value, including the repeated address columns. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def fieldAt (m : Memory) (fp : F) (slot : ℕ) := ef m (cell m (fp + natToF slot))

def execValues (m : Memory) (fp : F) := gathered m fp (executionSites.drop 2)
def extValues (m : Memory) (fp : F) := gathered m fp (extensionSites.drop 2)
def permValues (m : Memory) (fp : F) := gathered m fp (inputSites.drop 2) ++ gathered m fp outputSites

def columnsAt (m : Memory) (fp : F) : LogupClaims EF where
  memoryAccEval := fieldAt m fp 81
  memoryEval := fieldAt m fp 84
  bytecodeAccEval := fieldAt m fp 258
  precompileNums := [fieldAt m fp 1352, fieldAt m fp 1655, fieldAt m fp 2605]
  precompileDens := [fieldAt m fp 1366, fieldAt m fp 1669, fieldAt m fp 2619]
  gkrPoint := (busClaims m fp).2.1
  columnEvals := [(tableKeys executionTable).zip (execValues m fp),
    (tableKeys extensionTable).zip (extValues m fp), (tableKeys poseidonTable).zip (permValues m fp)]

theorem gathered_one (i : ℕ) (tail : List (ℕ × ℕ)) :
    gathered m fp ((i, 1) :: tail) = fieldAt m fp i :: gathered m fp tail := by
  rw [gathered, show efs m (cell m (fp + natToF i)) 1 = [fieldAt m fp i] by
    simp [efs, List.range_succ, fieldAt, natToF_zero]]
  rfl

theorem gathered_size (sites : List (ℕ × ℕ)) :
    (gathered m fp sites).length = (sites.map Prod.snd).sum := by
  induction sites with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨ptr, n⟩
    rw [gathered, List.length_append, ih, List.map_cons, List.sum_cons]
    simp [efs]

theorem column_values :
    columnValues m fp = fieldAt m fp 81 :: fieldAt m fp 84 :: fieldAt m fp 258 ::
      ((fieldAt m fp 1352 :: fieldAt m fp 1366 :: execValues m fp) ++
      ((fieldAt m fp 1655 :: fieldAt m fp 1669 :: extValues m fp) ++
      ((fieldAt m fp 2605 :: fieldAt m fp 2619 :: permValues m fp) ++ []))) := by
  have init : gathered m fp initialSites = [fieldAt m fp 81, fieldAt m fp 84, fieldAt m fp 258] := by
    rw [initialSites, gathered_one, gathered_one, gathered_one, gathered]
  have a : gathered m fp executionSites =
      fieldAt m fp 1352 :: fieldAt m fp 1366 :: execValues m fp := by
    rw [executionSites, gathered_one, gathered_one]; rfl
  have b : gathered m fp extensionSites =
      fieldAt m fp 1655 :: fieldAt m fp 1669 :: extValues m fp := by
    rw [extensionSites, gathered_one, gathered_one]; rfl
  have c : gathered m fp inputSites ++ gathered m fp outputSites =
      fieldAt m fp 2605 :: fieldAt m fp 2619 :: permValues m fp := by
    rw [inputSites, gathered_one, gathered_one, List.cons_append, List.cons_append]; rfl
  rw [columnValues, init, a, b, List.append_assoc, c, List.append_assoc, List.append_assoc,
    List.append_nil]
  rfl

theorem expected_values : ClaimValues liftTables (columnValues m fp) (columnsAt m fp) := by
  rw [column_values]
  refine ⟨_, rfl, TableValues.prepend (t := (executionTable, 18)) _ _ (execValues m fp) ?_
    (TableValues.prepend (t := (extensionTable, 17)) _ _ (extValues m fp) ?_
      (TableValues.prepend (t := (poseidonTable, 14)) _ _ (permValues m fp) ?_ .nil))⟩
  · rw [execValues, gathered_size]; decide +kernel
  · rw [extValues, gathered_size]; decide +kernel
  · rw [permValues, List.length_append, gathered_size, gathered_size]; decide +kernel

theorem ClaimValues.unique {V : Type} {v w : LogupClaims V} {ts : List (Table × ℕ)} {vs : List V}
    (a : ClaimValues ts vs v) (b : ClaimValues ts vs w) (point : v.gkrPoint = w.gkrPoint) : v = w := by
  obtain ⟨_, rfl, left⟩ := a
  obtain ⟨_, eq, right⟩ := b
  simp only [List.cons.injEq] at eq
  obtain ⟨ac, mem, code, tail⟩ := eq
  obtain ⟨ns, ds, cols⟩ := left.unique right tail
  cases v
  cases w
  simp only at ac mem code ns ds cols point
  subst_vars
  rfl

theorem lift_shape : ∀ t ∈ liftTables, Logup.TableShape t.1 :=
  fun _ h => (tables_shape _ (List.of_mem_zip h).1).1

end ZkGuest.Reader
