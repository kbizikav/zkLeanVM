module

public import ZkGuest.ReaderMaskedTarget
public import ZkGuest.ReaderWeightRows

@[expose] public section

/-! The Step stack has 25 selector variables. The memory and program end points therefore use wider selectors than the public lift. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def globals (q z pub : List EF) :=
  [eqAtIndex q 0 5 * eqPoly (lastN z 20) (lastN q 20),
   eqAtIndex q 1 5 * eqPoly (lastN z 20) (lastN q 20),
   eqAtIndex q 0 22 * eqPoly pub (lastN q 3),
   eqAtIndex q 16 8 * eqPoly (lastN z 17) (lastN q 17)] ++ endpoints 25 q 2621440 19

theorem global_terms (q : List EF) (t : EF) :
    terms q (firstStatements 25 20 17 (columnsFor m fp t) (publicPoint m fp)
      (fieldAt m fp 16010)) ++ endpoints 25 q 2621440 19 =
        globals q (point m fp) (publicPoint m fp) := by
  have len (i : ℕ) (hi : i ≤ 24) : (lastN (columnsFor m fp t).gkrPoint i).length = i := by
    change (lastN (efs m (cell m (fp + 9542)) 24) i).length = _
    rw [lastN, List.length_drop, length_efs]; omega
  have pm : (publicPoint m fp).length = 3 := length_efs _ _ _
  simp only [terms, firstStatements, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, weightAt, len 20 (by decide), len 17 (by decide), pm]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem stack_terms (b : Blocks m fp) (q : List EF) :
    let z := point m fp
    let r := scPoint m fp
    terms q (constants m fp) = globals q z (publicPoint m fp) ++
      tableWeights 25 q z r 5 19 execIndices 2 20 ++
      tableWeights 25 q z r 50 18 extIndices 13 29 ++
      tableWeights 25 q z r 632 15 permIndices 0 110 := by
  have z : (point m fp).length = 24 := length_efs _ _ _
  have r : (scPoint m fp).length = 19 := by simp [scPoint, efs]
  dsimp only
  rw [constants_eq, sparse_eq b, terms_append, terms_append, terms_append]
  unfold tablePartAt
  rw [table_terms 25 _ _ _ _ _ _ _ _ (by rw [z]; decide) (by rw [r]) (by rw [airs_length]; decide),
    table_terms 25 _ _ _ _ _ _ _ _ (by rw [z]; decide) (by rw [r]; decide)
      (by rw [airs_length]; decide),
    table_terms 25 _ _ _ _ _ _ _ _ (by rw [z]; decide) (by rw [r]; decide)
      (by rw [airs_length]; decide)]
  simp only [lookup_indices, execution_keys, extension_keys, poseidon_keys, airs_length,
    show (executionTable.name == "execution") = true from rfl,
    show (extensionTable.name == "execution") = false from rfl,
    show (poseidonTable.name == "execution") = false from rfl, Bool.false_eq_true, ↓reduceIte,
    List.nil_append]
  have first : tableOffset 20 17 stepTables executionTable.name = 2621440 := by
    rw [tableOffset, table_layout]; rfl
  rw [first, ← List.append_assoc, global_terms,
    sorted_keys (sorted := execIndices) (by decide +kernel) (by decide +kernel),
    sorted_keys (sorted := extIndices) (by decide +kernel) (by decide +kernel),
    sorted_keys (sorted := permIndices) (by decide +kernel) (by decide +kernel)]
  unfold tableOffset
  rw [table_layout]
  rfl

end ZkGuest.Reader.Masked
