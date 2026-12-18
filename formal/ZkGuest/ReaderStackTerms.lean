module

public import ZkGuest.ReaderTableTerms
public import ZkGuest.ReaderWhirValues

@[expose] public section

/-! The six global weights precede the three tables in the first combination. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {opened : F → Prop}

def execIndices := 0 :: List.range' 2 18
def extIndices := [6, 7] ++ List.range' 13 16
def permIndices := [1, 2, 7, 8] ++ List.range' 10 16 ++ List.range' 94 16

def globals (q z pub : List EF) :=
  [eqAtIndex q 0 5 * eqPoly (lastN z 19) (lastN q 19),
   eqAtIndex q 1 5 * eqPoly (lastN z 19) (lastN q 19),
   eqAtIndex q 0 21 * eqPoly pub (lastN q 3),
   eqAtIndex q 8 7 * eqPoly (lastN z 17) (lastN q 17)] ++ endpoints 24 q 1310720 18

theorem global_terms (q : List EF) (v : EF) :
    terms q (firstStatements 24 19 17 (columnsAt m fp) (publicPoint m fp) v) ++
      endpoints 24 q 1310720 18 = globals q (busClaims m fp).2.1 (publicPoint m fp) := by
  have len (i : ℕ) (hi : i ≤ 23) : (lastN (columnsAt m fp).gkrPoint i).length = i := by
    change (lastN (efs m (cell m (fp + 73)) 23) i).length = _
    rw [lastN, List.length_drop, length_efs]; omega
  have pm : (publicPoint m fp).length = 3 := length_efs _ _ _
  simp only [terms, firstStatements, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, weightAt, len 19 (by decide), len 17 (by decide), pm]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem stack_terms (post : Rec.Spec Poseidon.permute m opened fp) (q : List EF) (x : List F) :
    let z := (busClaims m fp).2.1
    let r := airPoint m fp
    terms q (stack m fp x) = globals q z (publicPoint m fp) ++
      tableWeights 24 q z r 5 18 execIndices 2 20 ++
      tableWeights 24 q z r 50 17 extIndices 13 29 ++
      tableWeights 24 q z r 632 14 permIndices 0 110 := by
  obtain ⟨_, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, _⟩ := post
  have ex : columnIndices ((tableKeys executionTable).zip (execValues m fp)) = execIndices := by
    rw [execution_known p2 p3, keyed_indices, execution_keys]
    exact sorted_keys (by decide +kernel) (by decide +kernel)
  have ext : columnIndices ((tableKeys extensionTable).zip (extValues m fp)) = extIndices := by
    rw [extension_known p3 p4 p5 p6, keyed_indices, extension_keys]
    exact sorted_keys (by decide +kernel) (by decide +kernel)
  have pos : columnIndices ((tableKeys poseidonTable).zip (permValues m fp)) = permIndices := by
    rw [poseidon_known p7 p8 p9 p10 p11 p12 p13 p14, keyed_indices, poseidon_keys]
    exact sorted_keys (by decide +kernel) (by decide +kernel)
  have zlen : (columnsAt m fp).gkrPoint.length = 23 := length_efs _ _ _
  have rlen : (airPoint m fp).length = 18 := by simp [airPoint, rowCells, length_efs]
  have row (slot n : ℕ) : (rowCells m fp slot n).length = n := length_efs _ _ _
  dsimp only
  rw [stack_eq, terms_append, terms_append, terms_append,
    table_terms 24 _ _ _ _ _ _ _ _ (by rw [zlen]; decide) (by rw [rlen]) (by rw [row]; decide),
    table_terms 24 _ _ _ _ _ _ _ _ (by rw [zlen]; decide) (by rw [rlen]; decide) (by rw [row]; decide),
    table_terms 24 _ _ _ _ _ _ _ _ (by rw [zlen]; decide) (by rw [rlen]; decide) (by rw [row]; decide),
    ex, ext, pos]
  simp only [show (executionTable.name == "execution") = true from rfl,
    show (extensionTable.name == "execution") = false from rfl,
    show (poseidonTable.name == "execution") = false from rfl, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, row]
  have layout : colLayout 19 17 liftTables = [(executionTable.name, 1310720),
      (extensionTable.name, 6553600), (poseidonTable.name, 10354688)] := by
    rw [colLayout, lift_order]; rfl
  have first : tableOffset 19 17 liftTables executionTable.name = 1310720 := by
    rw [tableOffset, layout]; rfl
  rw [first, ← List.append_assoc, global_terms]
  unfold tableOffset
  rw [layout]
  rfl

end ZkGuest.Reader
