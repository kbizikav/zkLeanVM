module

public import ZkGuest.ReaderOrder

@[expose] public section

/-! The first WHIR combination uses the commitment answer, global values, and columns in statement order. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {x : List F}

def stack (m : Memory) (fp : F) (x : List F) : List SparseStatement :=
  globalStatements 24 19 17 liftTables (columnsAt m fp) (airPoint m fp) (airValues m fp)
    (publicPoint m fp) (evalMultilinearByEvals (x.map EF.ofBase) (publicPoint m fp))

def initialBatch (m : Memory) (fp : F) (x : List F) :=
  (commitmentAt m fp false).oodsConstraints ++ stack m fp x

def flatten (l : List SparseStatement) := l.flatMap fun s => values s.values

theorem flatten_append (l r : List SparseStatement) :
    flatten (l ++ r) = flatten l ++ flatten r := List.flatMap_append

def counters : List EF := [EF.ofBase (natToF 0), EF.ofBase (natToF (2 ^ 17 - 1))]

theorem table_values (n : ℕ) (z sc : List EF) (base : ℕ) (t : Table) (h : ℕ)
    (known : List (ℕ × EF)) (vs : List EF) :
    flatten (tableStatements n 17 z sc base (t, h) known vs) =
      (if t.name == "execution" then counters else []) ++
        values (valuesAt known (base >>> h)) ++ airOrder t vs := by
  have shift (p : List EF) :
      flatten (if (indexed p).isEmpty then [] else
        [{ totalNumVariables := n, point := (lastN sc h).reverse,
           values := valuesAt (indexed p) (base >>> h), isNext := true }]) = p := by
    split
    · next hy =>
        have empty : p = [] := by simpa [indexed] using List.isEmpty_iff.mp hy
        subst p
        rfl
    · simp only [flatten, List.flatMap_cons, List.flatMap_nil, List.append_nil, indexed_values]
  rw [tableStatements, flatten_append, flatten_append, flatten_append, shift]
  unfold airOrder
  simp only [flatten, List.flatMap_cons, List.flatMap_nil, List.append_nil, indexed_values,
    List.append_assoc]
  split <;> rfl

theorem stack_eq :
    let c := columnsAt m fp
    let atTable := fun t : Table => tableOffset 19 17 liftTables t.name
    let chunk := fun t h (xs : List EF) (vs : List EF) =>
      tableStatements 24 17 c.gkrPoint (airPoint m fp) (atTable t) (t, h)
        ((tableKeys t).zip xs) vs
    stack m fp x =
      firstStatements 24 19 17 c (publicPoint m fp)
        (evalMultilinearByEvals (x.map EF.ofBase) (publicPoint m fp)) ++
      chunk executionTable 18 (execValues m fp) (rowCells m fp 4731 22) ++
      chunk extensionTable 17 (extValues m fp) (rowCells m fp 4759 42) ++
      chunk poseidonTable 14 (permValues m fp) (rowCells m fp 4786 110) := by
  obtain ⟨a, b, d⟩ := value_slices (m := m) (fp := fp)
  dsimp only
  rw [stack, globalStatements_eq, ← a, ← b, ← d]
  rfl

def registerValues (m : Memory) (fp : F) :=
  slots m fp 358 1 ++ slots m fp 360 18 ++ slots m fp 1018 2 ++
    slots m fp 688 20 ++ slots m fp 474 2 ++ slots m fp 481 16 ++
    slots m fp 1128 13 ++ slots m fp 798 29 ++ slots m fp 579 2 ++
    slots m fp 585 2 ++ slots m fp 588 16 ++ slots m fp 672 16 ++
    slots m fp 908 110

def fixedValues (m : Memory) (fp : F) :=
  [fieldAt m fp 44, fieldAt m fp 84, fieldAt m fp 81, fieldAt m fp 4816, fieldAt m fp 258] ++
    counters

set_option maxRecDepth 4096 in
theorem batch_values {opened : F → Prop} (post : Rec.Spec Poseidon.permute m opened fp)
    (input : cells m (cell m (fp + 2)) 8 = x) :
    flatten (initialBatch m fp x) = fixedValues m fp ++ registerValues m fp := by
  obtain ⟨_, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, _⟩ := post
  have ex := execution_order p2 p3
  have ext := extension_order p3 p4 p5 p6
  have pos := poseidon_order p7 p8 p9 p10 p11 p12 p13 p14
  unfold logupSlots at ex ext pos
  obtain ⟨a, b, c⟩ := air_order p14 p15
  rw [initialBatch, stack_eq, flatten_append, flatten_append, flatten_append, flatten_append,
    table_values, table_values, table_values, ex, ext, pos, a, b, c, ← public_value p16 p17 input]
  simp only [show (executionTable.name == "execution") = true from rfl,
    show (extensionTable.name == "execution") = false from rfl,
    show (poseidonTable.name == "execution") = false from rfl, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, registerValues, List.append_assoc]
  rfl

end ZkGuest.Reader
