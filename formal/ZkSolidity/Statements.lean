module

public import ZkSolidity.Dimensions
public import ZkSolidity.Whir

@[expose] public section

/-!
# The three arrays built by LeanVmGroupedExecution.buildStatements

A claim is kept with its section, in read order. Slices and helper statements
follow that order. Table columns are emitted in the fixed ABI order instead.
-/

namespace ZkSolidity.Statements

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

abbrev Claim := Section × List EF

def pointAt (point : List EF) (h : Nat) : List EF :=
  (point.drop (point.length - h)).reverse

def slice (n memoryLog : Nat) (point : List EF) (c : Claim) : Option SparseStatement :=
  let h := c.1.logRows
  let p := pointAt point h
  if c.1.kind = 0 then
    some { totalNumVariables := n, point := p, values := (List.range 8).flatMap fun j =>
      [(j, c.2.getD (2*j) 0), (8+j, c.2.getD (2*j+1) 0)] }
  else if c.1.kind = 1 then
    let start := (2 <<< memoryLog) >>> h
    some { totalNumVariables := n, point := p, values := (List.range 8).map fun j =>
      (start + j, c.2.getD (2*j+1) 0) }
  else none

def instruction (n code : Nat) (point beta : List EF) (c : Claim) : Option SparseStatement :=
  if c.1.kind = 1 then
    let h := c.1.logRows
    let start := (3 <<< (code + 4)) >>> (h + 4)
    some { totalNumVariables := n, point := pointAt point h ++ beta,
           values := (List.range 8).map fun j => (start + j, c.2.getD (2*j) 0) }
  else none

def helper (n : Nat) (point : List EF) (c : Claim) : SparseStatement :=
  let kind := c.1.kind
  let start := c.1.helperOffset >>> c.1.logRows
  { totalNumVariables := n, point := pointAt point c.1.logRows,
    values := (List.range (5 * Dimensions.groups kind)).map fun i =>
      (start + i, c.2.getD (Dimensions.helperStart kind + i) 0) }

def consecutive (start : Nat) (xs : List EF) : List (Nat × EF) :=
  xs.zipIdx.map fun (x, i) => (start + i, x)

def tableColumns (d : Dimensions) (n endingPc : Nat) (point : List EF) (cs : List Claim)
    (indexed : (Table × Nat) × Nat) : List SparseStatement :=
  let ((t,h),i) := indexed
  let offset := ((d.offsets.1.find? (·.1 == t.name)).map (·.2)).getD 0
  let (s, row) := (cs.find? (·.1.kind == 2 + i)).getD
    ({ kind := 0, table := none, logRows := 0, groups := [] }, [])
  let p := pointAt point h
  let base := offset >>> h
  let shifted := row.drop (t.nColumns + 5 * s.groups.length)
  let boundary : List SparseStatement :=
    if i = 0 then
      [{ totalNumVariables := n, point := [], values := [(offset, 0)] },
       { totalNumVariables := n, point := [],
         values := [(offset + (2 ^ h - 1), const endingPc)] }]
    else []
  let next : List SparseStatement :=
    if shifted.isEmpty then []
    else [{ totalNumVariables := n, point := p, values := consecutive base shifted, isNext := true }]
  boundary ++ next ++ [{ totalNumVariables := n, point := p,
                          values := consecutive base (row.take t.nColumns) }]

def build (d : Dimensions) (n endingPc : Nat) (rows : List (List EF)) (point beta : List EF)
    (initial fixed : List SparseStatement) : Whir.Groups :=
  let cs := d.helpers.1.zip rows
  let slices := cs.filterMap (slice n d.memoryLog point)
  let instructions := cs.filterMap (instruction n d.bytecodeLog point beta)
  let tables := d.heights.zipIdx.flatMap (tableColumns d n endingPc point cs)
  ⟨initial ++ slices ++ tables, fixed ++ instructions, cs.map (helper n point)⟩

private theorem helper_eq (n : Nat) (d : Dimensions) (point : List EF) (rows : List (List EF)) :
    (d.helpers.1.zip rows).map (helper n point) =
    (d.helpers.1.zip rows).map fun (s, row) =>
      let first := match s.table with | some t => t.nColumns | none => 16
      ({ totalNumVariables := n, point := naturalPoint point s.logRows,
         values := (List.range (5 * s.groups.length)).map fun i =>
           ((s.helperOffset >>> s.logRows) + i, row.getD (first + i) 0) } : SparseStatement) := by
  apply List.map_congr_left
  rintro ⟨s, row⟩ h
  have hc := (Dimensions.counts (List.of_mem_zip h).1).2
  simp only [helper, hc.1, hc.2]
  rfl

private theorem boundary (d : Dimensions) {t : Table} {h i : Nat}
    (mem : ((t, h), i) ∈ d.heights.zipIdx) : i = 0 ↔ (t.name == "execution") = true := by
  change ((t, h), i) ∈ [((executionTable, d.execution), 0),
    ((extensionTable, d.extension), 1), ((poseidonTable, d.poseidon), 2)] at mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨⟨rfl, _⟩, rfl⟩ | ⟨⟨rfl, _⟩, rfl⟩ | ⟨⟨rfl, _⟩, rfl⟩ <;> decide +kernel

set_option maxRecDepth 4096 in
theorem build_eq (d : Dimensions) (n : Nat) (rows : List (List EF)) (point beta : List EF)
    (initial fixed : List SparseStatement) :
    (build d n (2 ^ d.bytecodeLog - 1) rows point beta initial fixed).list =
      groupedStatements n d.memoryLog d.bytecodeLog (3 <<< (d.bytecodeLog+4)) d.helpers.1
        rows point beta d.heights initial fixed := by
  rw [build, Whir.Three.list, groupedStatements, d.max_heights, helper_eq]
  dsimp only
  congr 2
  · unfold slice
    simp only [Nat.shiftLeft_eq 2, pointAt, naturalPoint, lastN]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨⟨t,h⟩,i⟩ hi
  have pos : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have adjust : ∀ offset : Nat, offset + (2 ^ h - 1) = offset + 2 ^ h - 1 := by intro; omega
  simp only [tableColumns, d.offsetList_eq, boundary d hi, adjust, consecutive, pointAt, naturalPoint, lastN]

end ZkSolidity.Statements
