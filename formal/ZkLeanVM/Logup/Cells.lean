module

public import ZkLeanVM.Air
public import ZkLeanVM.Logup.Bus

@[expose] public section

/-!
# The fractions are a bus of tuples

Each fraction of `allNums / allDens` is a numerator over `gamma` less a tuple's fingerprint, or
the padding `0 / 1` (`allNums_eq`, `allDens_eq`): the memory's cells `(row, value)`, the
bytecode's instructions, each table's precompile bus and each row of each of its lookups. A
fingerprint is the tuple's multilinear extension at `beta`, the tuple padded to 16 entries with
its domain separator last (`fingerPrint_eq`).

So if the fractions add up to zero, no denominator is zero and neither `gamma` nor a coordinate
of `beta` is bad, the bus is balanced: for every tuple, the numerators of the cells with that
tuple add up to zero (`fractions_balanced`).
-/

namespace ZkLeanVM.Logup

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air Finset

/-! ## Cells -/

/-- A cell of the fractions' table: a numerator and a tuple, or padding. -/
abbrev Cell := Option (EF × List EF)

/-- A cell's numerator: zero for padding. -/
def Cell.num (c : Cell) : EF := (c.map (·.1)).getD 0

variable (gamma : EF) (beta : List EF)

/-- A cell's denominator: one for padding. -/
def Cell.den : Cell → EF
  | some c => gamma - evalMultilinearByEvals c.2 beta
  | none => 1

theorem fracSum_cells : ∀ cells : List Cell,
    fracSum (cells.map Cell.num) (cells.map (Cell.den gamma beta))
      = ((cells.filterMap id).map fun c =>
          c.1 * (gamma - evalMultilinearByEvals c.2 beta)⁻¹).sum
  | [] => by simp [fracSum, sum_eq]
  | none :: cells => by
    rw [List.map_cons, List.map_cons, fracSum_cons, fracSum_cells cells]
    simp [Cell.num]
  | some c :: cells => by
    rw [List.map_cons, List.map_cons, fracSum_cons, fracSum_cells cells]
    simp [Cell.num, Cell.den]

/-- A bus is balanced: for every tuple, the numerators of the cells with that tuple add up to
zero. -/
def Balanced (real : List (EF × List EF)) : Prop :=
  ∀ v : List EF, ∑ i : Fin real.length with real[i].2 = v, real[i].1 = 0

/-- **A table of cells whose fractions add up to zero is a balanced bus**, no denominator being
zero and no challenge bad. -/
theorem cells_balanced {cells : List Cell}
    (hden : ∀ d ∈ cells.map (Cell.den gamma beta), d ≠ 0)
    (hsum : fracSum (cells.map Cell.num) (cells.map (Cell.den gamma beta)) = 0)
    (hgamma : gamma ∉ busGammaBad (fun i : Fin (cells.filterMap id).length =>
      (cells.filterMap id)[i].1) (fun i => (cells.filterMap id)[i].2) beta.length)
    (hbeta : BusAvoids (fun i : Fin (cells.filterMap id).length => (cells.filterMap id)[i].1)
      (fun i => (cells.filterMap id)[i].2) gamma [] beta) (v : List EF) :
    ∑ i : Fin (cells.filterMap id).length with (cells.filterMap id)[i].2 = v,
      (cells.filterMap id)[i].1 = 0 := by
  refine bus_balanced (fun i => ?_) ?_ hgamma hbeta v
  · obtain ⟨a, ha, haeq⟩ := List.mem_filterMap.mp
      (List.getElem_mem (l := cells.filterMap id) i.isLt)
    have hmem : some (cells.filterMap id)[i] ∈ cells := haeq ▸ ha
    exact hden _ (List.mem_map_of_mem (f := Cell.den gamma beta) hmem)
  · rw [fracSum_cells] at hsum
    rw [← hsum]
    exact Fin.sum_univ_fun_getElem (cells.filterMap id)
      (fun c => c.1 * (gamma - evalMultilinearByEvals c.2 beta)⁻¹)

/-! ## A fingerprint is a tuple's extension -/

theorem length_evalEq (pt : List EF) : (evalEq pt).length = 2 ^ pt.length := by
  have h : ∀ (pt init : List EF),
      (pt.foldl (fun out p => out.flatMap fun v => [v * (1 - p), v * p]) init).length
        = init.length * 2 ^ pt.length := by
    intro pt
    induction pt with
    | nil => intro init; simp
    | cons p pt ih =>
      intro init
      rw [List.foldl_cons, ih, length_flatMap_const _ 2 init (by simp), List.length_cons, pow_succ]
      ring
  simpa [evalEq] using h pt [1]

/-- A tuple padded to 16 entries, its domain separator last. -/
def pad16 (data : List EF) (ds : EF) : List EF :=
  data ++ List.replicate (15 - data.length) 0 ++ [ds]

theorem dotProduct_take (B u : List EF) :
    Verifier.dotProduct (B.take u.length) u = Verifier.dotProduct B u := by
  have := dotProduct_append u B []
  rw [List.append_nil, dotProduct_nil_right, add_zero] at this
  exact this.symm

theorem getLastD_evalEq {beta : List EF} (hbeta : beta.length = 4) :
    (evalEq beta).getLastD 0 = (evalEq beta).getD 15 0 := by
  have hlen := length_evalEq beta
  rw [hbeta] at hlen
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlen]
  rfl

/-- **A fingerprint is the padded tuple's extension at `beta`.** -/
theorem fingerPrint_eq {beta : List EF} (hbeta : beta.length = 4) (data : List EF)
    (hdata : data.length ≤ 15) (ds : EF) :
    fingerPrint ds data (evalEq beta) = evalMultilinearByEvals (pad16 data ds) beta := by
  rw [← dotProduct_evalEq beta _ (by simp [pad16, hbeta]; omega), pad16, List.append_assoc,
    dotProduct_append, dotProduct_take, dotProduct_drop_zeros, dotProduct_drop_cons,
    dotProduct_nil_right, fingerPrint, getLastD_evalEq hbeta,
    show data.length + (15 - data.length) = 15 by omega]
  ring

/-! ## The cells of the fractions -/

variable (W : Witness)

/-- The memory's cells: `-multiplicity` over the tuple `(row, value)` under separator 1. -/
def memoryCells (logMemory : ℕ) : List Cell :=
  (List.range (2 ^ logMemory)).map fun row =>
    some (-(W.memoryAcc.getD row 0), pad16 [EF.ofBase (natToF row), W.memory.getD row 0] 1)

/-- An instruction's tuple: its 16 fields, its index added at 12 and the separator 2 at 15. -/
def bytecodeTuple (bytecode : List F) (row : ℕ) : List EF :=
  List.zipWith (· + ·) (((bytecode.map EF.ofBase).drop (row * 16)).take 16)
    (List.replicate 12 0 ++ [EF.ofBase (natToF row), 0, 0, EF.ofBase 2])

/-- The bytecode's cells: `-multiplicity` over the instruction's tuple. -/
def bytecodeCells (bytecode : List F) (lb : ℕ) : List Cell :=
  (List.range (2 ^ lb)).map fun row =>
    some (-(W.bytecodeAcc.getD row 0), bytecodeTuple bytecode row)

/-- A table's cells: its precompile bus's rows, `ptup` their tuples, then one cell with
numerator 1 for each row of each lookup. -/
def tableCells (ptup : ℕ → List EF) (x : Table × ℕ) (w : TableWitness) : List Cell :=
  ((List.range (2 ^ x.2)).map fun row => some (w.pnum.getD row 0, ptup row))
    ++ (busTerms x.1.buses.tail).flatMap fun y => (List.range (2 ^ x.2)).map fun row =>
      some ((1 : EF), pad16 ((lookupData y.1 y.2 w.cols).map fun d => d.1 + d.2.getD row 0)
        (EF.ofBase (natToF y.1.domainSep)))

/-- All the cells, laid out as the fractions are. `ptup` gives the tuple of each row of each
table's precompile bus. -/
def allCells (ptup : Table × ℕ → ℕ → List EF) (logMemory lb lbPad nVars : ℕ) (bytecode : List F)
    (sorted : List (Table × ℕ)) : List Cell :=
  memoryCells W logMemory
    ++ (bytecodeCells W bytecode lb ++ List.replicate (2 ^ lbPad - 2 ^ lb) none)
    ++ sorted.flatMap (fun x => tableCells (ptup x) x (W.table x.1.name))
    ++ List.replicate (2 ^ nVars - sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad)) none

theorem map_eq_range {α : Type} (l : List EF) (f : EF → α) {n : ℕ} (h : l.length = n) :
    l.map f = (List.range n).map fun i => f (l.getD i 0) := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map] at h1
  simp [List.getD, h1]

theorem eq_range (l : List EF) {n : ℕ} (h : l.length = n) :
    l = (List.range n).map fun i => l.getD i 0 := by
  simpa using map_eq_range l id h

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The numerators are the cells'. -/
theorem allNums_eq (ptup : Table × ℕ → ℕ → List EF) {logMemory lb lbPad nVars : ℕ}
    (bytecode : List F) {sorted : List (Table × ℕ)} (hacc : W.memoryAcc.length = 2 ^ logMemory)
    (hbacc : W.bytecodeAcc.length = 2 ^ lb)
    (hpnum : ∀ x ∈ sorted, (W.table x.1.name).pnum.length = 2 ^ x.2) :
    allNums W logMemory lb lbPad nVars sorted
      = (allCells W ptup logMemory lb lbPad nVars bytecode sorted).map Cell.num := by
  have htable : ∀ x ∈ sorted, tableNums x (W.table x.1.name)
      = (tableCells (ptup x) x (W.table x.1.name)).map Cell.num := by
    intro x hx
    rw [tableNums, tableCells, List.map_append, List.map_map, List.map_flatMap]
    congr 1
    · exact (eq_range _ (hpnum x hx)).trans
        (List.map_congr_left fun row _ => by simp [Cell.num])
    · refine flatMap_congr' fun y _ => ?_
      simp [Cell.num, Function.comp_def]
  rw [allNums, allCells, List.map_append, List.map_append, List.map_append, List.map_append,
    List.map_flatMap, flatMap_congr' htable, memoryCells, bytecodeCells, List.map_map,
    List.map_map, map_eq_range _ (fun a => -a) hacc, map_eq_range _ (fun a => -a) hbacc]
  simp [Cell.num, Function.comp_def]

/-- **The denominators are the cells'**: `gamma` less the tuple's extension at `beta`. -/
theorem allDens_eq (ptup : Table × ℕ → ℕ → List EF) {beta : List EF} (hbeta : beta.length = 4)
    {logMemory lb lbPad nVars : ℕ} {bytecode : List F} (hbytecode : bytecode.length = 2 ^ (lb + 4))
    {sorted : List (Table × ℕ)}
    (hpden : ∀ x ∈ sorted, (W.table x.1.name).pden.length = 2 ^ x.2
      ∧ ∀ row < 2 ^ x.2, (W.table x.1.name).pden.getD row 0
          = gamma - evalMultilinearByEvals (ptup x row) beta)
    (hcols : ∀ x ∈ sorted, ∀ b ∈ x.1.buses.tail, b.cols.length ≤ 15) :
    allDens gamma (evalEq beta) W logMemory lb lbPad nVars bytecode sorted
      = (allCells W ptup logMemory lb lbPad nVars bytecode sorted).map (Cell.den gamma beta) := by
  have hE := length_evalEq beta
  rw [hbeta] at hE
  -- the memory
  have hmem : memoryDens gamma (evalEq beta) W logMemory
      = (memoryCells W logMemory).map (Cell.den gamma beta) := by
    rw [memoryDens, memoryCells, List.map_map]
    refine List.map_congr_left fun row hrow => ?_
    have hidx : (indexTable logMemory).getD row 0 = EF.ofBase (natToF row) := by
      simp [indexTable, List.getD, List.mem_range.mp hrow]
    simp only [List.map_cons, List.map_nil, hidx, zero_add, Function.comp_apply, Cell.den]
    rw [fingerPrint_eq hbeta _ (by simp)]
  -- the bytecode
  have hbc : bytecodeDens gamma (evalEq beta) bytecode lb
      = (bytecodeCells W bytecode lb).map (Cell.den gamma beta) := by
    rw [bytecodeDens, bytecodeCells, List.map_map]
    refine List.map_congr_left fun row hrow => ?_
    have hrow := List.mem_range.mp hrow
    have hchunk : (((bytecode.map EF.ofBase).drop (row * 16)).take 16).length = 16 := by
      have h16 : (2 : ℕ) ^ (lb + 4) = 2 ^ lb * 16 := by rw [pow_add]; norm_num
      rw [List.length_take, List.length_drop, List.length_map, hbytecode, h16]
      omega
    simp only [Function.comp_apply, Cell.den, bytecodeTuple]
    rw [← dotProduct_evalEq beta _ (by simp [hchunk, hbeta])]
    have hadd : ∀ (B u v : List EF), u.length = v.length →
        Verifier.dotProduct B (List.zipWith (· + ·) u v)
          = Verifier.dotProduct B u + Verifier.dotProduct B v := by
      intro B
      induction B with
      | nil => intro u v _; simp [dotProduct_nil_left]
      | cons b B ih =>
        intro u v huv
        cases u with
        | nil =>
          obtain rfl : v = [] := List.length_eq_zero_iff.mp huv.symm
          simp [dotProduct_nil_right]
        | cons x u =>
          cases v with
          | nil => simp at huv
          | cons y v =>
            rw [List.zipWith_cons_cons, dotProduct_cons, dotProduct_cons, dotProduct_cons,
              ih u v (by simpa using huv)]
            ring
    have hdelta : Verifier.dotProduct (evalEq beta)
          (List.replicate 12 0 ++ [EF.ofBase (natToF row), 0, 0, EF.ofBase 2])
        = EF.ofBase (natToF row) * (evalEq beta).getD 12 0
          + (evalEq beta).getLastD 0 * EF.ofBase 2 := by
      have h := dotProduct_drop_zeros (evalEq beta) [EF.ofBase (natToF row), 0, 0, EF.ofBase 2]
        12 0
      rw [List.drop_zero] at h
      rw [h, dotProduct_drop_cons, dotProduct_drop_cons, dotProduct_drop_cons,
        dotProduct_drop_cons, dotProduct_nil_right, getLastD_evalEq hbeta]
      ring
    rw [hadd _ _ _ (by simp [hchunk]), hdelta]
    ring
  -- the tables
  have htable : ∀ x ∈ sorted, tableDens gamma (evalEq beta) x (W.table x.1.name)
      = (tableCells (ptup x) x (W.table x.1.name)).map (Cell.den gamma beta) := by
    intro x hx
    obtain ⟨hlen, hrows⟩ := hpden x hx
    rw [tableDens, tableCells, List.map_append, List.map_map, List.map_flatMap]
    congr 1
    · exact (eq_range _ hlen).trans (List.map_congr_left fun row hrow => by
        simpa [Cell.den] using hrows row (List.mem_range.mp hrow))
    · refine flatMap_congr' fun y hy => ?_
      have hb : y.1 ∈ x.1.buses.tail := by
        simp only [busTerms, List.mem_flatMap, List.mem_map] at hy
        obtain ⟨b, hb, _, _, rfl⟩ := hy
        exact hb
      have hdata : (lookupData y.1 y.2 (W.table x.1.name).cols).length ≤ 15 := by
        have h15 := hcols x hx y.1 hb
        simp only [lookupData, List.length_map, List.length_zipIdx, Bus.columnsAt]
        split
        · simp
        · next first rest heq =>
          rw [heq] at h15
          simpa using h15
      rw [lookupDens, List.map_map]
      refine List.map_congr_left fun row _ => ?_
      simp only [Function.comp_apply, Cell.den]
      rw [fingerPrint_eq hbeta _ (by simpa using hdata)]
  rw [allDens, allCells, List.map_append, List.map_append, List.map_append, List.map_append,
    List.map_flatMap, flatMap_congr' htable, hmem, hbc]
  simp [Cell.den]

/-- **The fractions are a balanced bus**, if they add up to zero, no denominator is zero and
neither `gamma` nor a coordinate of `beta` is bad: for every tuple, the numerators of the cells
with that tuple add up to zero. -/
theorem fractions_balanced (ptup : Table × ℕ → ℕ → List EF) {beta : List EF}
    (hbeta : beta.length = 4) {logMemory lb lbPad nVars : ℕ} {bytecode : List F}
    (hbytecode : bytecode.length = 2 ^ (lb + 4)) {sorted : List (Table × ℕ)}
    (hacc : W.memoryAcc.length = 2 ^ logMemory) (hbacc : W.bytecodeAcc.length = 2 ^ lb)
    (hpnum : ∀ x ∈ sorted, (W.table x.1.name).pnum.length = 2 ^ x.2)
    (hpden : ∀ x ∈ sorted, (W.table x.1.name).pden.length = 2 ^ x.2
      ∧ ∀ row < 2 ^ x.2, (W.table x.1.name).pden.getD row 0
          = gamma - evalMultilinearByEvals (ptup x row) beta)
    (hcols : ∀ x ∈ sorted, ∀ b ∈ x.1.buses.tail, b.cols.length ≤ 15)
    (hden : ∀ d ∈ allDens gamma (evalEq beta) W logMemory lb lbPad nVars bytecode sorted, d ≠ 0)
    (hsum : fracSum (allNums W logMemory lb lbPad nVars sorted)
      (allDens gamma (evalEq beta) W logMemory lb lbPad nVars bytecode sorted) = 0) :
    let real := (allCells W ptup logMemory lb lbPad nVars bytecode sorted).filterMap id
    gamma ∉ busGammaBad (fun i : Fin real.length => real[i].1) (fun i => real[i].2) beta.length →
    BusAvoids (fun i : Fin real.length => real[i].1) (fun i => real[i].2) gamma [] beta →
    ∀ v : List EF, ∑ i : Fin real.length with real[i].2 = v, real[i].1 = 0 := by
  intro real hgamma hbetaAv v
  rw [allDens_eq gamma W ptup hbeta hbytecode hpden hcols] at hden hsum
  rw [allNums_eq W ptup bytecode hacc hbacc hpnum] at hsum
  exact cells_balanced gamma beta hden hsum hgamma hbetaAv v

end ZkLeanVM.Logup
