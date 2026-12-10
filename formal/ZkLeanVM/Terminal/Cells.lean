module

public import ZkLeanVM.Terminal.Piop
public import ZkLeanVM.Vm.Link

@[expose] public section

/-!
# The terminal proof's fractions are the bus's cells

The fractions of all rows of a section are, in another order, the fractions of the cells the
plain proof's LogUp sums (`Logup/Cells.lean`): the memory's 8 cells a row are the memory's cells
(`memory_fractions`), the bytecode's 8 a row the instructions' (`bytecode_fractions`), and a
table's are its precompile bus's and its lookups' (`table_fractions`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup ZkLeanVM.Vm

/-! ## Orders -/

theorem perm_transpose {ρ υ α : Type} (rs : List ρ) (ys : List υ) (b : υ → ρ → α) :
    (rs.flatMap fun r => ys.map (b · r)).Perm (ys.flatMap fun y => rs.map (b y)) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_bind, ← Multiset.coe_bind]
  simp_rw [← Multiset.map_coe]
  exact Multiset.bind_map_comm _ _

theorem flatMap_grid {α : Type} (g : ℕ → α) (n : ℕ) : ∀ m : ℕ,
    ((List.range m).flatMap fun k => (List.range n).map fun r => g (k * n + r))
      = (List.range (m * n)).map g
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_grid g n m, Nat.succ_mul, List.range_add,
      List.map_append]
    simp

/-- The rows of 8 cells are the cells, in another order. -/
theorem perm_grid {α : Type} (g : ℕ → α) (m n : ℕ) :
    ((List.range n).flatMap fun r => (List.range m).map fun k => g (k * n + r)).Perm
      ((List.range (m * n)).map g) := by
  rw [← flatMap_grid g n m]
  exact perm_transpose (List.range n) (List.range m) fun k r => g (k * n + r)

theorem perm_flatMap_cons {ρ α : Type} (a : ρ → α) (f : ρ → List α) : ∀ rs : List ρ,
    (rs.flatMap fun r => a r :: f r).Perm (rs.map a ++ rs.flatMap f)
  | [] => List.Perm.refl _
  | r :: rs => by
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    refine List.Perm.cons _ (((perm_flatMap_cons a f rs).append_left (f r)).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- A table's rows, each a cell and its lookups, are the column of cells and each lookup's
column. -/
theorem perm_rows {ρ υ α : Type} (rs : List ρ) (ys : List υ) (a : ρ → α) (b : υ → ρ → α) :
    (rs.flatMap fun r => a r :: ys.map (b · r)).Perm
      (rs.map a ++ ys.flatMap fun y => rs.map (b y)) :=
  (perm_flatMap_cons a _ rs).trans ((perm_transpose rs ys b).append_left _)

/-! ## Fractions -/

variable (gamma : EF)

/-- A cell's fraction. -/
def cellFrac (beta : List EF) (c : EF × List EF) : EF × EF :=
  (c.1, gamma - evalMultilinearByEvals c.2 beta)

/-- The fractions of all rows of a section. -/
def Section.allFractions (s : Section) (w : TableWitness) (betaEq : List EF) : List (EF × EF) :=
  (List.range (2 ^ s.logRows)).flatMap fun r =>
    s.fractions (s.rowFlat w r) (s.rowNext w r) gamma betaEq

theorem Section.rowFlat_getD (s : Section) (w : TableWitness) (r : ℕ) {i : ℕ} (hi : i < s.nFlat) :
    (s.rowFlat w r).getD i 0 = (w.cols i).getD r 0 := by
  simp [Section.rowFlat, List.getD_eq_getElem?_getD, hi]

theorem filterMap_some {α β : Type} (l : List α) (f : α → β) :
    (l.map fun x => some (f x)).filterMap id = l.map f := by
  induction l with
  | nil => rfl
  | cons x l _ => simp

theorem const_one : const 1 = 1 := rfl

/-! ## The memory -/

theorem memory_fractions {s : Section} {w : TableWitness} {W : Witness} {beta : List EF}
    (hbeta : beta.length = 4) {logMemory : ℕ} (hlm : 3 ≤ logMemory) (hkind : s.kind = 0)
    (htable : s.table = none) (hrows : s.logRows = logMemory - 3)
    (hval : ∀ k < 8, ∀ r < 2 ^ s.logRows,
      (w.cols (2 * k)).getD r 0 = W.memory.getD (k * 2 ^ s.logRows + r) 0)
    (hacc : ∀ k < 8, ∀ r < 2 ^ s.logRows,
      (w.cols (2 * k + 1)).getD r 0 = W.memoryAcc.getD (k * 2 ^ s.logRows + r) 0)
    (hidx : ∀ r < 2 ^ s.logRows, (w.cols 16).getD r 0 = EF.ofBase (natToF r)) :
    (s.allFractions gamma w (evalEq beta)).Perm
      (((memoryCells W logMemory).filterMap id).map (cellFrac gamma beta)) := by
  have hpow : 2 ^ logMemory = 8 * 2 ^ s.logRows := by
    rw [hrows, show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]
    congr 1
    omega
  have hflat : 17 ≤ s.nFlat := by simp [Section.nFlat, Section.sourceColumns, htable, hkind]
  rw [memoryCells, filterMap_some, List.map_map, hpow]
  refine List.Perm.trans (List.Perm.of_eq ?_) (perm_grid _ 8 (2 ^ s.logRows))
  refine flatMap_congr' fun r hr => ?_
  have hr := List.mem_range.mp hr
  simp only [Section.fractions, htable, hkind, ↓reduceIte, Section.sourceColumns]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.mp hk
  rw [s.rowFlat_getD w r (by omega), s.rowFlat_getD w r (by omega), s.rowFlat_getD w r (by omega),
    hacc k hk r hr, hval k hk r hr, hidx r hr]
  simp only [Function.comp, cellFrac]
  rw [← fingerPrint_eq hbeta _ (by simp), fingerPrint, getLastD_evalEq hbeta,
    dotProduct_eq_sum_range _ _ 2 rfl, ofBase_natToF_add, const_one]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.getD_cons_zero, List.getD_cons_succ, const]
  refine Prod.ext (by simp) ?_
  show _ = _
  ring

/-! ## The bytecode -/

theorem bytecode_fractions {s : Section} {w : TableWitness} {W : Witness} {beta : List EF}
    (hbeta : beta.length = 4) {lb : ℕ} (hlb : 3 ≤ lb) {bytecode : List F}
    (hbc : bytecode.length = 2 ^ (lb + 4)) (hkind : s.kind ≠ 0) (htable : s.table = none)
    (hrows : s.logRows = lb - 3)
    (hfp : ∀ k < 8, ∀ r < 2 ^ s.logRows, (w.cols (13 * k)).getD r 0
      = evalMultilinearByEvals
          (((bytecode.map EF.ofBase).drop ((k * 2 ^ s.logRows + r) * 16)).take 16) beta)
    (hacc : ∀ k < 8, ∀ r < 2 ^ s.logRows,
      (w.cols (13 * k + 12)).getD r 0 = W.bytecodeAcc.getD (k * 2 ^ s.logRows + r) 0)
    (hidx : ∀ r < 2 ^ s.logRows, (w.cols 104).getD r 0 = EF.ofBase (natToF r)) :
    (s.allFractions gamma w (evalEq beta)).Perm
      (((bytecodeCells W bytecode lb).filterMap id).map (cellFrac gamma beta)) := by
  have hpow : 2 ^ lb = 8 * 2 ^ s.logRows := by
    rw [hrows, show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]
    congr 1
    omega
  have hflat : 105 ≤ s.nFlat := by simp [Section.nFlat, Section.sourceColumns, htable, hkind]
  rw [bytecodeCells, filterMap_some, List.map_map, hpow]
  refine List.Perm.trans (List.Perm.of_eq ?_) (perm_grid _ 8 (2 ^ s.logRows))
  refine flatMap_congr' fun r hr => ?_
  have hr := List.mem_range.mp hr
  simp only [Section.fractions, htable, hkind, ↓reduceIte, Section.sourceColumns]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.mp hk
  rw [s.rowFlat_getD w r (by omega), s.rowFlat_getD w r (by omega), s.rowFlat_getD w r (by omega),
    hacc k hk r hr, hfp k hk r hr, hidx r hr]
  have hlen : (((bytecode.map EF.ofBase).drop ((k * 2 ^ s.logRows + r) * 16)).take 16).length
      = 16 := by
    have : 2 ^ (lb + 4) = 16 * 2 ^ lb := by rw [pow_add]; ring
    have hk7 : k * 2 ^ s.logRows ≤ 7 * 2 ^ s.logRows := Nat.mul_le_mul_right _ (by omega)
    rw [List.length_take, List.length_drop, List.length_map, hbc, this, hpow]
    omega
  have hadd : (fun a b : EF => a + b) = fun a b => 1 * a + 1 * b := by
    funext a b
    ring
  have htail : List.replicate 12 (0 : EF)
      ++ [EF.ofBase (natToF (k * 2 ^ s.logRows + r)), 0, 0, EF.ofBase 2]
      = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, EF.ofBase (natToF (k * 2 ^ s.logRows + r)), 0, 0,
        EF.ofBase 2] := rfl
  simp only [Function.comp, cellFrac, bytecodeTuple]
  rw [hadd, evalML_zipWith 1 1 beta _ _ (by rw [hlen]; simp), htail,
    ← dotProduct_evalEq beta [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] (by simp [hbeta]),
    dotProduct_eq_sum_range _ _ 16 rfl, ofBase_natToF_add]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.getD_cons_zero, List.getD_cons_succ, const]
  refine Prod.ext (by simp) ?_
  show _ = _
  have h2 : EF.ofBase (natToF 2) = EF.ofBase 2 := rfl
  rw [h2]
  ring

/-! ## A table -/

theorem filterMap_flatMap_some {υ ρ β : Type} (rs : List ρ) (f : υ → ρ → β) : ∀ l : List υ,
    (l.flatMap fun y => rs.map fun r => some (f y r)).filterMap id = l.flatMap fun y => rs.map (f y)
  | [] => rfl
  | y :: l => by
    rw [List.flatMap_cons, List.filterMap_append, filterMap_some, filterMap_flatMap_some rs f l,
      List.flatMap_cons]

theorem lookup_tail (i : ℕ) (flat : List EF) (cols : ℕ → List EF) (r : ℕ) :
    ∀ (rest : List ℕ) (n : ℕ), 1 ≤ n →
      (∀ c ∈ rest, flat.getD (c + i) 0 = (cols (c + i)).getD r 0) →
      ((rest.zipIdx n).map fun (c, k) =>
          if k = 0 then flat.getD c 0 + const i else flat.getD (c + i) 0)
        = ((((rest.map (· + i)).zipIdx n).map fun (c, k) =>
            ((if k = 0 then EF.ofBase (natToF i) else 0 : EF), cols c)).map fun d =>
              d.1 + d.2.getD r 0)
  | [], _, _, _ => rfl
  | c :: rest, n, hn, h => by
    have ih := lookup_tail i flat cols r rest (n + 1) (by omega)
      fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    simp only [List.map_cons, List.zipIdx_cons, ih, show n ≠ 0 by omega, ↓reduceIte,
      h c List.mem_cons_self, zero_add]

/-- A lookup's tuple at a row, as the terminal proof writes it, is the plain proof's. -/
theorem lookup_data (b : Bus) (i : ℕ) (flat : List EF) (cols : ℕ → List EF) (r : ℕ)
    (h : ∀ c ∈ b.columnsAt i, flat.getD c 0 = (cols c).getD r 0) :
    (b.cols.zipIdx.map fun (c, k) => if k = 0 then flat.getD c 0 + const i else flat.getD (c + i) 0)
      = (lookupData b i cols).map fun d => d.1 + d.2.getD r 0 := by
  unfold lookupData
  unfold Bus.columnsAt at h ⊢
  cases hc : b.cols with
  | nil => rfl
  | cons first rest =>
    simp only [hc] at h
    have ht := lookup_tail i flat cols r rest 1 (Nat.le_refl 1) fun c hc' =>
      h (c + i) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc', rfl⟩))
    rw [List.zipIdx_cons, List.map_cons, List.zipIdx_cons, List.map_cons, List.map_cons]
    refine congrArg₂ List.cons ?_ ht
    show flat.getD first 0 + const i = EF.ofBase (natToF i) + (cols first).getD r 0
    rw [h first List.mem_cons_self, add_comm]
    rfl

theorem length_columnsAt (b : Bus) (i : ℕ) : (b.columnsAt i).length = b.cols.length := by
  unfold Bus.columnsAt
  cases b.cols <;> simp

theorem Section.take_rowFlat {s : Section} {w Wt : TableWitness} {t : Table} {r : ℕ}
    (htable : s.table = some t)
    (hcols : ∀ c < t.nColumns, (w.cols c).getD r 0 = (Wt.cols c).getD r 0) :
    (s.rowFlat w r).take t.nColumns = flatRow Wt t r := by
  have hnf : s.nFlat = t.nColumns + 5 * s.groups.length := by
    simp [Section.nFlat, Section.sourceColumns, htable]
  rw [Section.rowFlat, ← List.map_take, List.take_range, hnf,
    Nat.min_eq_left (Nat.le_add_right _ _), flatRow]
  exact List.map_congr_left fun c hc => hcols c (List.mem_range.mp hc)

theorem Section.rowNext_eq {s : Section} {w Wt : TableWitness} {t : Table} {r : ℕ}
    (htable : s.table = some t)
    (hnext : ∀ c < t.nShift, (w.next c).getD r 0 = (Wt.next c).getD r 0) :
    s.rowNext w r = nextRow Wt t r := by
  rw [Section.rowNext, show s.nShift = t.nShift by simp [Section.nShift, htable], nextRow]
  exact List.map_congr_left fun c hc => hnext c (List.mem_range.mp hc)

theorem table_fractions {s : Section} {w Wt : TableWitness} {beta : List EF}
    (hbeta : beta.length = 4) {t : Table} (ht : t ∈ tables) {h : ℕ} (htable : s.table = some t)
    (hrows : s.logRows = h) (hbuses : t.buses.filter (!·.cols.isEmpty) = t.buses.tail)
    (hlen : ∀ b ∈ t.buses.tail, b.cols.length ≤ 15)
    (hread : ∀ y ∈ busTerms t.buses.tail, ∀ c ∈ y.1.columnsAt y.2, c < t.nColumns)
    (hcols : ∀ c < t.nColumns, ∀ r < 2 ^ h, (w.cols c).getD r 0 = (Wt.cols c).getD r 0)
    (hnext : ∀ c < t.nShift, ∀ r < 2 ^ h, (w.next c).getD r 0 = (Wt.next c).getD r 0)
    (hpnum : ∀ r < 2 ^ h, Wt.pnum.getD r 0
      = (if t.pushes then 1 else 0 - 1) * (rowVals (evalEq beta) Wt t r).getD 0 0)
    {ptup' : ℕ → List EF} (hptup : ∀ r, ptup' r = busTuple t (flatRow Wt t r) (nextRow Wt t r)) :
    (s.allFractions gamma w (evalEq beta)).Perm
      (((tableCells ptup' (t, h) Wt).filterMap id).map (cellFrac gamma beta)) := by
  have hys : (tableCells ptup' (t, h) Wt).filterMap id
      = (List.range (2 ^ h)).map (fun row => (Wt.pnum.getD row 0, ptup' row))
        ++ (busTerms t.buses.tail).flatMap fun y => (List.range (2 ^ h)).map fun row =>
          ((1 : EF), pad16 ((lookupData y.1 y.2 Wt.cols).map fun d => d.1 + d.2.getD row 0)
            (EF.ofBase (natToF y.1.domainSep))) := by
    rw [tableCells, List.filterMap_append, filterMap_some, filterMap_flatMap_some]
  have hperm := perm_rows (List.range (2 ^ h))
    (busTerms t.buses.tail) (fun r => cellFrac gamma beta (Wt.pnum.getD r 0, ptup' r))
    (fun y r => cellFrac gamma beta ((1 : EF),
      pad16 ((lookupData y.1 y.2 Wt.cols).map fun d => d.1 + d.2.getD r 0)
        (EF.ofBase (natToF y.1.domainSep))))
  rw [hys, List.map_append, List.map_map, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]
  refine List.Perm.trans (List.Perm.of_eq ?_) hperm
  rw [Section.allFractions, hrows]
  refine flatMap_congr' fun r hr => ?_
  have hr := List.mem_range.mp hr
  have hnf : s.nFlat = t.nColumns + 5 * s.groups.length := by
    simp [Section.nFlat, Section.sourceColumns, htable]
  have hflat : (s.rowFlat w r).take t.nColumns = flatRow Wt t r :=
    Section.take_rowFlat htable fun c hc => hcols c hc r hr
  have hnx : s.rowNext w r = nextRow Wt t r :=
    Section.rowNext_eq htable fun c hc => hnext c hc r hr
  simp only [Section.fractions, htable, hflat, hnx, hbuses]
  refine congrArg₂ List.cons ?_ ?_
  · rw [cellFrac, hpnum r hr, hptup, ← (busTuple_spec ht _ _).2 beta hbeta]
    rfl
  · rw [busTerms, List.map_flatMap]
    refine flatMap_congr' fun b hb => ?_
    rw [List.map_map, List.range_eq_range']
    refine List.map_congr_left fun i hi => ?_
    have hdata := lookup_data b i (s.rowFlat w r) Wt.cols r fun c hc => by
      have hlt := hread (b, i) (List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨i, hi, rfl⟩⟩) c hc
      rw [s.rowFlat_getD w r (by omega), hcols c hlt r hr]
    simp only [Function.comp, cellFrac]
    rw [← fingerPrint_eq hbeta _ (by
      rw [List.length_map, lookupData, List.length_map, List.length_zipIdx, length_columnsAt]
      exact hlen b hb), ← hdata]
    rfl

end ZkLeanVM.Terminal
