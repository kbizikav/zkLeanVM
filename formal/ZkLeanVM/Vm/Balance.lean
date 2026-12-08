module

public import ZkLeanVM.Logup.Cells
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-!
# The bus, row by row

A balanced bus, read as sums: for any set `X` of tuples, the numerators of the cells whose tuple
is in `X` add up to zero (`wsum_eq_zero`). The cells are the memory's rows, the bytecode's rows,
and for each row of each table its precompile bus's cell and one cell for each of its lookups
(`wsum_allCells`).

The numerators of the lookups are 1, so sums of them are natural numbers in the field, and the
field has characteristic `P`: natural numbers that add up to less than `P` and to zero in the
field are all zero (`natSum_zero`).
-/

namespace ZkLeanVM.Vm

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup Finset

instance : CharP F P := inferInstanceAs (CharP (ZMod P) P)

instance : CharP EF P := charP_of_injective_ringHom ofBaseHom.injective P

/-- Natural numbers that add up to less than `P`, and to zero in the field, are all zero. -/
theorem natSum_zero {ι : Type} (s : Finset ι) (n : ι → ℕ) (h : ∑ i ∈ s, (n i : EF) = 0)
    (hlt : ∑ i ∈ s, n i < P) : ∀ i ∈ s, n i = 0 := by
  rw [← Nat.cast_sum, CharP.cast_eq_zero_iff EF P] at h
  have h0 : ∑ i ∈ s, n i = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
  exact fun i hi => (Finset.sum_eq_zero_iff.mp h0) i hi

/-- A natural number below `P` is zero in the field only if it is zero. -/
theorem natCast_eq_zero {n : ℕ} (h : (n : EF) = 0) (hlt : n < P) : n = 0 :=
  Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff EF P n).mp h) hlt

open Classical in
/-- `a` if the tuple `t` is in `X`, else zero. -/
noncomputable def ind (X : List EF → Prop) (t : List EF) (a : EF) : EF := if X t then a else 0

theorem ind_pos {X : List EF → Prop} {t : List EF} (h : X t) (a : EF) : ind X t a = a := by
  simp [ind, h]

theorem ind_neg {X : List EF → Prop} {t : List EF} (h : ¬ X t) (a : EF) : ind X t a = 0 := by
  simp [ind, h]

/-- The numerators of the cells whose tuple is in `X`, added up. -/
noncomputable def wsum (X : List EF → Prop) (cs : List Cell) : EF :=
  (cs.map fun c => match c with
    | some c => ind X c.2 c.1
    | none => 0).sum

theorem wsum_append (X : List EF → Prop) (a b : List Cell) :
    wsum X (a ++ b) = wsum X a + wsum X b := by
  simp [wsum]

theorem wsum_replicate_none (X : List EF → Prop) (n : ℕ) : wsum X (List.replicate n none) = 0 := by
  simp [wsum]

theorem sum_map_range (f : ℕ → EF) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem wsum_range (X : List EF → Prop) (n : ℕ) (num : ℕ → EF) (tup : ℕ → List EF) :
    wsum X ((List.range n).map fun row => some (num row, tup row))
      = ∑ row ∈ range n, ind X (tup row) (num row) := by
  rw [wsum, List.map_map, sum_map_range]
  rfl

theorem wsum_filterMap (X : List EF → Prop) : ∀ cs : List Cell,
    wsum X cs = ((cs.filterMap id).map fun c => ind X c.2 c.1).sum
  | [] => rfl
  | none :: cs => by
    have := wsum_filterMap X cs
    simp only [wsum, List.map_cons, List.sum_cons, zero_add] at this ⊢
    simpa using this
  | some c :: cs => by
    have := wsum_filterMap X cs
    simp only [wsum, List.map_cons, List.sum_cons] at this ⊢
    simp [this]

/-- **On a balanced bus, the numerators of the cells whose tuple is in `X` add up to zero.** -/
theorem wsum_eq_zero {cs : List Cell} (h : Balanced (cs.filterMap id)) (X : List EF → Prop) :
    wsum X cs = 0 := by
  classical
  rw [wsum_filterMap, ← Fin.sum_univ_fun_getElem (cs.filterMap id) fun c => ind X c.2 c.1,
    ← Finset.sum_fiberwise_of_maps_to (s := univ)
      (t := univ.image fun i : Fin (cs.filterMap id).length => (cs.filterMap id)[i].2)
      (g := fun i => (cs.filterMap id)[i].2) fun i _ => mem_image_of_mem _ (mem_univ i)]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : X v
  · rw [← h v]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (cs.filterMap id)[(i : ℕ)].2 = v := (mem_filter.mp hi).2
    rw [hi', ind_pos hv]
    rfl
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : (cs.filterMap id)[(i : ℕ)].2 = v := (mem_filter.mp hi).2
    rw [hi', ind_neg hv]

/-! ## The cells, row by row -/

/-- The tuple of a lookup's cell on a row. -/
def lookupCell (y : Bus × ℕ) (w : TableWitness) (row : ℕ) : List EF :=
  pad16 ((lookupData y.1 y.2 w.cols).map fun d => d.1 + d.2.getD row 0)
    (EF.ofBase (natToF y.1.domainSep))

/-- A table's row on the bus: its precompile bus's cell, and one cell of numerator 1 for each of
its lookups. -/
noncomputable def rowSum (X : List EF → Prop) (ptup : ℕ → List EF) (x : Table × ℕ)
    (w : TableWitness) (row : ℕ) : EF :=
  ind X (ptup row) (w.pnum.getD row 0)
    + ((busTerms x.1.buses.tail).map fun y => ind X (lookupCell y w row) 1).sum

theorem sum_flatMap_range {α : Type} (f : α → ℕ → EF) (n : ℕ) : ∀ ys : List α,
    ((ys.flatMap fun y => (List.range n).map fun r => f y r)).sum
      = ∑ r ∈ range n, (ys.map fun y => f y r).sum
  | [] => by simp
  | y :: ys => by
    rw [List.flatMap_cons, List.sum_append, sum_flatMap_range f n ys, sum_map_range,
      ← Finset.sum_add_distrib]
    simp

theorem wsum_tableCells (X : List EF → Prop) (ptup : ℕ → List EF) (x : Table × ℕ)
    (w : TableWitness) :
    wsum X (tableCells ptup x w) = ∑ row ∈ range (2 ^ x.2), rowSum X ptup x w row := by
  rw [tableCells, wsum_append, wsum_range]
  simp only [rowSum, Finset.sum_add_distrib]
  congr 1
  rw [wsum, List.map_flatMap]
  simp only [List.map_map]
  exact sum_flatMap_range (fun y r => ind X (lookupCell y w r) 1) _ _

theorem wsum_flatMap (X : List EF → Prop) {α : Type} (f : α → List Cell) : ∀ l : List α,
    wsum X (l.flatMap f) = (l.map fun a => wsum X (f a)).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, wsum_append, wsum_flatMap X f l, List.map_cons, List.sum_cons]

/-- **The bus's sum, by rows**: the memory's, the bytecode's, and each table's. -/
theorem wsum_allCells (X : List EF → Prop) (W : Witness) (ptup : Table × ℕ → ℕ → List EF)
    (logMemory lb lbPad nVars : ℕ) (bytecode : List F) (sorted : List (Table × ℕ)) :
    wsum X (allCells W ptup logMemory lb lbPad nVars bytecode sorted)
      = (∑ row ∈ range (2 ^ logMemory),
          ind X (pad16 [EF.ofBase (natToF row), W.memory.getD row 0] 1)
            (-(W.memoryAcc.getD row 0)))
        + (∑ row ∈ range (2 ^ lb),
          ind X (bytecodeTuple bytecode row) (-(W.bytecodeAcc.getD row 0)))
        + (sorted.map fun x =>
            ∑ row ∈ range (2 ^ x.2), rowSum X (ptup x) x (W.table x.1.name) row).sum := by
  rw [allCells, wsum_append, wsum_append, wsum_append, wsum_append, wsum_replicate_none,
    wsum_replicate_none, add_zero, add_zero, memoryCells, bytecodeCells, wsum_range, wsum_range,
    wsum_flatMap]
  simp only [wsum_tableCells]

/-! ## Counting on the bus -/

/-- A table's rows on the bus: on each row, the precompile bus's numerator and tuple, and the
lookups' tuples, of numerator 1 each. -/
structure RowBus where
  height : ℕ
  num : ℕ → EF
  tup : ℕ → List EF
  looks : ℕ → List (List EF)

noncomputable def RowBus.rowSum (X : List EF → Prop) (B : RowBus) (r : ℕ) : EF :=
  ind X (B.tup r) (B.num r) + ((B.looks r).map fun t => ind X t 1).sum

open Classical in
/-- How many of a row's lookups have their tuple in `X`. -/
noncomputable def RowBus.count (X : List EF → Prop) (B : RowBus) (r : ℕ) : ℕ :=
  (B.looks r).countP fun t => decide (X t)

open Classical in
theorem sum_ind_one (X : List EF → Prop) : ∀ ts : List (List EF),
    (ts.map fun t => ind X t 1).sum = ((ts.countP fun t => decide (X t) : ℕ) : EF)
  | [] => by simp
  | t :: ts => by
    rw [List.map_cons, List.sum_cons, sum_ind_one X ts, List.countP_cons]
    by_cases h : X t
    · rw [ind_pos h]; simp [h]; ring
    · rw [ind_neg h]; simp [h]

theorem natList_zero : ∀ (l : List ℕ), ((l.map fun (n : ℕ) => (n : EF)).sum = 0) → l.sum < P →
    ∀ n ∈ l, n = 0 := by
  intro l h hlt n hn
  have hcast : ((l.sum : ℕ) : EF) = 0 := by
    rw [← h]
    clear h hlt hn
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  have h0 := natCast_eq_zero hcast hlt
  exact Nat.eq_zero_of_le_zero (h0 ▸ List.single_le_sum (fun _ _ => Nat.zero_le _) n hn)

theorem one_ne_neg_one : (1 : EF) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : EF) = 0 := by
    push_cast
    linear_combination h
  exact absurd (natCast_eq_zero h2 (by decide)) (by decide)

/-- **Counting on a balanced bus.** `X` is a set of tuples no row of the memory or of the
bytecode has, and such that a table's row whose precompile tuple is in `X` has numerator 0, 1,
or -1 with a lookup in `X`. Then no row has its precompile tuple in `X` with numerator 1; a row
whose precompile tuple is in `X` with numerator -1 has exactly one lookup in `X`; any other row
has none. The lookups are fewer than `P`. -/
theorem bus_count {memN bcN : ℕ} (memTup bcTup : ℕ → List EF) (memNum bcNum : ℕ → EF)
    (Bs : List RowBus)
    (hbal : ∀ X : List EF → Prop, (∑ row ∈ range memN, ind X (memTup row) (memNum row))
      + (∑ row ∈ range bcN, ind X (bcTup row) (bcNum row))
      + (Bs.map fun B => ∑ r ∈ range (2 ^ B.height), B.rowSum X r).sum = 0)
    (hsize : (Bs.map fun B => ∑ r ∈ range (2 ^ B.height), ((B.looks r).length + 1)).sum < P)
    (X : List EF → Prop) (hmem : ∀ row < memN, ¬ X (memTup row))
    (hbc : ∀ row < bcN, ¬ X (bcTup row))
    (hrow : ∀ B ∈ Bs, ∀ r < 2 ^ B.height, X (B.tup r) →
      B.num r = 0 ∨ B.num r = 1 ∨ (B.num r = -1 ∧ ∃ t ∈ B.looks r, X t)) :
    ∀ B ∈ Bs, ∀ r < 2 ^ B.height, ¬ (X (B.tup r) ∧ B.num r = 1)
      ∧ B.count X r = (open Classical in if X (B.tup r) ∧ B.num r = -1 then 1 else 0) := by
  classical
  -- each row's sum is a natural number
  let N : RowBus → ℕ → ℕ := fun B r =>
    B.count X r + (if X (B.tup r) ∧ B.num r = 1 then 1 else 0)
      - (if X (B.tup r) ∧ B.num r = -1 then 1 else 0)
  have hN : ∀ B ∈ Bs, ∀ r < 2 ^ B.height,
      B.rowSum X r = (N B r : EF) ∧ N B r ≤ (B.looks r).length + 1
        ∧ (N B r = 0 → ¬ (X (B.tup r) ∧ B.num r = 1)
          ∧ B.count X r = if X (B.tup r) ∧ B.num r = -1 then 1 else 0) := by
    intro B hB r hr
    have hc : B.count X r ≤ (B.looks r).length := List.countP_le_length
    have hsum : B.rowSum X r = ind X (B.tup r) (B.num r) + (B.count X r : EF) := by
      rw [RowBus.rowSum, sum_ind_one]
      rfl
    by_cases hX : X (B.tup r)
    · rcases hrow B hB r hr hX with h0 | h1 | ⟨hm, t, ht, hXt⟩
      · have e1 : ¬ (X (B.tup r) ∧ B.num r = 1) := fun h => zero_ne_one (h0.symm.trans h.2)
        have e2 : ¬ (X (B.tup r) ∧ B.num r = -1) := fun h =>
          one_ne_zero (neg_eq_zero.mp (h.2.symm.trans h0))
        have hNeq : N B r = B.count X r := by simp only [N, ite_eq_right e1, ite_eq_right e2]; omega
        exact ⟨by rw [hsum, ind_pos hX, h0, zero_add, hNeq], by omega,
          fun h => ⟨e1, by rw [ite_eq_right e2]; omega⟩⟩
      · have e2 : ¬ (X (B.tup r) ∧ B.num r = -1) := fun h => one_ne_neg_one (h1.symm.trans h.2)
        have hNeq : N B r = B.count X r + 1 := by
          simp only [N, ite_eq_left (And.intro hX h1), ite_eq_right e2]; omega
        exact ⟨by rw [hsum, ind_pos hX, h1, hNeq]; push_cast; ring, by omega,
          fun h => by omega⟩
      · have hpos : 1 ≤ B.count X r :=
          List.countP_pos_iff.mpr ⟨t, ht, by simpa using hXt⟩
        have e1 : ¬ (X (B.tup r) ∧ B.num r = 1) := fun h => one_ne_neg_one (h.2.symm.trans hm)
        have hNeq : N B r = B.count X r - 1 := by
          simp only [N, ite_eq_right e1, ite_eq_left (And.intro hX hm)]; omega
        exact ⟨by rw [hsum, ind_pos hX, hm, hNeq, Nat.cast_sub hpos]; push_cast; ring, by omega,
          fun h => ⟨e1, by rw [ite_eq_left (And.intro hX hm)]; omega⟩⟩
    · have e1 : ¬ (X (B.tup r) ∧ B.num r = 1) := fun h => hX h.1
      have e2 : ¬ (X (B.tup r) ∧ B.num r = -1) := fun h => hX h.1
      have hNeq : N B r = B.count X r := by simp only [N, ite_eq_right e1, ite_eq_right e2]; omega
      exact ⟨by rw [hsum, ind_neg hX, zero_add, hNeq], by omega,
        fun h => ⟨e1, by rw [ite_eq_right e2]; omega⟩⟩
  -- they add up to zero in the field, and to less than `P`
  have h := hbal X
  rw [Finset.sum_eq_zero fun row hrow' => ind_neg (hmem row (mem_range.mp hrow')) _,
    Finset.sum_eq_zero fun row hrow' => ind_neg (hbc row (mem_range.mp hrow')) _, zero_add,
    zero_add] at h
  have hflat : ∀ n ∈ Bs.flatMap fun B => (List.range (2 ^ B.height)).map (N B), n = 0 := by
    refine natList_zero _ ?_ ?_
    · rw [← h, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun B hB => ?_)
      show ((List.map (N B) (List.range (2 ^ B.height))).map fun (n : ℕ) => (n : EF)).sum = _
      rw [List.map_map, sum_map_range]
      exact Finset.sum_congr rfl fun r hr => ((hN B hB r (mem_range.mp hr)).1).symm
    · refine lt_of_le_of_lt ?_ hsize
      rw [List.flatMap_def, List.sum_flatten, List.map_map]
      refine List.sum_le_sum fun B hB => ?_
      show (List.map (N B) (List.range (2 ^ B.height))).sum ≤ _
      have := Finset.sum_le_sum fun r (hr : r ∈ range (2 ^ B.height)) =>
        (hN B hB r (mem_range.mp hr)).2.1
      refine le_trans (le_of_eq ?_) this
      clear this
      induction (2 ^ B.height) with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  intro B hB r hr
  exact (hN B hB r hr).2.2 (hflat _ (List.mem_flatMap.mpr
    ⟨B, hB, List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩⟩))

end ZkLeanVM.Vm
