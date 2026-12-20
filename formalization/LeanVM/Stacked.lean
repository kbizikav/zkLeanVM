module

public import LeanVM.Tables
public import LeanVMStatement.Verifier.Execution

@[expose] public section

/-!
# The claims as statements on the stacked polynomial

What a statement says of the stacked polynomial `P` (`Statement.Holds`): each of its values is
the evaluation at its point of a block of `P`, or of the block moved up by one row. If every
statement of `globalStatements` holds, the evaluations the argument hands on are those of the
witness read from `P` (`statements_sound`).
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Logup LeanVM.Air

/-- Block `sel` of `2^k` cells of `P`. -/
def blockAt (P : List EF) (k sel : ℕ) : List EF :=
  (List.range (2 ^ k)).map fun r => P.getD (sel * 2 ^ k + r) 0

/-- The block with every row replaced by the next, the last row kept. -/
def nextBlock (P : List EF) (k sel : ℕ) : List EF :=
  (List.range (2 ^ k)).map fun r => P.getD (sel * 2 ^ k + min (r + 1) (2 ^ k - 1)) 0

/-- **What a statement says of the stacked polynomial**: each value is the evaluation at the
point of the block it selects, or of that block's next rows. -/
def _root_.LeanVMStatement.Verifier.Statement.Holds (P : List EF) (s : SparseStatement) : Prop :=
  ∀ v ∈ s.values, v.2 = evalMultilinearByEvals
    (if s.isNext then nextBlock P s.point.length v.1 else blockAt P s.point.length v.1) s.point

/-! ## The statements, without loops -/

/-- Where each table's columns begin, the tallest table first. -/
def colLayout (logMemory lb : ℕ) (wh : List (Table × ℕ)) : List (String × ℕ) :=
  ((sortTablesByHeight wh).foldl
    (fun (s : List (String × ℕ) × ℕ) x => (s.1 ++ [(x.1.name, s.2)], s.2 + x.1.nColumns * 2 ^ x.2))
    ([], 2 * 2 ^ logMemory + 2 ^ max lb ((wh.map (·.2)).foldl max 0))).1

def tableOffset (logMemory lb : ℕ) (wh : List (Table × ℕ)) (name : String) : ℕ :=
  (((colLayout logMemory lb wh).find? (·.1 == name)).map (·.2)).getD 0

/-- `evals` with the index of each. -/
def indexed {V : Type} (evals : List V) : List (ℕ × V) := evals.zipIdx.map fun x => (x.2, x.1)

/-- One table's statements: the execution table's first and last program counters, the columns
LogUp read at its point, and at the sumcheck's point the next rows' columns and the columns. -/
def tableStatements {V : Type} [LinearValue V] (n lb : ℕ) (z sc : List EF) (off : ℕ)
    (x : Table × ℕ) (known : List (ℕ × V)) (evals : List V) : List (Statement V) :=
  (if x.1.name == "execution" then
      [ { totalNumVariables := n, point := [],
          values := [(off, LinearValue.const (EF.ofBase (natToF 0)))] },
        { totalNumVariables := n, point := [],
          values := [(off + 2 ^ x.2 - 1, LinearValue.const (EF.ofBase (natToF (2 ^ lb - 1))))] } ]
    else [])
  ++ [{ totalNumVariables := n, point := lastN z x.2, values := valuesAt known (off >>> x.2) }]
  ++ (if (indexed (evals.drop x.1.nColumns)).isEmpty then []
      else [{ totalNumVariables := n, point := (lastN sc x.2).reverse,
              values := valuesAt (indexed (evals.drop x.1.nColumns)) (off >>> x.2),
              isNext := true }])
  ++ [{ totalNumVariables := n, point := (lastN sc x.2).reverse,
        values := valuesAt (indexed (evals.take x.1.nColumns)) (off >>> x.2) }]

/-- The loop's step: a table's statements, the table's index, and where its evaluations begin. -/
def stackStep {V : Type} [LinearValue V] (n logMemory lb : ℕ) (wh : List (Table × ℕ))
    (claims : LogupClaims V) (sc : List EF) (colEvals : List V)
    (s : List (Statement V) × ℕ × ℕ) (x : Table × ℕ) : List (Statement V) × ℕ × ℕ :=
  (s.1 ++ tableStatements n lb claims.gkrPoint sc (tableOffset logMemory lb wh x.1.name) x
      (claims.columnEvals.getD s.2.1 [])
      ((colEvals.drop s.2.2).take (x.1.nColumns + x.1.nShift)),
    s.2.1 + 1, s.2.2 + x.1.nColumns + x.1.nShift)

theorem forIn_id_eq_foldl {α σ : Type} (l : List α) (f : α → σ → ForInStep σ) (g : σ → α → σ)
    (h : ∀ x s, f x s = ForInStep.yield (g s x)) (init : σ) :
    forIn (m := Id) l init f = l.foldl g init := by
  have hf : f = fun x s => ForInStep.yield (g s x) := funext fun x => funext fun s => h x s
  rw [hf]
  exact List.forIn_pure_yield_eq_foldl (m := Id) _ _

/-- The memory's, the public input's and the bytecode's statements. -/
def firstStatements {V : Type} [LinearValue V] (n logMemory lb : ℕ) (claims : LogupClaims V)
    (pm : List EF) (pmEval : EF) : List (Statement V) :=
  [ { totalNumVariables := n, point := lastN claims.gkrPoint logMemory,
      values := [(0, claims.memoryEval), (1, claims.memoryAccEval)] },
    { totalNumVariables := n, point := pm, values := [(0, LinearValue.const pmEval)] },
    { totalNumVariables := n, point := lastN claims.gkrPoint lb,
      values := [((2 * 2 ^ logMemory) >>> lb, claims.bytecodeAccEval)] } ]

theorem globalStatements_eq {V : Type} [LinearValue V] (n logMemory lb : ℕ)
    (wh : List (Table × ℕ)) (claims : LogupClaims V) (sc : List EF) (colEvals : List V)
    (pm : List EF) (pmEval : EF) :
    globalStatements n logMemory lb wh claims sc colEvals pm pmEval
      = (wh.foldl (stackStep n logMemory lb wh claims sc colEvals)
          (firstStatements n logMemory lb claims pm pmEval, 0, 0)).1 := by
  unfold globalStatements
  simp only [Id.run, bind, pure]
  rw [forIn_id_eq_foldl wh _ (stackStep n logMemory lb wh claims sc colEvals) (fun x s => ?_)]
  · rfl
  · rw [forIn_id_eq_foldl (sortTablesByHeight wh) _
      (fun (s : List (String × ℕ) × ℕ) x =>
        (s.1 ++ [(x.1.name, s.2)], s.2 + x.1.nColumns * 2 ^ x.2)) (fun _ _ => rfl)]
    simp only [stackStep, tableStatements, tableOffset, colLayout, indexed]
    rcases Bool.eq_false_or_eq_true (List.map (fun x : V × ℕ => (x.2, x.1))
        (List.drop x.1.nColumns (List.take (x.1.nColumns + x.1.nShift)
          (List.drop s.2.2 colEvals))).zipIdx).isEmpty with hne | hne <;>
      by_cases hex : (x.1.name == "execution") = true <;>
      simp only [hex, hne, List.forIn_cons, List.forIn_nil, bind, pure, List.isEmpty_nil,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.cons_append, List.nil_append]

/-! ## Which statements there are -/

section
variable (n logMemory lb : ℕ) (wh : List (Table × ℕ)) (claims : LogupClaims EF)
  (sc colEvals : List EF)

/-- The evaluations a table reads at the sumcheck's point. -/
def width (x : Table × ℕ) : ℕ := x.1.nColumns + x.1.nShift

/-- The loop keeps the statements it has, and adds each table's, the table's index and the
place of its evaluations counted from the loop's start. -/
theorem mem_foldl_stackStep : ∀ (l : List (Table × ℕ)) (s : List SparseStatement × ℕ × ℕ),
    (∀ st ∈ s.1, st ∈ (l.foldl (stackStep n logMemory lb wh claims sc colEvals) s).1)
    ∧ ∀ i x, l[i]? = some x →
      ∀ st ∈ tableStatements n lb claims.gkrPoint sc (tableOffset logMemory lb wh x.1.name) x
        (claims.columnEvals.getD (s.2.1 + i) [])
        ((colEvals.drop (s.2.2 + ((l.take i).map width).sum)).take (width x)),
      st ∈ (l.foldl (stackStep n logMemory lb wh claims sc colEvals) s).1
  | [], s => ⟨fun st h => h, fun i x h => by simp at h⟩
  | y :: l, s => by
    obtain ⟨ih1, ih2⟩ := mem_foldl_stackStep l (stackStep n logMemory lb wh claims sc colEvals s y)
    rw [List.foldl_cons]
    refine ⟨fun st h => ih1 st (List.mem_append_left _ h), fun i x hi st hst => ?_⟩
    cases i with
    | zero =>
      obtain rfl : y = x := by simpa using hi
      exact ih1 st (List.mem_append_right _ (by simpa [width] using hst))
    | succ i =>
      refine ih2 i x (by simpa using hi) st ?_
      have e1 : s.2.1 + 1 + i = s.2.1 + (i + 1) := by omega
      have e2 : s.2.2 + y.1.nColumns + y.1.nShift + ((l.take i).map width).sum
          = s.2.2 + (((y :: l).take (i + 1)).map width).sum := by
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, width]
        omega
      simp only [stackStep]
      rw [e1, e2]
      exact hst

/-- A list cut in pieces of the widths of `l` is the pieces joined. -/
theorem eq_flatMap_of_pieces {α : Type} (wd : α → ℕ) (piece : α → List EF) :
    ∀ (l : List α) (L : List EF), L.length = (l.map wd).sum →
      (∀ i x, l[i]? = some x → (L.drop ((l.take i).map wd).sum).take (wd x) = piece x) →
      L = l.flatMap piece
  | [], L, hlen, _ => by simpa using hlen
  | y :: l, L, hlen, h => by
    have h0 := h 0 y rfl
    simp only [List.take_zero, List.map_nil, List.sum_nil, List.drop_zero] at h0
    rw [List.flatMap_cons, ← h0, ← eq_flatMap_of_pieces wd piece l (L.drop (wd y))
      (by simp only [List.length_drop, hlen, List.map_cons, List.sum_cons]; omega)
      (fun i x hi => by
        have := h (i + 1) x (by simpa using hi)
        simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, List.drop_drop] using this),
      List.take_append_drop]

theorem mem_valuesAt {evals : List (ℕ × EF)} {e : ℕ × EF} (he : e ∈ evals) (colBase : ℕ) :
    (colBase + e.1, e.2) ∈ valuesAt evals colBase :=
  List.mem_map.mpr ⟨e, List.mem_mergeSort.mpr he, rfl⟩

theorem mem_indexed {evals : List EF} {j : ℕ} (hj : j < evals.length) :
    (j, evals[j]) ∈ indexed evals :=
  List.mem_map.mpr ⟨(evals[j], j), List.mem_zipIdx_iff_getElem?.mpr (by simp [hj]), rfl⟩

end

/-! ## The witness read from the stacked polynomial -/

/-- A table's columns, from `off`, and their next rows. -/
def stackedTable (P : List EF) (off h : ℕ) : TableWitness where
  cols := fun c => blockAt P h (off >>> h + c)
  next := fun c => nextBlock P h (off >>> h + c)
  pnum := []
  pden := []

/-- The witness: the memory, the two multiplicities, and each table's columns, with the
precompile bus's numerators and denominators its first two constraints make. -/
def stackedWitness (P : List EF) (gamma : EF) (betaEq : List EF) (logMemory lb : ℕ)
    (wh : List (Table × ℕ)) : Witness where
  memory := blockAt P logMemory 0
  memoryAcc := blockAt P logMemory 1
  bytecodeAcc := blockAt P lb ((2 * 2 ^ logMemory) >>> lb)
  table := fun name =>
    match wh.find? (·.1.name == name) with
    | some x =>
      let w := stackedTable P (tableOffset logMemory lb wh name) x.2
      { w with
        pnum := (constraintTable betaEq w x 0).map fun a => (if x.1.pushes then 1 else 0 - 1) * a
        pden := (constraintTable betaEq w x 1).map fun a => gamma - a }
    | none => { cols := fun _ => [], pnum := [], pden := [] }

theorem find?_of_nodup {wh : List (Table × ℕ)} (hnodup : (wh.map (·.1.name)).Nodup)
    {x : Table × ℕ} (hx : x ∈ wh) : wh.find? (·.1.name == x.1.name) = some x := by
  induction wh with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : y.1.name ≠ x.1.name := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnodup.2 hx

theorem length_blockAt (P : List EF) (k sel : ℕ) : (blockAt P k sel).length = 2 ^ k := by
  simp [blockAt]

theorem length_nextBlock (P : List EF) (k sel : ℕ) : (nextBlock P k sel).length = 2 ^ k := by
  simp [nextBlock]

/-- **The statements say the evaluations are the witness's.** If every statement holds of `P`,
the evaluations LogUp hands on and those the AIR's sumcheck reads are those of the witness read
from `P`; the public input's is that of `P`'s first cells; and the execution table's program
counter is 0 on its first row and the last address of the bytecode on its last. -/
theorem statements_sound {n logMemory lb : ℕ} {wh : List (Table × ℕ)} {claims : LogupClaims EF}
    {sc colEvals pm : List EF} {pmEval : EF} {P : List EF} (gamma : EF) (betaEq : List EF)
    (hall : ∀ st ∈ globalStatements n logMemory lb wh claims sc colEvals pm pmEval, st.Holds P)
    (hnodup : (wh.map (·.1.name)).Nodup)
    (hlen : colEvals.length = (wh.map width).sum)
    (hce : claims.columnEvals.length = wh.length)
    (hmem : logMemory ≤ claims.gkrPoint.length) (hlb : lb ≤ claims.gkrPoint.length)
    (hh : ∀ x ∈ wh, x.2 ≤ claims.gkrPoint.length ∧ x.2 ≤ sc.length) :
    let W := stackedWitness P gamma betaEq logMemory lb wh
    claims.memoryEval = evalMultilinearByEvals W.memory (lastN claims.gkrPoint logMemory)
    ∧ claims.memoryAccEval = evalMultilinearByEvals W.memoryAcc (lastN claims.gkrPoint logMemory)
    ∧ claims.bytecodeAccEval = evalMultilinearByEvals W.bytecodeAcc (lastN claims.gkrPoint lb)
    ∧ List.Forall₂ (fun x known => ∀ e ∈ known, e.2 = evalMultilinearByEvals
        ((W.table x.1.name).cols e.1) (lastN claims.gkrPoint x.2)) wh claims.columnEvals
    ∧ colEvals = (wh.flatMap fun x =>
        flatAt (W.table x.1.name) x.1 (lastN sc x.2).reverse
          ++ nextAt (W.table x.1.name) x.1 (lastN sc x.2).reverse)
    ∧ pmEval = evalMultilinearByEvals (blockAt P pm.length 0) pm
    ∧ ∀ x ∈ wh, x.1.name = "execution" →
        P.getD (tableOffset logMemory lb wh x.1.name) 0 = 0
        ∧ P.getD (tableOffset logMemory lb wh x.1.name + 2 ^ x.2 - 1) 0
            = EF.ofBase (natToF (2 ^ lb - 1)) := by
  intro W
  rw [globalStatements_eq] at hall
  obtain ⟨hfirst, htab⟩ := mem_foldl_stackStep n logMemory lb wh claims sc colEvals wh
    (firstStatements n logMemory lb claims pm pmEval, 0, 0)
  -- a table's witness
  have hW : ∀ x ∈ wh, (W.table x.1.name).cols
        = (fun c => blockAt P x.2 (tableOffset logMemory lb wh x.1.name >>> x.2 + c))
      ∧ (W.table x.1.name).next
        = (fun c => nextBlock P x.2 (tableOffset logMemory lb wh x.1.name >>> x.2 + c)) := by
    intro x hx
    simp only [W, stackedWitness, find?_of_nodup hnodup hx]
    exact ⟨rfl, rfl⟩
  -- the statements of table `i`
  have hstm : ∀ i x, wh[i]? = some x →
      ∀ st ∈ tableStatements n lb claims.gkrPoint sc (tableOffset logMemory lb wh x.1.name) x
        (claims.columnEvals.getD i [])
        ((colEvals.drop ((wh.take i).map width).sum).take (width x)), st.Holds P := by
    intro i x hi st hst
    have := htab i x hi st
    simp only [zero_add] at this
    exact hall st (this hst)
  have hfirstH : ∀ st ∈ firstStatements n logMemory lb claims pm pmEval, st.Holds P :=
    fun st h => hall st (hfirst st h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hfirstH _ (List.mem_cons_self) (0, claims.memoryEval) (by simp)
    simpa [length_lastN hmem, W, stackedWitness] using this
  · have := hfirstH _ (List.mem_cons_self) (1, claims.memoryAccEval) (by simp)
    simpa [length_lastN hmem, W, stackedWitness] using this
  · have := hfirstH
      { totalNumVariables := n, point := lastN claims.gkrPoint lb,
        values := [((2 * 2 ^ logMemory) >>> lb, claims.bytecodeAccEval)] }
      (by simp [firstStatements]) _ List.mem_cons_self
    simpa [length_lastN hlb, W, stackedWitness] using this
  · refine List.forall₂_iff_get.mpr ⟨hce.symm, fun i h1 h2 e he => ?_⟩
    have hx : wh[i] ∈ wh := List.getElem_mem h1
    have hst := hstm i wh[i] (List.getElem?_eq_getElem h1)
      { totalNumVariables := n, point := lastN claims.gkrPoint wh[i].2,
        values := valuesAt (claims.columnEvals.getD i [])
          (tableOffset logMemory lb wh wh[i].1.name >>> wh[i].2) }
      (by simp [tableStatements])
    have hmemv := mem_valuesAt (e := e) (evals := claims.columnEvals.getD i [])
      (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] using he)
      (tableOffset logMemory lb wh wh[i].1.name >>> wh[i].2)
    have := hst _ hmemv
    simp only [List.get_eq_getElem]
    rw [(hW _ hx).1]
    simpa [length_lastN (hh _ hx).1] using this
  · refine eq_flatMap_of_pieces width _ wh colEvals hlen fun i x hi => ?_
    have hx : x ∈ wh := List.mem_of_getElem? hi
    obtain ⟨hcols, hnext⟩ := hW x hx
    have hpt : ((lastN sc x.2).reverse).length = x.2 := by
      rw [List.length_reverse, length_lastN (hh x hx).2]
    have hsum : ((wh.take i).map width).sum + width x ≤ colEvals.length := by
      rw [hlen]
      conv_rhs => rw [← List.take_append_drop i wh]
      rw [List.map_append, List.sum_append, List.drop_eq_getElem_cons
        (List.getElem?_eq_some_iff.mp hi).1, List.map_cons, List.sum_cons,
        (List.getElem?_eq_some_iff.mp hi).2]
      omega
    have hel : ((colEvals.drop ((wh.take i).map width).sum).take (width x)).length
        = x.1.nColumns + x.1.nShift := by
      simp only [List.length_take, List.length_drop, width] at hsum ⊢
      omega
    have hst := hstm i x hi
    generalize (colEvals.drop ((wh.take i).map width).sum).take (width x) = evals at hst hel ⊢
    refine List.ext_getElem (by simp [flatAt, nextAt, hel]) fun j h1 _ => ?_
    by_cases hj : j < x.1.nColumns
    · have hst := hst
        { totalNumVariables := n, point := (lastN sc x.2).reverse,
          values := valuesAt (indexed (evals.take x.1.nColumns))
            (tableOffset logMemory lb wh x.1.name >>> x.2) }
        (by simp [tableStatements])
      have hjl : j < (evals.take x.1.nColumns).length := by simp [hel]; omega
      have := hst _ (mem_valuesAt (mem_indexed hjl) _)
      rw [List.getElem_append_left (by simp [flatAt, hj])]
      simp only [flatAt, List.getElem_map, List.getElem_range, hcols]
      simpa [hpt] using this
    · have hjl : j - x.1.nColumns < (evals.drop x.1.nColumns).length := by
        simp only [List.length_drop, hel]; omega
      have hne : indexed (evals.drop x.1.nColumns) ≠ [] :=
        List.ne_nil_of_mem (mem_indexed hjl)
      have hst := hst
        { totalNumVariables := n, point := (lastN sc x.2).reverse,
          values := valuesAt (indexed (evals.drop x.1.nColumns))
            (tableOffset logMemory lb wh x.1.name >>> x.2), isNext := true }
        (by simp [tableStatements, hne])
      have := hst _ (mem_valuesAt (mem_indexed hjl) _)
      rw [List.getElem_append_right (by simp [flatAt]; omega)]
      simp only [flatAt, nextAt, List.length_map, List.length_range, List.getElem_map,
        List.getElem_range, hnext]
      simpa [hpt, show x.1.nColumns + (j - x.1.nColumns) = j by omega] using this
  · have := hfirstH
      { totalNumVariables := n, point := pm, values := [(0, LinearValue.const pmEval)] }
      (by simp [firstStatements]) _ List.mem_cons_self
    simpa [LinearValue.const] using this
  · intro x hx hname
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    have h0 := hstm i x hi
      { totalNumVariables := n, point := [],
        values := [(tableOffset logMemory lb wh x.1.name, LinearValue.const (EF.ofBase (natToF 0)))] }
      (by simp [tableStatements, hname]) _ List.mem_cons_self
    have h1 := hstm i x hi
      { totalNumVariables := n, point := [],
        values := [(tableOffset logMemory lb wh x.1.name + 2 ^ x.2 - 1,
          LinearValue.const (EF.ofBase (natToF (2 ^ lb - 1))))] }
      (by simp [tableStatements, hname]) _ List.mem_cons_self
    constructor
    · simpa [LinearValue.const, blockAt, evalML_nil, natToF, ofBase_zero] using h0.symm
    · simpa [LinearValue.const, blockAt, evalML_nil] using h1.symm

theorem stackedWitness_table (P : List EF) (gamma : EF) (betaEq : List EF) (logMemory lb : ℕ)
    {wh : List (Table × ℕ)} (hnodup : (wh.map (·.1.name)).Nodup) {x : Table × ℕ} (hx : x ∈ wh) :
    (stackedWitness P gamma betaEq logMemory lb wh).table x.1.name
      = { cols := fun c => blockAt P x.2 (tableOffset logMemory lb wh x.1.name >>> x.2 + c)
          next := fun c => nextBlock P x.2 (tableOffset logMemory lb wh x.1.name >>> x.2 + c)
          pnum := (constraintTable betaEq
            (stackedTable P (tableOffset logMemory lb wh x.1.name) x.2) x 0).map fun a =>
              (if x.1.pushes then 1 else 0 - 1) * a
          pden := (constraintTable betaEq
            (stackedTable P (tableOffset logMemory lb wh x.1.name) x.2) x 1).map fun a =>
              gamma - a } := by
  simp only [stackedWitness, find?_of_nodup hnodup hx]
  rfl

/-- **The witness read from the stacked polynomial is what the argument takes**, every statement
holding of the polynomial. -/
theorem stacked_witnessOk {n logMemory lb : ℕ} {wh : List (Table × ℕ)} {claims : LogupClaims EF}
    {sc colEvals pm : List EF} {pmEval : EF} {P : List EF} (gamma : EF) {beta : List EF}
    (hbeta : beta.length = 4) (hts : wh.map (·.1) = tables)
    (hall : ∀ st ∈ globalStatements n logMemory lb wh claims sc colEvals pm pmEval, st.Holds P)
    (hlen : colEvals.length = (wh.map width).sum)
    (hce : claims.columnEvals.length = wh.length)
    (hmem : logMemory ≤ claims.gkrPoint.length) (hlb : lb ≤ claims.gkrPoint.length)
    (hh : ∀ x ∈ wh, x.2 ≤ claims.gkrPoint.length ∧ x.2 ≤ sc.length) :
    let W := stackedWitness P gamma (evalEq beta) logMemory lb wh
    WitnessOk LinearSem.id gamma beta logMemory lb wh claims sc colEvals W fun x r =>
      busTuple x.1 ((List.range x.1.nColumns).map fun i => ((W.table x.1.name).cols i).getD r 0)
        ((List.range x.1.nShift).map fun i => ((W.table x.1.name).next i).getD r 0) := by
  intro W
  have hnodup : (wh.map (·.1.name)).Nodup := by
    have : wh.map (·.1.name) = (wh.map (·.1)).map (·.name) := by simp
    rw [this, hts]
    exact tables_nodup
  have htab : ∀ x ∈ wh, x.1 ∈ tables := fun x hx => hts ▸ List.mem_map_of_mem hx
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ :=
    statements_sound gamma (evalEq beta) hall hnodup hlen hce hmem hlb hh
  have hT := fun x hx => stackedWitness_table P gamma (evalEq beta) logMemory lb hnodup (x := x) hx
  exact
    { memory := length_blockAt _ _ _
      memoryAcc := length_blockAt _ _ _
      bytecodeAcc := length_blockAt _ _ _
      good := fun y hy =>
        { height := (hh y hy).1
          pnum := by simp only [W, hT y hy]; simp [constraintTable]
          pden := by simp only [W, hT y hy]; simp [constraintTable]
          cols := fun _ _ c _ => by simp only [W, hT y hy]; exact length_blockAt _ _ _
          interactions := (tables_shape _ (htab y hy)).2.2.2 }
      sized := fun x hx =>
        { cols := fun i _ => by simp only [W, hT x hx]; exact length_blockAt _ _ _
          next := fun i _ => by simp only [W, hT x hx]; exact length_nextBlock _ _ _ }
      pnum := fun x hx => by simp only [W, hT x hx]; rfl
      pden := fun x hx => by simp only [W, hT x hx]; rfl
      tuple := fun x hx r _ => (busTuple_spec (htab x hx) _ _).2 beta hbeta
      memoryEval := h1
      memoryAccEval := h2
      bytecodeAccEval := h3
      columnEvals := h4
      colEvals := h5 }

/-! ## The argument, on the stacked polynomial -/

/-- LogUp's point has at least the memory's, the bytecode's and each table's variables. -/
theorem le_logupNVars (logMemory lb : ℕ) (wh : List (Table × ℕ)) :
    logMemory ≤ logupNVars logMemory lb wh ∧ lb ≤ logupNVars logMemory lb wh
      ∧ ∀ x ∈ wh, x.2 ≤ logupNVars logMemory lb wh := by
  have key := le_two_pow_log2Ceil (2 ^ logMemory
    + max (2 ^ lb) (2 ^ (wh.map (·.2)).foldl max 0)
    + (wh.map fun (t, h) => t.nBusInteractions * 2 ^ h).foldl (· + ·) 0)
  have two : 1 < 2 := by norm_num
  refine ⟨(Nat.pow_le_pow_iff_right two).mp (le_trans ?_ key),
    (Nat.pow_le_pow_iff_right two).mp (le_trans ?_ key),
    fun x hx => (Nat.pow_le_pow_iff_right two).mp (le_trans ?_ key)⟩
  · exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  · exact Nat.le_add_right_of_le (Nat.le_add_left_of_le (le_max_left _ _))
  · have hle : x.2 ≤ (wh.map (·.2)).foldl max 0 :=
      (le_foldl_max _ 0).2 _ (List.mem_map_of_mem hx)
    exact Nat.le_add_right_of_le (Nat.le_add_left_of_le
      (le_trans (Nat.pow_le_pow_right (by norm_num) hle) (le_max_right _ _)))

/-- **The argument on the stacked polynomial is sound.** If the LogUp verifier's checks pass on
the GKR transcript `τ`, the AIR sumcheck's checks pass on the evaluations read, and every
statement the verifier hands on to the opening holds of the polynomial `P`, then, no challenge
being bad, every constraint of the three tables vanishes on every row of the columns `P` holds,
and the bus is balanced. -/
theorem piop_sound_stacked_for {gamma alpha : EF} {beta : List EF} {logMemory : ℕ}
    {bytecode : List F} {wh : List (Table × ℕ)} {claims : LogupClaims EF} {τ : GkrTranscript}
    (hlogup : LogupOk gamma beta (evalEq beta) logMemory bytecode wh claims τ)
    (hts : wh.map (·.1) = tables)
    -- the sizes
    (hbeta : beta.length = 4)
    (hbytecode : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hpad : max ((wh.map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4) ≤ logMemory)
    -- the AIR's sumcheck
    {N n : ℕ} {rounds : List (List EF × EF)} {value : EF} {colEvals : List EF}
    (hN : N = (tables.map (·.nConstraints)).sum) (hn : ∀ x ∈ wh, x.2 ≤ n)
    (hclaim : sumcheckClaim (airInitialSum claims gamma (powers alpha N)) rounds = some value)
    (hrounds : rounds.length = n)
    (hfinal : airFinalValue wh claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
      (powers alpha N) colEvals = value)
    (hlen : colEvals.length = (wh.map width).sum)
    -- the statements
    {nv : ℕ} {pm : List EF} {pmEval : EF} {P : List EF}
    (hall : ∀ st ∈ globalStatements nv logMemory (Nat.log2 bytecode.length - 4) wh claims
      (rounds.map (·.2)) colEvals pm pmEval, st.Holds P)
    -- the order the coordinates of LogUp's point are drawn in
    (order : List ℕ) (horder : ∀ i < claims.gkrPoint.length, i ∈ order) :
    let W := stackedWitness P gamma (evalEq beta) logMemory (Nat.log2 bytecode.length - 4) wh
    PiopSoundFor τ gamma alpha beta logMemory bytecode wh claims rounds N 11 W
      (fun x r => busTuple x.1
        ((List.range x.1.nColumns).map fun i => ((W.table x.1.name).cols i).getD r 0)
        ((List.range x.1.nShift).map fun i => ((W.table x.1.name).next i).getD r 0)) order := by
  intro W
  have htab : ∀ x ∈ wh, x.1 ∈ tables := fun x hx => hts ▸ List.mem_map_of_mem hx
  obtain ⟨hz, _, _, hfound, _⟩ := id hlogup
  obtain ⟨hmem, hlb, hh⟩ := le_logupNVars logMemory (Nat.log2 bytecode.length - 4) wh
  rw [← hz] at hmem hlb hh
  have hsc : (rounds.map (·.2)).length = n := by simp [hrounds]
  have hnodup : (wh.map (·.1.name)).Nodup := by
    have : wh.map (·.1.name) = (wh.map (·.1)).map (·.name) := by simp
    rw [this, hts]
    exact tables_nodup
  exact piop_sound_for hlogup hts
    (fun x hx => ⟨(tables_airDeg _ (htab x hx)).1, (tables_airDeg _ (htab x hx)).2,
      (tables_shape _ (htab x hx)).2.1⟩)
    hnodup (fun x hx => (tables_shape _ (htab x hx)).2.2.1) hbeta hbytecode hpad hN hn hclaim
    hrounds hfinal W _
    (stacked_witnessOk gamma hbeta hts hall hlen hfound.length_eq.symm hmem hlb
      fun x hx => ⟨hh x hx, hsc ▸ hn x hx⟩)
    order horder

variable {m : Type → Type} [Monad m] [MonadSupport m] (π : List F → m (List F))

/-- **The argument on the stacked polynomial is sound**, of a run of `verifyLogup`. -/
theorem piop_sound_stacked (hπ : PermWF π) {gamma alpha : EF} {beta : List EF} {logMemory : ℕ}
    {bytecode : List F} {wh : List (Table × ℕ)} {s s' : State} {claims : LogupClaims EF}
    (h : Ret (verifyLogup π gamma beta (evalEq beta) logMemory bytecode wh) s claims s')
    (hs : WF s) (hts : wh.map (·.1) = tables)
    -- the sizes
    (hbeta : beta.length = 4)
    (hbytecode : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hpad : max ((wh.map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4) ≤ logMemory)
    -- the AIR's sumcheck
    {N n : ℕ} {rounds : List (List EF × EF)} {value : EF} {colEvals : List EF}
    (hN : N = (tables.map (·.nConstraints)).sum) (hn : ∀ x ∈ wh, x.2 ≤ n)
    (hclaim : sumcheckClaim (airInitialSum claims gamma (powers alpha N)) rounds = some value)
    (hrounds : rounds.length = n)
    (hfinal : airFinalValue wh claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
      (powers alpha N) colEvals = value)
    (hlen : colEvals.length = (wh.map width).sum)
    -- the statements
    {nv : ℕ} {pm : List EF} {pmEval : EF} {P : List EF}
    (hall : ∀ st ∈ globalStatements nv logMemory (Nat.log2 bytecode.length - 4) wh claims
      (rounds.map (·.2)) colEvals pm pmEval, st.Holds P)
    -- the order the coordinates of LogUp's point are drawn in
    (order : List ℕ) (horder : ∀ i < claims.gkrPoint.length, i ∈ order) :
    let W := stackedWitness P gamma (evalEq beta) logMemory (Nat.log2 bytecode.length - 4) wh
    PiopSound gamma alpha beta logMemory bytecode wh claims rounds N 11 W
      (fun x r => busTuple x.1
        ((List.range x.1.nColumns).map fun i => ((W.table x.1.name).cols i).getD r 0)
        ((List.range x.1.nShift).map fun i => ((W.table x.1.name).next i).getD r 0)) order := by
  intro W
  have hshape : ∀ x ∈ wh, TableShape x.1 := fun x hx =>
    (tables_shape _ (hts ▸ List.mem_map_of_mem hx)).1
  obtain ⟨hlen', hpnl, hpdl, hfound, τ, hverify⟩ := ret_verifyLogup π hπ h hs hshape
  exact ⟨τ, ⟨_, _, hverify⟩, piop_sound_stacked_for ⟨hlen', hpnl, hpdl, hfound, hverify⟩ hts hbeta
    hbytecode hpad hN hn hclaim hrounds hfinal hlen hall order horder⟩

end LeanVM
