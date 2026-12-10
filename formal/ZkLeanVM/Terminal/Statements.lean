module

public import ZkLeanVM.Terminal.Witness

@[expose] public section

/-!
# The terminal proof's statements

What the statements on the three polynomials say of the witness the sections read from them
(`groupedWitness`): if they hold, the evaluations the proof gives for a section are the
witness's at the sumcheck's point (`Section.TrueAt`), which is what `grouped_sound` asks.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup ZkLeanVM.Vm

/-! ## Lists of evaluations -/

theorem take_eq_map {values : List EF} {n : ℕ} {f : ℕ → EF} (hn : n ≤ values.length)
    (h : ∀ c < n, values.getD c 0 = f c) : values.take n = (List.range n).map f := by
  apply List.ext_getElem (by simp [hn])
  intro i h1 h2
  have hi : i < n := by simpa using h2
  rw [List.getElem_take, List.getElem_map, List.getElem_range, ← h i hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem drop_eq_map {values : List EF} {n m : ℕ} {f : ℕ → EF} (hlen : values.length = n + m)
    (h : ∀ j < m, values.getD (n + j) 0 = f j) : values.drop n = (List.range m).map f := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  have hi : i < m := by simpa using h2
  rw [List.getElem_drop, List.getElem_map, List.getElem_range, ← h i hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

variable (gamma : EF)

/-! ## The evaluations of a section are the witness's -/

theorem trueAt_table {s : Section} {w : TableWitness} {t : Table} {values pt : List EF}
    (htable : s.table = some t)
    (hlen : values.length = t.nColumns + 5 * s.groups.length + t.nShift)
    (hcols : ∀ c < t.nColumns + 5 * s.groups.length,
      values.getD c 0 = evalMultilinearByEvals (w.cols c) pt)
    (hnext : ∀ c < t.nShift, values.getD (t.nColumns + 5 * s.groups.length + c) 0
      = evalMultilinearByEvals (w.next c) pt) :
    s.TrueAt w gamma values pt := by
  have hnf : (s.consTable gamma).nColumns = t.nColumns + 5 * s.groups.length := by
    show s.nFlat = _
    simp [Section.nFlat, Section.sourceColumns, htable]
  have hns : (s.consTable gamma).nShift = t.nShift := by
    show s.nShift = _
    simp [Section.nShift, htable]
  rw [Section.TrueAt, flatAt, nextAt, hnf, hns]
  simp only [Section.expand, htable]
  exact Prod.ext (take_eq_map (by omega) hcols) (drop_eq_map hlen hnext)

theorem trueAt_memory {s : Section} {w : TableWitness} {values pt : List EF}
    (htable : s.table = none) (hkind : s.kind = 0)
    (hlen : values.length = 16 + 5 * s.groups.length)
    (hcols : ∀ c < 16, values.getD c 0 = evalMultilinearByEvals (w.cols c) pt)
    (hidx : mleOfIndex pt = evalMultilinearByEvals (w.cols 16) pt)
    (hhelp : ∀ j < 5 * s.groups.length,
      values.getD (16 + j) 0 = evalMultilinearByEvals (w.cols (16 + (1 + j))) pt) :
    s.TrueAt w gamma values pt := by
  have hnf : (s.consTable gamma).nColumns = 16 + (1 + 5 * s.groups.length) := by
    show s.nFlat = _
    simp [Section.nFlat, Section.sourceColumns, htable, hkind]
    omega
  have hns : (s.consTable gamma).nShift = 0 := by
    show s.nShift = _
    simp [Section.nShift, htable]
  rw [Section.TrueAt, flatAt, nextAt, hnf, hns, List.range_add, List.range_add, List.map_append,
    List.map_append]
  simp only [Section.expand, htable, hkind, ↓reduceIte, List.range_one, List.map_cons,
    List.map_nil, List.map_map, List.range_zero]
  refine Prod.ext ?_ rfl
  show values.take 16 ++ [mleOfIndex pt] ++ values.drop 16 = _
  rw [take_eq_map (by omega) hcols, hidx, drop_eq_map hlen hhelp, List.append_assoc]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    Nat.add_zero]

theorem range13 : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := rfl

theorem trueAt_bytecode {s : Section} {w : TableWitness} {values pt : List EF}
    (htable : s.table = none) (hkind : s.kind ≠ 0)
    (hlen : values.length = 16 + 5 * s.groups.length)
    (hfp : ∀ k < 8, values.getD (2 * k) 0 = evalMultilinearByEvals (w.cols (k * 13 + 0)) pt)
    (hzero : ∀ k < 8, ∀ j, 1 ≤ j → j ≤ 11 → evalMultilinearByEvals (w.cols (k * 13 + j)) pt = 0)
    (hacc : ∀ k < 8,
      values.getD (2 * k + 1) 0 = evalMultilinearByEvals (w.cols (k * 13 + 12)) pt)
    (hidx : mleOfIndex pt = evalMultilinearByEvals (w.cols (8 * 13)) pt)
    (hhelp : ∀ j < 5 * s.groups.length,
      values.getD (16 + j) 0 = evalMultilinearByEvals (w.cols (8 * 13 + (1 + j))) pt) :
    s.TrueAt w gamma values pt := by
  have hnf : (s.consTable gamma).nColumns = 8 * 13 + (1 + 5 * s.groups.length) := by
    show s.nFlat = _
    simp [Section.nFlat, Section.sourceColumns, htable, hkind]
    omega
  have hns : (s.consTable gamma).nShift = 0 := by
    show s.nShift = _
    simp [Section.nShift, htable]
  rw [Section.TrueAt, flatAt, nextAt, hnf, hns, List.range_add, List.range_add, List.map_append,
    List.map_append, ← flatMap_grid _ 13 8]
  simp only [Section.expand, htable, hkind, ↓reduceIte, List.range_one, List.map_cons,
    List.map_nil, List.map_map, List.range_zero]
  refine Prod.ext ?_ rfl
  show ((List.range 8).flatMap fun k =>
      values.getD (2 * k) 0 :: List.replicate 11 0 ++ [values.getD (2 * k + 1) 0])
    ++ [mleOfIndex pt] ++ values.drop 16 = _
  rw [hidx, drop_eq_map hlen hhelp, List.append_assoc]
  refine congrArg₂ (· ++ ·) (flatMap_congr' fun k hk => ?_) (by
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      Nat.add_zero])
  have hk := List.mem_range.mp hk
  rw [range13, hfp k hk, hacc k hk]
  simp only [List.map_cons, List.map_nil, hzero k hk _ (Nat.le_refl 1) (by omega),
    hzero k hk 2 (by omega) (by omega), hzero k hk 3 (by omega) (by omega),
    hzero k hk 4 (by omega) (by omega), hzero k hk 5 (by omega) (by omega),
    hzero k hk 6 (by omega) (by omega), hzero k hk 7 (by omega) (by omega),
    hzero k hk 8 (by omega) (by omega), hzero k hk 9 (by omega) (by omega),
    hzero k hk 10 (by omega) (by omega), hzero k hk 11 (by omega) (by omega)]
  rfl

/-! ## What the statements say -/

variable (P Q H : List EF) (beta : List EF) (logMemory lb fixedOffset : ℕ)
  (wh : List (Table × ℕ))

/-- The statement on the helpers' polynomial of a section's helpers. -/
def helperStatement (nVars : ℕ) (s : Section) (values pt : List EF) : SparseStatement :=
  { totalNumVariables := nVars, point := pt,
    values := (List.range (5 * s.groups.length)).map fun i =>
      ((s.helperOffset >>> s.logRows) + i,
        values.getD ((match s.table with
          | some t => t.nColumns
          | none => 16) + i) 0) }

/-- The memory's evaluations are the witness's. -/
theorem memory_trueAt {nVars : ℕ} {s : Section} {values pt : List EF} (htable : s.table = none)
    (hkind : s.kind = 0) (hpt : pt.length = s.logRows)
    (hlen : values.length = 16 + 5 * s.groups.length)
    (h1 : Statement.Holds P
      ({ totalNumVariables := nVars, point := pt,
         values := (List.range 8).flatMap fun k =>
        [(k, values.getD (2 * k) 0), (8 + k, values.getD (2 * k + 1) 0)] } : SparseStatement))
    (h2 : Statement.Holds H (helperStatement nVars s values pt)) :
    s.TrueAt (sectionWitness P Q H beta logMemory lb fixedOffset wh s) gamma values pt := by
  refine trueAt_memory gamma htable hkind hlen (fun c hc => ?_) ?_ (fun j hj => ?_)
  · by_cases hmod : c % 2 = 0
    · have := h1 (c / 2, values.getD (2 * (c / 2)) 0) (List.mem_flatMap.mpr
        ⟨c / 2, List.mem_range.mpr (by omega), by simp⟩)
      rw [show 2 * (c / 2) = c by omega] at this
      simpa [sectionWitness, htable, hkind, hc, hmod, hpt] using this
    · have := h1 (8 + c / 2, values.getD (2 * (c / 2) + 1) 0) (List.mem_flatMap.mpr
        ⟨c / 2, List.mem_range.mpr (by omega), by simp⟩)
      rw [show 2 * (c / 2) + 1 = c by omega] at this
      simpa [sectionWitness, htable, hkind, hc, hmod, hpt] using this
  · have := evalML_index pt
    rw [hpt] at this
    simpa [sectionWitness, htable, hkind, indexTable] using this.symm
  · have := h2 (s.helperOffset >>> s.logRows + j, values.getD (16 + j) 0) (List.mem_map.mpr
      ⟨j, List.mem_range.mpr hj, by simp [htable]⟩)
    simpa [sectionWitness, htable, hkind, helperStatement, hpt,
      show 16 + (1 + j) - 17 = j by omega] using this

/-- The bytecode's evaluations are the witness's. -/
theorem bytecode_trueAt {nVars : ℕ} {s : Section} {values pt : List EF} (hbeta : beta.length = 4)
    (htable : s.table = none) (hkind : s.kind ≠ 0) (hpt : pt.length = s.logRows)
    (hlen : values.length = 16 + 5 * s.groups.length)
    (h1 : Statement.Holds P
      ({ totalNumVariables := nVars, point := pt,
         values := (List.range 8).map fun k =>
        (((2 * 2 ^ logMemory) >>> s.logRows) + k, values.getD (2 * k + 1) 0) } : SparseStatement))
    (h3 : Statement.Holds Q
      ({ totalNumVariables := nVars, point := pt ++ beta,
         values := (List.range 8).map fun k =>
        ((fixedOffset >>> (s.logRows + 4)) + k, values.getD (2 * k) 0) } : SparseStatement))
    (h2 : Statement.Holds H (helperStatement nVars s values pt)) :
    s.TrueAt (sectionWitness P Q H beta logMemory lb fixedOffset wh s) gamma values pt := by
  refine trueAt_bytecode gamma htable hkind hlen (fun k hk => ?_) (fun k hk j hj1 hj2 => ?_)
    (fun k hk => ?_) ?_ (fun j hj => ?_)
  · have := h3 (fixedOffset >>> (s.logRows + 4) + k, values.getD (2 * k) 0) (List.mem_map.mpr
      ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hsplit := evalML_split pt beta
      (blockAt Q (s.logRows + 4) (fixedOffset >>> (s.logRows + 4) + k))
      (by rw [length_blockAt, hpt, hbeta])
    rw [hbeta, hpt, show (2 : ℕ) ^ 4 = 16 from rfl] at hsplit
    have hcol : (sectionWitness P Q H beta logMemory lb fixedOffset wh s).cols (k * 13 + 0)
        = (List.range (2 ^ s.logRows)).map fun r => evalMultilinearByEvals
          (((blockAt Q (s.logRows + 4) (fixedOffset >>> (s.logRows + 4) + k)).drop
            (r * 16)).take 16) beta := by
      simp [sectionWitness, htable, hkind, show k * 13 < 104 by omega]
    rw [hcol, ← hsplit]
    simpa [hpt, hbeta] using this
  · have hcol : (sectionWitness P Q H beta logMemory lb fixedOffset wh s).cols (k * 13 + j) = List.replicate (2 ^ s.logRows) 0 := by
      simp [sectionWitness, htable, hkind, show k * 13 + j < 104 by omega,
        show j % 13 ≠ 0 by omega, show j % 13 ≠ 12 by omega]
    rw [hcol, ← hpt]
    exact evalML_replicate_zero pt
  · have := h1 ((2 * 2 ^ logMemory) >>> s.logRows + k, values.getD (2 * k + 1) 0)
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hcol : (sectionWitness P Q H beta logMemory lb fixedOffset wh s).cols (k * 13 + 12)
        = blockAt P s.logRows ((2 * 2 ^ logMemory) >>> s.logRows + k) := by
      simp [sectionWitness, htable, hkind, show k * 13 + 12 < 104 by omega,
        show (k * 13 + 12) / 13 = k by omega]
    rw [hcol]
    simpa [hpt] using this
  · have := evalML_index pt
    rw [hpt] at this
    simpa [sectionWitness, htable, hkind, indexTable] using this.symm
  · have := h2 (s.helperOffset >>> s.logRows + j, values.getD (16 + j) 0) (List.mem_map.mpr
      ⟨j, List.mem_range.mpr hj, by simp [htable]⟩)
    simpa [sectionWitness, htable, hkind, helperStatement, hpt,
      show 8 * 13 + (1 + j) - 105 = j by omega] using this

/-- A table's evaluations are the witness's. -/
theorem table_trueAt {nVars : ℕ} {s : Section} {t : Table} {values pt : List EF}
    (htable : s.table = some t) (hpt : pt.length = s.logRows)
    (hlen : values.length = t.nColumns + 5 * s.groups.length + t.nShift)
    (h1 : Statement.Holds P
      ({ totalNumVariables := nVars, point := pt,
         values := (values.take t.nColumns).zipIdx.map fun (v, c) =>
        ((tableOffset logMemory lb wh t.name >>> s.logRows) + c, v) } : SparseStatement))
    (hsh : (values.drop (t.nColumns + 5 * s.groups.length)).isEmpty = false →
      Statement.Holds P
        ({ totalNumVariables := nVars, point := pt,
           values := (values.drop (t.nColumns + 5 * s.groups.length)).zipIdx.map fun (v, c) =>
          ((tableOffset logMemory lb wh t.name >>> s.logRows) + c, v),
           isNext := true } : SparseStatement))
    (h2 : Statement.Holds H (helperStatement nVars s values pt)) :
    s.TrueAt (sectionWitness P Q H beta logMemory lb fixedOffset wh s) gamma values pt := by
  refine trueAt_table gamma htable hlen (fun c hc => ?_) (fun c hc => ?_)
  · by_cases hcn : c < t.nColumns
    · have := h1 (tableOffset logMemory lb wh t.name >>> s.logRows + c, values.getD c 0)
        (List.mem_map.mpr ⟨(values.getD c 0, c), List.mk_mem_zipIdx_iff_getElem?.mpr (by
          rw [List.getElem?_take_of_lt hcn, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega)]
          rfl), rfl⟩)
      simpa [sectionWitness, htable, hcn, hpt] using this
    · have := h2 (s.helperOffset >>> s.logRows + (c - t.nColumns),
          values.getD (t.nColumns + (c - t.nColumns)) 0)
        (List.mem_map.mpr ⟨c - t.nColumns, List.mem_range.mpr (by omega), by simp [htable]⟩)
      rw [show t.nColumns + (c - t.nColumns) = c by omega] at this
      simpa [sectionWitness, htable, hcn, helperStatement, hpt] using this
  · have hne : (values.drop (t.nColumns + 5 * s.groups.length)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_drop]
      omega
    have := hsh hne (tableOffset logMemory lb wh t.name >>> s.logRows + c,
        values.getD (t.nColumns + 5 * s.groups.length + c) 0)
      (List.mem_map.mpr ⟨(values.getD (t.nColumns + 5 * s.groups.length + c) 0, c),
        List.mk_mem_zipIdx_iff_getElem?.mpr (by
          rw [List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          rfl), rfl⟩)
    simpa [sectionWitness, htable, hpt] using this

/-! ## The statements of the three polynomials -/

theorem find?_key {α : Type} (key : α → ℕ) : ∀ {l : List α} {x : α}, (l.map key).Nodup → x ∈ l →
    l.find? (fun y => key y == key x) = some x
  | [], _, _, hx => absurd hx List.not_mem_nil
  | a :: l, x, hn, hx => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : key a ≠ key x := fun h => hn.1 (by rw [h]; exact List.mem_map_of_mem hx)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact find?_key key hn.2 hx

theorem kinds_nodup {secs : List Section}
    (hperm : (secs.map Section.core).Perm (baseSections logMemory lb wh)) :
    (secs.map (·.kind)).Nodup := by
  have h1 : (secs.map Section.core).map (·.kind) = secs.map (·.kind) := by
    rw [List.map_map]
    rfl
  have h2 : (baseSections logMemory lb wh).map (·.kind)
      = 0 :: 1 :: (List.range' 0 wh.length).map (2 + ·) := by
    rw [← List.zipIdx_map_snd 0 wh, baseSections, List.map_append, List.map_map, List.map_map]
    rfl
  rw [← h1]
  refine (hperm.map _).nodup_iff.mpr ?_
  rw [h2]
  simp only [List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
  refine ⟨⟨by omega, fun x _ => by omega⟩, fun x _ => by omega, ?_⟩
  exact List.Nodup.map (fun a b h => by omega) List.nodup_range'

variable {secs : List Section} {claims : List (List EF)} {sc : List EF} {nVars : ℕ}
  {initial fixed : List SparseStatement}

theorem mem_helpers {s : Section} {values : List EF} (hx : (s, values) ∈ List.zip secs claims) :
    helperStatement nVars s values (naturalPoint sc s.logRows)
      ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims sc beta wh initial fixed).getD
        2 [] :=
  List.mem_map.mpr ⟨(s, values), hx, rfl⟩

theorem mem_slices {s : Section} {values : List EF} {st : SparseStatement}
    (hx : (s, values) ∈ List.zip secs claims)
    (hst : (if s.kind = 0 then
        some ({ totalNumVariables := nVars, point := naturalPoint sc s.logRows,
                values := (List.range 8).flatMap fun k =>
                  [(k, values.getD (2 * k) 0), (8 + k, values.getD (2 * k + 1) 0)] }
          : SparseStatement)
      else if s.kind = 1 then
        some { totalNumVariables := nVars, point := naturalPoint sc s.logRows,
               values := (List.range 8).map fun k =>
                 (((2 * 2 ^ logMemory) >>> s.logRows) + k, values.getD (2 * k + 1) 0) }
      else none) = some st) :
    st ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims sc beta wh initial fixed).getD
      0 [] :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨(s, values), hx, hst⟩))

theorem mem_program {s : Section} {values : List EF} (hx : (s, values) ∈ List.zip secs claims)
    (hkind : s.kind = 1) :
    ({ totalNumVariables := nVars, point := naturalPoint sc s.logRows ++ beta,
       values := (List.range 8).map fun k =>
         ((fixedOffset >>> (s.logRows + 4)) + k, values.getD (2 * k) 0) } : SparseStatement)
      ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims sc beta wh initial fixed).getD
        1 [] :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨(s, values), hx, by simp [hkind]⟩)

theorem mem_columns {s : Section} {values : List EF} {t : Table} {h i : ℕ} {st : SparseStatement}
    (hi : ((t, h), i) ∈ wh.zipIdx)
    (hfind : (List.zip secs claims).find? (fun y => y.1.kind == 2 + i) = some (s, values))
    (hst : st ∈ (if (values.drop (t.nColumns + 5 * s.groups.length)).isEmpty then []
        else [({ totalNumVariables := nVars, point := naturalPoint sc h,
                 values := (values.drop (t.nColumns + 5 * s.groups.length)).zipIdx.map
                   fun (v, c) => ((tableOffset logMemory lb wh t.name >>> h) + c, v),
                 isNext := true } : SparseStatement)])
      ++ [{ totalNumVariables := nVars, point := naturalPoint sc h,
            values := (values.take t.nColumns).zipIdx.map
              fun (v, c) => ((tableOffset logMemory lb wh t.name >>> h) + c, v) }]) :
    st ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims sc beta wh initial fixed).getD
      0 [] := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨((t, h), i), hi, ?_⟩)
  show st ∈ _ ++ _ ++ _
  rw [List.append_assoc]
  refine List.mem_append_right _ ?_
  simp only [hfind]
  exact hst

/-- **The evaluations the proof gives are the witness's**, at the sumcheck's point, if the
statements on the three polynomials hold. -/
theorem grouped_trueAt (hbeta : beta.length = 4)
    (hperm : (secs.map Section.core).Perm (baseSections logMemory lb wh))
    (hlen : claims.length = secs.length)
    (hclaims : ∀ x ∈ List.zip secs claims, x.2.length = x.1.claimCount)
    (hsc : ∀ s ∈ secs, s.logRows ≤ sc.length)
    (hP : ∀ st ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims sc beta wh initial
      fixed).getD 0 [], Statement.Holds P st)
    (hQ : ∀ st ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims sc beta wh initial
      fixed).getD 1 [], Statement.Holds Q st)
    (hH : ∀ st ∈ (groupedStatements nVars logMemory lb fixedOffset secs claims sc beta wh initial
      fixed).getD 2 [], Statement.Holds H st) :
    ∀ x ∈ List.zip secs claims,
      x.1.TrueAt (sectionWitness P Q H beta logMemory lb fixedOffset wh x.1) gamma x.2
        (naturalPoint sc x.1.logRows) := by
  rintro ⟨s, values⟩ hx
  have hs : s ∈ secs := (List.of_mem_zip hx).1
  have hpt : (naturalPoint sc s.logRows).length = s.logRows := by
    rw [naturalPoint, List.length_reverse, length_lastN (hsc s hs)]
  have hvl : values.length = s.claimCount := hclaims _ hx
  have hhelp := hH _ (mem_helpers (nVars := nVars) (sc := sc) (initial := initial) (fixed := fixed)
    beta logMemory lb fixedOffset wh hx)
  have hcore : s.core ∈ baseSections logMemory lb wh :=
    hperm.subset (List.mem_map_of_mem hs)
  rw [baseSections, List.mem_append, List.mem_cons, List.mem_cons, List.mem_nil_iff,
    or_false] at hcore
  rcases hcore with (hc | hc) | hc
  · have hkind : s.kind = 0 := congrArg Section.kind hc
    have htable : s.table = none := congrArg Section.table hc
    have hgroups : s.groups = [8] := congrArg Section.groups hc
    refine memory_trueAt gamma P Q H beta logMemory lb fixedOffset wh htable hkind hpt
      (by rw [hvl, Section.claimCount, htable]) ?_ hhelp
    exact hP _ (mem_slices beta logMemory lb fixedOffset wh hx (by simp [hkind]))
  · have hkind : s.kind = 1 := congrArg Section.kind hc
    have htable : s.table = none := congrArg Section.table hc
    refine bytecode_trueAt gamma P Q H beta logMemory lb fixedOffset wh hbeta htable
      (by rw [hkind]; decide) hpt (by rw [hvl, Section.claimCount, htable]) ?_ ?_ hhelp
    · exact hP _ (mem_slices beta logMemory lb fixedOffset wh hx
        (by simp [hkind]))
    · exact hQ _ (mem_program beta logMemory lb fixedOffset wh hx hkind)
  · obtain ⟨⟨⟨t, h⟩, i⟩, hi, hc⟩ := List.mem_map.mp hc
    have hkind : s.kind = 2 + i := (congrArg Section.kind hc).symm
    have htable : s.table = some t := (congrArg Section.table hc).symm
    have hrows : s.logRows = h := (congrArg Section.logRows hc).symm
    have hnodup : ((List.zip secs claims).map fun y => y.1.kind).Nodup := by
      have := kinds_nodup logMemory lb wh hperm
      have hz := List.map_fst_zip (l₁ := secs) (l₂ := claims) (by omega)
      rwa [← hz, List.map_map] at this
    have hfind : (List.zip secs claims).find? (fun y => y.1.kind == 2 + i) = some (s, values) := by
      have := find?_key (fun y : Section × List EF => y.1.kind) hnodup hx
      rwa [show (fun y : Section × List EF => y.1.kind == (s, values).1.kind)
        = fun y => y.1.kind == 2 + i from by rw [← hkind]] at this
    subst hrows
    refine table_trueAt gamma P Q H beta logMemory lb fixedOffset wh htable hpt
      (by simp only [hvl, Section.claimCount, htable]; omega) ?_ (fun hne => ?_) hhelp
    · exact hP _ (mem_columns beta logMemory lb fixedOffset wh hi hfind
        (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    · exact hP _ (mem_columns beta logMemory lb fixedOffset wh hi hfind
        (List.mem_append_left _ (by rw [hne]; exact List.mem_singleton.mpr rfl)))

end ZkLeanVM.Terminal
