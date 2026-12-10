module

public import ZkLeanVM.Terminal.Cells

@[expose] public section

/-!
# The terminal proof's witness

The witness the terminal proof's sections read from its three polynomials (`groupedWitness`):
the execution's `P`, laid out as the plain proof's stacked polynomial; the fixed one `Q`, which
holds the program; and the helpers' `H`.

With this witness, the fractions of all rows of all sections are, in another order, the
fractions of the cells of the plain proof's bus on the witness `P` holds (`grouped_cells`). So
if no denominator is zero and the fractions add up to zero, as `grouped_sound` gives, the bus is
balanced (`grouped_balanced`), but for bad challenges.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup ZkLeanVM.Vm

/-! ## The tables' lookups -/

/-- Each table's lookups are its buses after the first, and read columns of the table. -/
theorem tables_read : ∀ t ∈ tables, t.buses.filter (!·.cols.isEmpty) = t.buses.tail
    ∧ ∀ y ∈ busTerms t.buses.tail, ∀ c ∈ y.1.columnsAt y.2, c < t.nColumns := by
  intro t ht
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨rfl, by decide⟩
  · exact ⟨rfl, by decide⟩
  · exact ⟨rfl, by decide⟩

/-! ## The sections -/

/-- A section without the place of its helpers. -/
def Section.core (s : Section) : Section := { s with helperOffset := 0 }

/-- The sections, before they are sorted and their helpers placed. -/
def baseSections (logMemory lb : ℕ) (wh : List (Table × ℕ)) : List Section :=
  [{ kind := 0, table := none, logRows := logMemory - 3, groups := [8] },
   { kind := 1, table := none, logRows := lb - 3, groups := [8] }]
    ++ wh.zipIdx.map fun ((t, h), i) =>
      { kind := 2 + i, table := some t, logRows := h,
        groups := (List.range ((t.nBusInteractions + 7) / 8)).map fun g =>
          min 8 (t.nBusInteractions - 8 * g) }

theorem foldl_core (l : List Section) : ∀ acc : List Section × ℕ,
    (l.foldl (fun (acc : List Section × ℕ) s =>
      (acc.1 ++ [{ s with helperOffset := acc.2 }], acc.2 + s.groups.length * 2 ^ s.logRows * 5))
      acc).1.map Section.core = acc.1.map Section.core ++ l.map Section.core := by
  induction l with
  | nil => intro acc; simp
  | cons s l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_append, List.map_cons, List.append_assoc]
    rfl

/-- **The layout's sections are the base sections**, sorted and with their helpers placed. -/
theorem layout_core (logMemory lb : ℕ) (wh : List (Table × ℕ)) :
    ((layout logMemory lb wh).1.map Section.core).Perm (baseSections logMemory lb wh) := by
  have hbase : (baseSections logMemory lb wh).map Section.core = baseSections logMemory lb wh := by
    simp only [baseSections, List.map_append, List.map_cons, List.map_nil, List.map_map]
    rfl
  show List.Perm ((((baseSections logMemory lb wh).mergeSort _).foldl _ ([], 0)).1.map
    Section.core) _
  rw [foldl_core, List.map_nil, List.nil_append]
  exact ((List.mergeSort_perm _ _).map _).trans (List.Perm.of_eq hbase)

/-! ## The witness -/

variable (P Q H : List EF) (gamma : EF) (beta : List EF) (logMemory lb fixedOffset : ℕ)
  (wh : List (Table × ℕ))

/-- **A section's witness**, from the three polynomials. A table's columns are the stacked
polynomial's; the memory's are 8 slices of the memory and of its multiplicities; the bytecode's
are 8 slices of the instructions' fingerprints, read from the fixed polynomial, and of their
multiplicities; then the row's index, and the helpers. -/
def sectionWitness (s : Section) : TableWitness :=
  let h := s.logRows
  let helper (j : ℕ) := blockAt H h (s.helperOffset >>> h + j)
  match s.table with
  | some t =>
    { cols := fun c =>
        if c < t.nColumns then blockAt P h (tableOffset logMemory lb wh t.name >>> h + c)
        else helper (c - t.nColumns)
      next := fun c => nextBlock P h (tableOffset logMemory lb wh t.name >>> h + c)
      pnum := []
      pden := [] }
  | none =>
    if s.kind = 0 then
      { cols := fun c =>
          if c < 16 then blockAt P h (if c % 2 = 0 then c / 2 else 8 + c / 2)
          else if c = 16 then indexTable h else helper (c - 17)
        pnum := []
        pden := [] }
    else
      { cols := fun c =>
          if c < 104 then
            if c % 13 = 0 then (List.range (2 ^ h)).map fun r => evalMultilinearByEvals
              (((blockAt Q (h + 4) (fixedOffset >>> (h + 4) + c / 13)).drop (r * 16)).take 16) beta
            else if c % 13 = 12 then blockAt P h ((2 * 2 ^ logMemory) >>> h + c / 13)
            else List.replicate (2 ^ h) 0
          else if c = 104 then indexTable h else helper (c - 105)
        pnum := []
        pden := [] }

/-- The sections' witnesses, by name. -/
def groupedWitness (secs : List Section) (name : String) : TableWitness :=
  match secs.find? (·.name == name) with
  | some s => sectionWitness P Q H beta logMemory lb fixedOffset wh s
  | none => { cols := fun _ => [], pnum := [], pden := [] }

theorem groupedWitness_eq {secs : List Section} (hnodup : (secs.map (·.name)).Nodup)
    {s : Section} (hs : s ∈ secs) :
    groupedWitness P Q H beta logMemory lb fixedOffset wh secs s.name
      = sectionWitness P Q H beta logMemory lb fixedOffset wh s := by
  have hfind : secs.find? (·.name == s.name) = some s := by
    induction secs with
    | nil => simp at hs
    | cons y l ih =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hs with rfl | hs
      · simp
      · have hne : y.name ≠ s.name := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨s, hs, rfl⟩)
        rw [List.find?_cons_of_neg (by simpa using hne)]
        exact ih hnodup.2 hs
  rw [groupedWitness, hfind]

/-! ## The cells of a section -/

/-- The fractions of the cells of the plain proof's bus that a section's fractions are. -/
noncomputable def target (W : Witness) (bytecode : List F) (s : Section) : List (EF × EF) :=
  match s.table with
  | some t => ((tableCells (ptup W (t, s.logRows)) (t, s.logRows) (W.table t.name)).filterMap
      id).map (cellFrac gamma beta)
  | none =>
    if s.kind = 0 then ((memoryCells W logMemory).filterMap id).map (cellFrac gamma beta)
    else ((bytecodeCells W bytecode lb).filterMap id).map (cellFrac gamma beta)

theorem mul_pow_add_lt {k r n : ℕ} (hk : k < 8) (hr : r < n) : k * n + r < 8 * n := by
  have : k * n ≤ 7 * n := Nat.mul_le_mul_right _ (by omega)
  omega

theorem pow_sub_three {n : ℕ} (hn : 3 ≤ n) : 2 ^ n = 8 * 2 ^ (n - 3) := by
  rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]
  congr 1
  omega

/-- **A section's fractions are its cells'**, in another order. -/
theorem section_fractions {bytecode : List F} (hbeta : beta.length = 4) (hlm : 3 ≤ logMemory)
    (hlb : 3 ≤ lb) (hlbm : lb ≤ logMemory) (hbc : bytecode.length = 2 ^ (lb + 4))
    (hwh : ∀ x ∈ wh, x.1 ∈ tables) (hnodup : (wh.map (·.1.name)).Nodup)
    (hQ : ∀ k < 8, ∀ r < 2 ^ (lb - 3),
      ((blockAt Q (lb - 3 + 4) (fixedOffset >>> (lb - 3 + 4) + k)).drop (r * 16)).take 16
        = ((bytecode.map EF.ofBase).drop ((k * 2 ^ (lb - 3) + r) * 16)).take 16)
    {s : Section} (hs : s.core ∈ baseSections logMemory lb wh) :
    (s.allFractions gamma (sectionWitness P Q H beta logMemory lb fixedOffset wh s)
        (evalEq beta)).Perm
      (target gamma beta logMemory lb (stackedWitness P gamma (evalEq beta) logMemory lb wh)
        bytecode s) := by
  simp only [baseSections, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hs
  rcases hs with hs | hs | ⟨⟨⟨t, h⟩, i⟩, hx, hs⟩
  · -- the memory
    have hkind : s.kind = 0 := congrArg Section.kind hs
    have htable : s.table = none := congrArg Section.table hs
    have hrows : s.logRows = logMemory - 3 := congrArg Section.logRows hs
    have hpow := pow_sub_three hlm
    rw [← hrows] at hpow
    simp only [target, htable, hkind, ↓reduceIte]
    refine memory_fractions gamma hbeta hlm hkind htable hrows (fun k hk r hr => ?_)
      (fun k hk r hr => ?_) (fun r hr => ?_)
    · have hlt := mul_pow_add_lt hk hr
      simp only [sectionWitness, htable, hkind, ↓reduceIte, show 2 * k < 16 by omega,
        show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, stackedWitness, blockAt_getD, hr,
        hpow, hlt]
      congr 1
      ring
    · have hlt := mul_pow_add_lt hk hr
      simp only [sectionWitness, htable, hkind, ↓reduceIte, show 2 * k + 1 < 16 by omega,
        show (2 * k + 1) % 2 ≠ 0 by omega, show (2 * k + 1) / 2 = k by omega, stackedWitness,
        blockAt_getD, hr, hpow, hlt]
      congr 1
      ring
    · simp [sectionWitness, htable, hkind, indexTable, List.getD_eq_getElem?_getD, hr]
  · -- the bytecode
    have hkind : s.kind = 1 := congrArg Section.kind hs
    have htable : s.table = none := congrArg Section.table hs
    have hrows : s.logRows = lb - 3 := congrArg Section.logRows hs
    have hpow := pow_sub_three hlb
    rw [← hrows] at hpow
    simp only [target, htable, hkind, one_ne_zero, ↓reduceIte]
    refine bytecode_fractions gamma hbeta hlb hbc (by omega) htable hrows (fun k hk r hr => ?_)
      (fun k hk r hr => ?_) (fun r hr => ?_)
    · have := hQ k hk r (by rw [← hrows]; exact hr)
      rw [← hrows] at this
      simp [sectionWitness, htable, hkind, show 13 * k < 104 by omega, List.getD_eq_getElem?_getD,
        hr, this]
    · have hlt := mul_pow_add_lt hk hr
      have hshift : (2 * 2 ^ logMemory) >>> s.logRows * 2 ^ s.logRows
          = (2 * 2 ^ logMemory) >>> lb * 2 ^ lb := by
        have h2 : 2 * 2 ^ logMemory = 2 ^ (logMemory + 1) := by rw [pow_succ]; ring
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, h2,
          Nat.div_mul_cancel (pow_dvd_pow 2 (by omega)),
          Nat.div_mul_cancel (pow_dvd_pow 2 (by omega))]
      have hcol : (sectionWitness P Q H beta logMemory lb fixedOffset wh s).cols (13 * k + 12)
          = blockAt P s.logRows ((2 * 2 ^ logMemory) >>> s.logRows + k) := by
        simp [sectionWitness, htable, hkind, show 13 * k + 12 < 104 by omega,
          show (13 * k + 12) / 13 = k by omega]
      have hlt' : k * 2 ^ s.logRows + r < 2 ^ lb := hpow ▸ hlt
      rw [hcol, blockAt_getD]
      show _ = (blockAt P lb ((2 * 2 ^ logMemory) >>> lb)).getD (k * 2 ^ s.logRows + r) 0
      rw [blockAt_getD, ← hshift]
      simp only [hr, hlt', ↓reduceIte]
      congr 1
      ring
    · simp [sectionWitness, htable, hkind, indexTable, List.getD_eq_getElem?_getD, hr]
  · -- a table
    have hxm : (t, h) ∈ wh := List.fst_mem_of_mem_zipIdx hx
    have htable : s.table = some t := (congrArg Section.table hs).symm
    have hrows : s.logRows = h := (congrArg Section.logRows hs).symm
    have ht := hwh _ hxm
    have hT := stackedWitness_table P gamma (evalEq beta) logMemory lb hnodup hxm
    simp only [target, htable, hrows]
    refine table_fractions gamma hbeta ht htable hrows (tables_read t ht).1
      (tables_shape t ht).2.2.1 (tables_read t ht).2 (fun c hc r hr => ?_) (fun c hc r hr => ?_)
      (fun r hr => ?_) (fun r => rfl)
    · simp only [sectionWitness, htable, hrows, hc, ↓reduceIte, hT]
    · simp only [sectionWitness, htable, hrows, hT]
    · simp only [hT]
      simp [constraintTable, List.getD_eq_getElem?_getD, hr]
      rfl

/-! ## All the cells -/

theorem filterMap_replicate_none {α : Type} : ∀ n : ℕ,
    (List.replicate n (none : Option α)).filterMap id = []
  | 0 => rfl
  | n + 1 => by simp

theorem filterMap_flatMap {α β : Type} (f : α → List (Option β)) : ∀ l : List α,
    (l.flatMap f).filterMap id = l.flatMap fun x => (f x).filterMap id
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.filterMap_append, filterMap_flatMap f l, List.flatMap_cons]

theorem sum_map_flatMap {α β : Type} (F : α → List β) (φ : β → EF) : ∀ l : List α,
    ((l.flatMap F).map φ).sum = (l.map fun s => ((F s).map φ).sum).sum
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_map_flatMap F φ l, List.map_cons,
      List.sum_cons]

theorem map_zipIdx {α β : Type} (g : α → β) : ∀ (l : List α) (n : ℕ),
    (l.zipIdx n).map (fun x => g x.1) = l.map g
  | [], _ => rfl
  | a :: l, n => by simp [List.zipIdx_cons, map_zipIdx g l (n + 1)]

theorem flatMap_zipIdx {α β : Type} (g : α → List β) : ∀ (l : List α) (n : ℕ),
    (l.zipIdx n).flatMap (fun x => g x.1) = l.flatMap g
  | [], _ => rfl
  | a :: l, n => by simp [List.zipIdx_cons, flatMap_zipIdx g l (n + 1)]

theorem names_nodup {secs : List Section}
    (hnames : ("memory" :: "bytecode" :: wh.map (·.1.name)).Nodup)
    (hperm : (secs.map Section.core).Perm (baseSections logMemory lb wh)) :
    (secs.map (·.name)).Nodup := by
  have h1 : (secs.map Section.core).map (·.name) = secs.map (·.name) := by
    rw [List.map_map]
    rfl
  have h2 : (baseSections logMemory lb wh).map (·.name)
      = "memory" :: "bytecode" :: wh.map (·.1.name) := by
    rw [baseSections, List.map_append, List.map_map, ← map_zipIdx (fun x => x.1.name) wh 0]
    rfl
  rw [← h1]
  exact (hperm.map _).nodup_iff.mpr (h2 ▸ hnames)

/-- **The fractions of all rows of all sections are the fractions of the bus's cells**, in
another order. -/
theorem grouped_cells {bytecode : List F} {secs : List Section} (hbeta : beta.length = 4)
    (hlm : 3 ≤ logMemory) (hlb : 3 ≤ lb) (hlbm : lb ≤ logMemory)
    (hbc : bytecode.length = 2 ^ (lb + 4)) (hwh : ∀ x ∈ wh, x.1 ∈ tables)
    (hnames : ("memory" :: "bytecode" :: wh.map (·.1.name)).Nodup)
    (hQ : ∀ k < 8, ∀ r < 2 ^ (lb - 3),
      ((blockAt Q (lb - 3 + 4) (fixedOffset >>> (lb - 3 + 4) + k)).drop (r * 16)).take 16
        = ((bytecode.map EF.ofBase).drop ((k * 2 ^ (lb - 3) + r) * 16)).take 16)
    (hperm : (secs.map Section.core).Perm (baseSections logMemory lb wh)) (lbPad nVars : ℕ) :
    (secs.flatMap fun s => s.allFractions gamma
        (groupedWitness P Q H beta logMemory lb fixedOffset wh secs s.name) (evalEq beta)).Perm
      (((allCells (stackedWitness P gamma (evalEq beta) logMemory lb wh) (ptup (stackedWitness P gamma (evalEq beta) logMemory lb wh)) logMemory lb lbPad nVars
        bytecode (sortTablesByHeight wh)).filterMap id).map (cellFrac gamma beta)) := by
  have hnodup : (wh.map (·.1.name)).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnames).2).2
  have hsec := names_nodup logMemory lb wh hnames hperm
  have h1 := List.Perm.flatMap_left secs (f := fun s => s.allFractions gamma
      (groupedWitness P Q H beta logMemory lb fixedOffset wh secs s.name) (evalEq beta))
    (g := target gamma beta logMemory lb (stackedWitness P gamma (evalEq beta) logMemory lb wh) bytecode) fun s hs => by
    show (s.allFractions gamma (groupedWitness P Q H beta logMemory lb fixedOffset wh secs s.name)
      (evalEq beta)).Perm _
    rw [groupedWitness_eq P Q H beta logMemory lb fixedOffset wh hsec hs]
    exact section_fractions P Q H gamma beta logMemory lb fixedOffset wh hbeta hlm hlb hlbm hbc
      hwh hnodup hQ (hperm.mem_iff.mp (List.mem_map_of_mem hs))
  have h2 : secs.flatMap (target gamma beta logMemory lb (stackedWitness P gamma (evalEq beta) logMemory lb wh) bytecode)
      = (secs.map Section.core).flatMap (target gamma beta logMemory lb (stackedWitness P gamma (evalEq beta) logMemory lb wh) bytecode) := by
    rw [List.flatMap_map]
    rfl
  have h3 := hperm.flatMap_right (target gamma beta logMemory lb (stackedWitness P gamma (evalEq beta) logMemory lb wh) bytecode)
  have h4 : (baseSections logMemory lb wh).flatMap (target gamma beta logMemory lb (stackedWitness P gamma (evalEq beta) logMemory lb wh) bytecode)
      = ((memoryCells (stackedWitness P gamma (evalEq beta) logMemory lb wh) logMemory).filterMap id).map (cellFrac gamma beta)
        ++ (((bytecodeCells (stackedWitness P gamma (evalEq beta) logMemory lb wh) bytecode lb).filterMap id).map (cellFrac gamma beta)
        ++ wh.flatMap (fun x : Table × ℕ => ((tableCells (ptup (stackedWitness P gamma (evalEq beta) logMemory lb wh) x) x
      ((stackedWitness P gamma (evalEq beta) logMemory lb wh).table x.1.name)).filterMap id).map (cellFrac gamma beta))) := by
    rw [baseSections, List.flatMap_append, List.flatMap_map, ← flatMap_zipIdx ((fun x : Table × ℕ => ((tableCells (ptup (stackedWitness P gamma (evalEq beta) logMemory lb wh) x) x
      ((stackedWitness P gamma (evalEq beta) logMemory lb wh).table x.1.name)).filterMap id).map (cellFrac gamma beta))) wh 0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  have h5 := (List.mergeSort_perm wh fun a b => a.2 > b.2 || (a.2 == b.2 && a.1.name ≤ b.1.name)
    ).symm.flatMap_right (fun x : Table × ℕ => ((tableCells (ptup (stackedWitness P gamma (evalEq beta) logMemory lb wh) x) x
      ((stackedWitness P gamma (evalEq beta) logMemory lb wh).table x.1.name)).filterMap id).map (cellFrac gamma beta))
  have h6 : ((allCells (stackedWitness P gamma (evalEq beta) logMemory lb wh) (ptup (stackedWitness P gamma (evalEq beta) logMemory lb wh)) logMemory lb lbPad nVars
        bytecode (sortTablesByHeight wh)).filterMap id).map (cellFrac gamma beta)
      = ((memoryCells (stackedWitness P gamma (evalEq beta) logMemory lb wh) logMemory).filterMap id).map (cellFrac gamma beta)
        ++ (((bytecodeCells (stackedWitness P gamma (evalEq beta) logMemory lb wh) bytecode lb).filterMap id).map (cellFrac gamma beta)
        ++ (sortTablesByHeight wh).flatMap (fun x : Table × ℕ => ((tableCells (ptup (stackedWitness P gamma (evalEq beta) logMemory lb wh) x) x
      ((stackedWitness P gamma (evalEq beta) logMemory lb wh).table x.1.name)).filterMap id).map (cellFrac gamma beta))) := by
    rw [allCells]
    simp only [List.filterMap_append, filterMap_replicate_none, List.append_nil, filterMap_flatMap,
      List.map_append, List.map_flatMap, List.append_assoc, List.nil_append]
  rw [h6]
  refine h1.trans ((List.Perm.of_eq h2).trans (h3.trans ((List.Perm.of_eq h4).trans ?_)))
  exact (h5.append_left _).append_left _

/-- **The bus is balanced**, if no fraction's denominator is zero and the fractions add up to
zero, which `grouped_sound` gives, and neither `gamma` nor a coordinate of `beta` is bad. -/
theorem grouped_balanced {bytecode : List F} {secs : List Section} (hbeta : beta.length = 4)
    (hlm : 3 ≤ logMemory) (hlb : 3 ≤ lb) (hlbm : lb ≤ logMemory)
    (hbc : bytecode.length = 2 ^ (lb + 4)) (hwh : ∀ x ∈ wh, x.1 ∈ tables)
    (hnames : ("memory" :: "bytecode" :: wh.map (·.1.name)).Nodup)
    (hQ : ∀ k < 8, ∀ r < 2 ^ (lb - 3),
      ((blockAt Q (lb - 3 + 4) (fixedOffset >>> (lb - 3 + 4) + k)).drop (r * 16)).take 16
        = ((bytecode.map EF.ofBase).drop ((k * 2 ^ (lb - 3) + r) * 16)).take 16)
    (hperm : (secs.map Section.core).Perm (baseSections logMemory lb wh)) (lbPad nVars : ℕ)
    (hden : ∀ s ∈ secs, ∀ f ∈ s.allFractions gamma
      (groupedWitness P Q H beta logMemory lb fixedOffset wh secs s.name) (evalEq beta), f.2 ≠ 0)
    (hsum : (secs.map fun s => ((s.allFractions gamma
      (groupedWitness P Q H beta logMemory lb fixedOffset wh secs s.name) (evalEq beta)).map
        fun f => f.1 * f.2⁻¹).sum).sum = 0) :
    let real := (allCells (stackedWitness P gamma (evalEq beta) logMemory lb wh) (ptup (stackedWitness P gamma (evalEq beta) logMemory lb wh)) logMemory lb lbPad nVars
      bytecode (sortTablesByHeight wh)).filterMap id
    gamma ∉ busGammaBad (fun i : Fin real.length => real[i].1) (fun i => real[i].2) beta.length →
    BusAvoids (fun i : Fin real.length => real[i].1) (fun i => real[i].2) gamma [] beta →
    Balanced real := by
  intro real hgamma hav
  have hp := grouped_cells P Q H gamma beta logMemory lb fixedOffset wh hbeta hlm hlb hlbm hbc hwh
    hnames hQ hperm lbPad nVars
  refine cells_balanced gamma beta (fun d hd => ?_) ?_ hgamma hav
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    cases c with
    | none => exact one_ne_zero
    | some c =>
      have hmem : cellFrac gamma beta c ∈ ((allCells (stackedWitness P gamma (evalEq beta) logMemory lb wh) (ptup (stackedWitness P gamma (evalEq beta) logMemory lb wh)) logMemory lb lbPad nVars
          bytecode (sortTablesByHeight wh)).filterMap id).map (cellFrac gamma beta) :=
        List.mem_map.mpr ⟨c, List.mem_filterMap.mpr ⟨some c, hc, rfl⟩, rfl⟩
      obtain ⟨s, hs, hf⟩ := List.mem_flatMap.mp (hp.mem_iff.mpr hmem)
      exact hden s hs _ hf
  · rw [fracSum_cells]
    have := (hp.map fun f : EF × EF => f.1 * f.2⁻¹).sum_eq
    rw [sum_map_flatMap, hsum, List.map_map] at this
    exact this.symm

/-- **A table's constraints hold on every row** of the witness `P` holds, those after its
precompile bus's two, if its section's own constraints do, which `grouped_sound` gives. -/
theorem grouped_air (hnodup : (wh.map (·.1.name)).Nodup) {s : Section} {t : Table} {h : ℕ}
    (hx : (t, h) ∈ wh) (htable : s.table = some t) (hrows : s.logRows = h) {r : ℕ}
    (hown : ∀ k < s.nConstraints - s.groups.length,
      (s.own (s.rowFlat (sectionWitness P Q H beta logMemory lb fixedOffset wh s) r)
        (s.rowNext (sectionWitness P Q H beta logMemory lb fixedOffset wh s) r)
        (evalEq beta)).getD k 0 = 0) :
    ∀ k, 2 ≤ k → k < t.nConstraints →
      (rowVals (evalEq beta)
        ((stackedWitness P gamma (evalEq beta) logMemory lb wh).table t.name) t r).getD k 0
        = 0 := by
  have hT := stackedWitness_table P gamma (evalEq beta) logMemory lb hnodup hx
  have hflat := Section.take_rowFlat (s := s)
    (w := sectionWitness P Q H beta logMemory lb fixedOffset wh s)
    (Wt := (stackedWitness P gamma (evalEq beta) logMemory lb wh).table t.name) (r := r) htable
    fun c hc => by simp only [sectionWitness, htable, hrows, hc, ↓reduceIte, hT]
  have hnx := Section.rowNext_eq (s := s)
    (w := sectionWitness P Q H beta logMemory lb fixedOffset wh s)
    (Wt := (stackedWitness P gamma (evalEq beta) logMemory lb wh).table t.name) (r := r) htable
    fun c hc => by simp only [sectionWitness, htable, hrows, hT]
  intro k hk2 hkn
  have := hown (k - 2) (by simp only [Section.nConstraints, htable]; omega)
  simp only [Section.own, htable, hflat, hnx] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, show 2 + (k - 2) = k by omega,
    ← List.getD_eq_getElem?_getD] at this
  exact this

end ZkLeanVM.Terminal
