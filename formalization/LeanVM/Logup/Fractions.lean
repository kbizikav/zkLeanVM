module

public import LeanVM.Layout
public import LeanVM.Logup.Claims

@[expose] public section

/-!
# LogUp's fractions

The table of fractions the GKR sums, from a witness: the memory and its multiplicities, the
bytecode's multiplicities, and each table's columns and precompile bus. If the evaluations the
verifier reads are the witness's, the two values `logupClaims` returns are the extensions of the
numerators and of the denominators at the GKR's point (`claims_eq_fractions`).
-/

namespace LeanVM.Logup

open LeanVMStatement LeanVMStatement.Verifier

variable {V : Type} [LinearValue V] (S : LinearSem V)
variable (gamma : EF) (betaEq gkrPoint : List EF)

theorem length_lastN {pt : List EF} {h : ℕ} (hh : h ≤ pt.length) : (lastN pt h).length = h := by
  simp only [lastN, List.length_drop]
  omega

/-! ## A table's fractions -/

/-- A table's witness: its columns, and its precompile bus's numerators and denominators. -/
structure TableWitness where
  cols : ℕ → List EF
  pnum : List EF
  pden : List EF
  /-- The next-row columns the AIR reads. -/
  next : ℕ → List EF := fun _ => []

/-- A lookup's tuple, each entry a constant and a column. -/
def lookupData (bus : Bus) (i : ℕ) (cols : ℕ → List EF) : List (EF × List EF) :=
  (bus.columnsAt i).zipIdx.map fun (c, k) => (if k = 0 then EF.ofBase (natToF i) else 0, cols c)

theorem lookupTuple_eq (bus : Bus) (i : ℕ) (cols : ℕ → List EF) (v : List EF → EF) :
    lookupTuple bus i (fun c => v (cols c)) = (lookupData bus i cols).map fun d => d.1 + v d.2 := by
  simp only [lookupTuple, lookupData, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨c, k⟩ := x
  rfl

/-- The denominators of a lookup, row by row. -/
def lookupDens (h : ℕ) (cols : ℕ → List EF) (x : Bus × ℕ) : List EF :=
  (List.range (2 ^ h)).map fun row =>
    gamma - fingerPrint (EF.ofBase (natToF x.1.domainSep))
      ((lookupData x.1 x.2 cols).map fun d => d.1 + d.2.getD row 0) betaEq

/-- A table's numerators: its precompile bus's, then one for each row of each lookup. -/
def tableNums (x : Table × ℕ) (w : TableWitness) : List EF :=
  w.pnum ++ (busTerms x.1.buses.tail).flatMap fun _ => List.replicate (2 ^ x.2) 1

/-- A table's denominators: its precompile bus's, then each lookup's. -/
def tableDens (x : Table × ℕ) (w : TableWitness) : List EF :=
  w.pden ++ (busTerms x.1.buses.tail).flatMap (lookupDens gamma betaEq x.2 w.cols)

theorem seg_terms_num {h : ℕ} (hh : h ≤ gkrPoint.length) :
    ∀ (terms : List (Bus × ℕ)) (off : ℕ), 2 ^ h ∣ off →
      seg gkrPoint gkrPoint.length off (terms.flatMap fun _ => List.replicate (2 ^ h) 1)
        = termsNum gkrPoint gkrPoint.length h terms off
  | [], _, _ => by simp [seg, termsNum]
  | x :: terms, off, hoff => by
    have hones : evalMultilinearByEvals (List.replicate (2 ^ h) 1) (lastN gkrPoint h) = 1 := by
      have := evalML_ones (lastN gkrPoint h)
      rwa [length_lastN hh] at this
    rw [List.flatMap_cons, seg_append, seg_block' hh hoff (by simp), List.length_replicate,
      seg_terms_num hh terms _ (dvd_add hoff dvd_rfl), hones, mul_one]
    rfl

theorem seg_terms_den {h : ℕ} (hh : h ≤ gkrPoint.length) (cols : ℕ → List EF) :
    ∀ (terms : List (Bus × ℕ)) (off : ℕ), 2 ^ h ∣ off →
      (∀ x ∈ terms, ∀ c ∈ x.1.columnsAt x.2, (cols c).length = 2 ^ h) →
      seg gkrPoint gkrPoint.length off (terms.flatMap (lookupDens gamma betaEq h cols))
        = termsDen gamma betaEq gkrPoint gkrPoint.length h
            (fun c => evalMultilinearByEvals (cols c) (lastN gkrPoint h)) terms off
  | [], _, _, _ => by simp [seg, termsDen]
  | (bus, i) :: terms, off, hoff, hlen => by
    have hfp := evalML_fp gamma (EF.ofBase (natToF bus.domainSep)) betaEq (lastN gkrPoint h)
      (lookupData bus i cols) (by
        intro d hd
        rw [length_lastN hh]
        simp only [lookupData, List.mem_map] at hd
        obtain ⟨⟨c, k⟩, hck, rfl⟩ := hd
        exact hlen (bus, i) (by simp) c (List.fst_mem_of_mem_zipIdx hck))
    rw [length_lastN hh] at hfp
    have hl : (lookupDens gamma betaEq h cols (bus, i)).length = 2 ^ h := by simp [lookupDens]
    rw [List.flatMap_cons, seg_append, seg_block' hh hoff hl, hl,
      seg_terms_den hh cols terms _ (dvd_add hoff dvd_rfl) (fun x hx => hlen x (by simp [hx]))]
    simp only [lookupDens, termsDen]
    rw [hfp, lookupTuple_eq bus i cols (fun T => evalMultilinearByEvals T (lastN gkrPoint h))]
    rfl

theorem length_flatMap_const {α : Type} (f : α → List EF) (k : ℕ) :
    ∀ l : List α, (∀ x ∈ l, (f x).length = k) → (l.flatMap f).length = l.length * k
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, h x (by simp),
      length_flatMap_const f k l fun y hy => h y (by simp [hy]), List.length_cons]
    ring

/-- A table's numerators' part of the value, its section at `off`. -/
def tableNumAt (w : TableWitness) (x : Table × ℕ) (off : ℕ) : EF :=
  prefAt gkrPoint gkrPoint.length off x.2 * evalMultilinearByEvals w.pnum (lastN gkrPoint x.2)
    + termsNum gkrPoint gkrPoint.length x.2 (busTerms x.1.buses.tail) (off + 2 ^ x.2)

/-- A table's denominators' part of the value, its section at `off`. -/
def tableDenAt (w : TableWitness) (x : Table × ℕ) (off : ℕ) : EF :=
  prefAt gkrPoint gkrPoint.length off x.2 * evalMultilinearByEvals w.pden (lastN gkrPoint x.2)
    + termsDen gamma betaEq gkrPoint gkrPoint.length x.2
        (fun c => evalMultilinearByEvals (w.cols c) (lastN gkrPoint x.2))
        (busTerms x.1.buses.tail) (off + 2 ^ x.2)

/-- A table and its witness have the sizes the layout takes them to have. -/
structure GoodTable (w : TableWitness) (x : Table × ℕ) : Prop where
  height : x.2 ≤ gkrPoint.length
  pnum : w.pnum.length = 2 ^ x.2
  pden : w.pden.length = 2 ^ x.2
  cols : ∀ y ∈ busTerms x.1.buses.tail, ∀ c ∈ y.1.columnsAt y.2, (w.cols c).length = 2 ^ x.2
  interactions : x.1.nBusInteractions = 1 + (busTerms x.1.buses.tail).length

theorem seg_tableNums {w : TableWitness} {x : Table × ℕ} (hg : GoodTable gkrPoint w x) {off : ℕ}
    (hoff : 2 ^ x.2 ∣ off) :
    seg gkrPoint gkrPoint.length off (tableNums x w) = tableNumAt gkrPoint w x off := by
  rw [tableNums, seg_append, seg_block' hg.height hoff hg.pnum, hg.pnum,
    seg_terms_num gkrPoint hg.height _ _ (dvd_add hoff dvd_rfl)]
  rfl

theorem seg_tableDens {w : TableWitness} {x : Table × ℕ} (hg : GoodTable gkrPoint w x) {off : ℕ}
    (hoff : 2 ^ x.2 ∣ off) :
    seg gkrPoint gkrPoint.length off (tableDens gamma betaEq x w)
      = tableDenAt gamma betaEq gkrPoint w x off := by
  rw [tableDens, seg_append, seg_block' hg.height hoff hg.pden, hg.pden,
    seg_terms_den gamma betaEq gkrPoint hg.height _ _ _ (dvd_add hoff dvd_rfl) hg.cols]
  rfl

theorem length_tableNums {w : TableWitness} {x : Table × ℕ} (hg : GoodTable gkrPoint w x) :
    (tableNums x w).length = x.1.nBusInteractions * 2 ^ x.2 := by
  rw [tableNums, List.length_append, hg.pnum, length_flatMap_const _ (2 ^ x.2) _ (by simp),
    hg.interactions]
  ring

theorem length_tableDens {w : TableWitness} {x : Table × ℕ} (hg : GoodTable gkrPoint w x) :
    (tableDens gamma betaEq x w).length = x.1.nBusInteractions * 2 ^ x.2 := by
  rw [tableDens, List.length_append, hg.pden,
    length_flatMap_const _ (2 ^ x.2) _ (by simp [lookupDens]), hg.interactions]
  ring

/-! ## The tables' sections -/

/-- The sections' offsets by name, the first at `off`. -/
def offsets : List (Table × ℕ) → ℕ → List (String × ℕ)
  | [], _ => []
  | x :: l, off => (x.1.name, off) :: offsets l (off + x.1.nBusInteractions * 2 ^ x.2)

/-- The end of the sections, the first at `off`. -/
def sectionsEnd : List (Table × ℕ) → ℕ → ℕ
  | [], off => off
  | x :: l, off => sectionsEnd l (off + x.1.nBusInteractions * 2 ^ x.2)

theorem foldl_layoutStep : ∀ (l : List (Table × ℕ)) (off : ℕ) (acc : List (String × ℕ)),
    l.foldl layoutStep (off, acc) = (sectionsEnd l off, acc ++ offsets l off)
  | [], off, acc => by simp [sectionsEnd, offsets]
  | x :: l, off, acc => by
    rw [List.foldl_cons, layoutStep, foldl_layoutStep l]
    simp [sectionsEnd, offsets]

/-- The sections one after the other, tallest table first: each section's part of the value is
its own, at its offset in the layout. -/
theorem seg_sections (B : Table × ℕ → List EF) (G : Table × ℕ → ℕ → EF) :
    ∀ (l : List (Table × ℕ)) (off : ℕ), l.Pairwise (fun a b => b.2 ≤ a.2) →
      (∀ y ∈ l, 2 ^ y.2 ∣ off) → (l.map (·.1.name)).Nodup →
      (∀ y ∈ l, (B y).length = y.1.nBusInteractions * 2 ^ y.2
        ∧ ∀ off, 2 ^ y.2 ∣ off → seg gkrPoint gkrPoint.length off (B y) = G y off) →
      seg gkrPoint gkrPoint.length off (l.flatMap B)
          = (l.map fun x => G x (offsetOf (offsets l off) x.1.name)).sum
        ∧ off + (l.flatMap B).length = sectionsEnd l off
  | [], off, _, _, _, _ => by simp [seg, sectionsEnd]
  | x :: l, off, hsorted, hdvd, hnodup, hB => by
    obtain ⟨hlen, hseg⟩ := hB x (by simp)
    have hsorted' := List.pairwise_cons.mp hsorted
    have hnodup' : x.1.name ∉ l.map (·.1.name) ∧ (l.map (·.1.name)).Nodup :=
      List.nodup_cons.mp hnodup
    obtain ⟨ih, ihlen⟩ := seg_sections B G l (off + x.1.nBusInteractions * 2 ^ x.2) hsorted'.2
      (fun y hy => dvd_add (hdvd y (by simp [hy]))
        (Dvd.dvd.mul_left (pow_dvd_pow 2 (hsorted'.1 y hy)) _))
      hnodup'.2 (fun y hy => hB y (by simp [hy]))
    refine ⟨?_, ?_⟩
    · rw [List.flatMap_cons, seg_append, hseg off (hdvd x (by simp)), hlen, ih, List.map_cons,
        List.sum_cons]
      congr 1
      · simp [offsetOf, offsets]
      · refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
        have hne : (x.1.name == y.1.name) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          exact hnodup'.1 (List.mem_map.mpr ⟨y, hy, heq.symm⟩)
        simp [offsetOf, offsets, hne]
    · rw [List.flatMap_cons, List.length_append, hlen, ← add_assoc, ihlen]
      rfl

/-! ## All the fractions -/

/-- The witness: the memory, the multiplicities of the memory and of the bytecode, and each
table's, by name. -/
structure Witness where
  memory : List EF
  memoryAcc : List EF
  bytecodeAcc : List EF
  table : String → TableWitness

/-- The table of the indices `0, 1, ...`. -/
def indexTable (n : ℕ) : List EF := (List.range (2 ^ n)).map fun i => EF.ofBase (natToF i)

/-- The memory's denominators: cell `row` is the tuple `(row, memory[row])`, under the memory's
domain separator. -/
def memoryDens (W : Witness) (logMemory : ℕ) : List EF :=
  (List.range (2 ^ logMemory)).map fun row =>
    gamma - fingerPrint 1
      ([((0 : EF), indexTable logMemory), (0, W.memory)].map fun d => d.1 + d.2.getD row 0) betaEq

/-- The bytecode's denominators: instruction `row` is its 16 fields, its index added at
position 12, under the bytecode's domain separator. -/
def bytecodeDens (bytecode : List F) (lb : ℕ) : List EF :=
  (List.range (2 ^ lb)).map fun row =>
    gamma - (Verifier.dotProduct betaEq (((bytecode.map EF.ofBase).drop (row * 16)).take 16)
      + EF.ofBase (natToF row) * betaEq.getD 12 0 + betaEq.getLastD 0 * EF.ofBase 2)

/-- The numerators of all the fractions: the memory's multiplicities, negated; the bytecode's,
negated, padded with zeros; the tables', tallest first; then zeros. -/
def allNums (W : Witness) (logMemory lb lbPad nVars : ℕ) (sorted : List (Table × ℕ)) : List EF :=
  W.memoryAcc.map (fun a => -a)
    ++ (W.bytecodeAcc.map (fun a => -a) ++ List.replicate (2 ^ lbPad - 2 ^ lb) 0)
    ++ sorted.flatMap (fun x => tableNums x (W.table x.1.name))
    ++ List.replicate (2 ^ nVars - sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad)) 0

/-- The denominators of all the fractions; where the numerator is a padding zero, one. -/
def allDens (W : Witness) (logMemory lb lbPad nVars : ℕ) (bytecode : List F)
    (sorted : List (Table × ℕ)) : List EF :=
  memoryDens gamma betaEq W logMemory
    ++ (bytecodeDens gamma betaEq bytecode lb ++ List.replicate (2 ^ lbPad - 2 ^ lb) 1)
    ++ sorted.flatMap (fun x => tableDens gamma betaEq x (W.table x.1.name))
    ++ List.replicate (2 ^ nVars - sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad)) 1

theorem evalML_neg (T pt : List EF) :
    evalMultilinearByEvals (T.map fun a => -a) pt = -evalMultilinearByEvals T pt := by
  have h : (T.map fun a => -a) = List.zipWith (fun a b => (-1) * a + 0 * b) T T := by
    rw [List.zipWith_self]
    refine List.map_congr_left fun a _ => ?_
    ring
  rw [h, evalML_zipWith _ _ _ _ _ rfl]
  ring

theorem evalML_memoryDens (W : Witness) (pt : List EF) (hmem : W.memory.length = 2 ^ pt.length) :
    evalMultilinearByEvals (memoryDens gamma betaEq W pt.length) pt
      = gamma - fingerPrint 1 [mleOfIndex pt + 0, 0 + evalMultilinearByEvals W.memory pt] betaEq := by
  have h := evalML_fp gamma 1 betaEq pt [((0 : EF), indexTable pt.length), (0, W.memory)] (by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [indexTable]
    · exact hmem)
  rw [memoryDens, h]
  simp only [List.map_cons, List.map_nil, indexTable, evalML_index, zero_add, add_zero]

theorem evalML_bytecodeDens (bytecode : List F) (pt beta : List EF) (hbeta : beta.length = 4)
    (hlen : bytecode.length = 2 ^ (pt.length + 4)) :
    evalMultilinearByEvals (bytecodeDens gamma (evalEq beta) bytecode pt.length) pt
      = gamma - (evalMultilinearByEvals (bytecode.map EF.ofBase) (pt ++ beta)
        + mleOfIndex pt * (evalEq beta).getD 12 0 + (evalEq beta).getLastD 0 * EF.ofBase 2) := by
  have h16 : 2 ^ beta.length = 16 := by rw [hbeta]; norm_num
  have hT : (bytecode.map EF.ofBase).length = 2 ^ pt.length * 16 := by
    rw [List.length_map, hlen, pow_add]; norm_num
  have hsplit := evalML_split pt beta (bytecode.map EF.ofBase) (by rw [hT, pow_add, h16])
  rw [h16] at hsplit
  have hrows : bytecodeDens gamma (evalEq beta) bytecode pt.length
      = (List.range (2 ^ pt.length)).map fun row =>
        (gamma - (evalEq beta).getLastD 0 * EF.ofBase 2) + (-1)
          * ([((1 : EF), ((0 : EF), (List.range (2 ^ pt.length)).map fun row =>
                evalMultilinearByEvals (((bytecode.map EF.ofBase).drop (row * 16)).take 16) beta)),
              ((evalEq beta).getD 12 0, (0, indexTable pt.length))].map
            fun x => x.1 * x.2.2.getD row 0).sum := by
    refine List.map_congr_left fun row hrow => ?_
    have hrow := List.mem_range.mp hrow
    have hchunk : (((bytecode.map EF.ofBase).drop (row * 16)).take 16).length = 2 ^ beta.length := by
      rw [h16, List.length_take, List.length_drop, hT]
      omega
    have h2 : (indexTable pt.length).getD row 0 = EF.ofBase (natToF row) := by
      simp [indexTable, List.getD, hrow]
    have h1 : ((List.range (2 ^ pt.length)).map fun row =>
          evalMultilinearByEvals (((bytecode.map EF.ofBase).drop (row * 16)).take 16) beta).getD
            row 0
        = evalMultilinearByEvals (((bytecode.map EF.ofBase).drop (row * 16)).take 16) beta := by
      simp [List.getD, hrow]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2]
    rw [dotProduct_evalEq beta _ hchunk]
    ring
  rw [hrows, evalML_rows pt _ _ _ (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [indexTable])]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [← hsplit, show evalMultilinearByEvals (indexTable pt.length) pt = mleOfIndex pt from
    evalML_index pt]
  ring

/-- The sizes the layout takes: the memory at least as long as the bytecode's padded section,
that at least as long as the bytecode and as any table, the tables tallest first, and the whole
within the GKR's `2^|gkrPoint|` fractions. -/
structure LayoutOk (W : Witness) (logMemory lb lbPad : ℕ) (sorted : List (Table × ℕ)) : Prop where
  logMemory_le : logMemory ≤ gkrPoint.length
  lbPad_le : lbPad ≤ logMemory
  lb_le : lb ≤ lbPad
  memory : W.memory.length = 2 ^ logMemory
  memoryAcc : W.memoryAcc.length = 2 ^ logMemory
  bytecodeAcc : W.bytecodeAcc.length = 2 ^ lb
  pairwise : sorted.Pairwise (fun a b => b.2 ≤ a.2)
  heights : ∀ y ∈ sorted, y.2 ≤ lbPad
  nodup : (sorted.map (·.1.name)).Nodup
  good : ∀ y ∈ sorted, GoodTable gkrPoint (W.table y.1.name) y
  fit : sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad) ≤ 2 ^ gkrPoint.length

variable {gkrPoint} in
theorem LayoutOk.dvd {W : Witness} {logMemory lb lbPad : ℕ} {sorted : List (Table × ℕ)}
    (hok : LayoutOk gkrPoint W logMemory lb lbPad sorted) :
    ∀ y ∈ sorted, 2 ^ y.2 ∣ 2 ^ logMemory + 2 ^ lbPad := fun y hy =>
  dvd_add (pow_dvd_pow 2 ((hok.heights y hy).trans hok.lbPad_le)) (pow_dvd_pow 2 (hok.heights y hy))

theorem length_allNums {W : Witness} {logMemory lb lbPad : ℕ} {sorted : List (Table × ℕ)}
    (hok : LayoutOk gkrPoint W logMemory lb lbPad sorted) :
    (allNums W logMemory lb lbPad gkrPoint.length sorted).length = 2 ^ gkrPoint.length := by
  have hpow : 2 ^ lb ≤ 2 ^ lbPad := Nat.pow_le_pow_right (by norm_num) hok.lb_le
  obtain ⟨_, hsecLen⟩ := seg_sections gkrPoint (fun x => tableNums x (W.table x.1.name))
    (fun x off => tableNumAt gkrPoint (W.table x.1.name) x off) sorted
    (2 ^ logMemory + 2 ^ lbPad) hok.pairwise hok.dvd hok.nodup
    (fun y hy => ⟨length_tableNums gkrPoint (hok.good y hy),
      fun off hoff => seg_tableNums gkrPoint (hok.good y hy) hoff⟩)
  have hfit := hok.fit
  simp only [allNums, List.length_append, List.length_map, List.length_replicate,
    hok.memoryAcc, hok.bytecodeAcc]
  omega

theorem length_allDens {W : Witness} {logMemory lb lbPad : ℕ} {sorted : List (Table × ℕ)}
    (hok : LayoutOk gkrPoint W logMemory lb lbPad sorted) (bytecode : List F) :
    (allDens gamma betaEq W logMemory lb lbPad gkrPoint.length bytecode sorted).length
      = 2 ^ gkrPoint.length := by
  have hpow : 2 ^ lb ≤ 2 ^ lbPad := Nat.pow_le_pow_right (by norm_num) hok.lb_le
  obtain ⟨_, hsecLen⟩ := seg_sections gkrPoint
    (fun x => tableDens gamma betaEq x (W.table x.1.name))
    (fun x off => tableDenAt gamma betaEq gkrPoint (W.table x.1.name) x off) sorted
    (2 ^ logMemory + 2 ^ lbPad) hok.pairwise hok.dvd hok.nodup
    (fun y hy => ⟨length_tableDens gamma betaEq gkrPoint (hok.good y hy),
      fun off hoff => seg_tableDens gamma betaEq gkrPoint (hok.good y hy) hoff⟩)
  have hfit := hok.fit
  simp only [allDens, memoryDens, bytecodeDens, List.length_append, List.length_map,
    List.length_range, List.length_replicate]
  omega

/-- The numerators' extension at the point: the memory's, the bytecode's and the tables'
blocks. -/
theorem evalML_allNums {W : Witness} {logMemory lb lbPad : ℕ} {sorted : List (Table × ℕ)}
    (hok : LayoutOk gkrPoint W logMemory lb lbPad sorted) :
    evalMultilinearByEvals (allNums W logMemory lb lbPad gkrPoint.length sorted) gkrPoint
      = (0 - prefAt gkrPoint gkrPoint.length 0 logMemory)
          * evalMultilinearByEvals W.memoryAcc (lastN gkrPoint logMemory)
        + (0 - prefAt gkrPoint gkrPoint.length (2 ^ logMemory) lb)
          * evalMultilinearByEvals W.bytecodeAcc (lastN gkrPoint lb)
        + (sorted.map fun x => tableNumAt gkrPoint (W.table x.1.name) x
            (offsetOf (offsets sorted (2 ^ logMemory + 2 ^ lbPad)) x.1.name)).sum := by
  have hpow : 2 ^ lb ≤ 2 ^ lbPad := Nat.pow_le_pow_right (by norm_num) hok.lb_le
  obtain ⟨hsec, hsecLen⟩ := seg_sections gkrPoint (fun x => tableNums x (W.table x.1.name))
    (fun x off => tableNumAt gkrPoint (W.table x.1.name) x off) sorted
    (2 ^ logMemory + 2 ^ lbPad) hok.pairwise hok.dvd hok.nodup
    (fun y hy => ⟨length_tableNums gkrPoint (hok.good y hy),
      fun off hoff => seg_tableNums gkrPoint (hok.good y hy) hoff⟩)
  have hfit := hok.fit
  have hlenB : (W.bytecodeAcc.map (fun a => -a) ++ List.replicate (2 ^ lbPad - 2 ^ lb) 0).length
      = 2 ^ lbPad := by
    simp only [List.length_append, List.length_map, List.length_replicate, hok.bytecodeAcc]
    omega
  have hlen : (allNums W logMemory lb lbPad gkrPoint.length sorted).length
      = 2 ^ gkrPoint.length := by
    simp only [allNums, List.length_append, hlenB, List.length_map, List.length_replicate,
      hok.memoryAcc]
    omega
  have hA : seg gkrPoint gkrPoint.length 0 (W.memoryAcc.map fun a => -a)
      = (0 - prefAt gkrPoint gkrPoint.length 0 logMemory)
        * evalMultilinearByEvals W.memoryAcc (lastN gkrPoint logMemory) := by
    rw [seg_block' hok.logMemory_le (dvd_zero _) (by simp [hok.memoryAcc]), evalML_neg, prefAt]
    ring
  have hB : seg gkrPoint gkrPoint.length (2 ^ logMemory)
        (W.bytecodeAcc.map (fun a => -a) ++ List.replicate (2 ^ lbPad - 2 ^ lb) 0)
      = (0 - prefAt gkrPoint gkrPoint.length (2 ^ logMemory) lb)
        * evalMultilinearByEvals W.bytecodeAcc (lastN gkrPoint lb) := by
    rw [seg_append, seg_replicate_zero, add_zero,
      seg_block' (hok.lb_le.trans (hok.lbPad_le.trans hok.logMemory_le))
        (pow_dvd_pow 2 (hok.lb_le.trans hok.lbPad_le)) (by simp [hok.bytecodeAcc]), evalML_neg,
      prefAt]
    ring
  rw [evalML_eq_seg gkrPoint _ hlen, allNums, seg_append, seg_append, seg_append,
    seg_replicate_zero, add_zero, List.length_append, hlenB, List.length_map, hok.memoryAcc]
  simp only [zero_add]
  rw [hA, hB, hsec]

/-- The denominators' extension at the point. -/
theorem evalML_allDens {W : Witness} {logMemory lb lbPad : ℕ} {sorted : List (Table × ℕ)}
    (hok : LayoutOk gkrPoint W logMemory lb lbPad sorted) (beta : List EF) (hbeta : beta.length = 4)
    (hbetaEq : betaEq = evalEq beta) (bytecode : List F) (hbytecode : bytecode.length = 2 ^ (lb + 4)) :
    evalMultilinearByEvals (allDens gamma betaEq W logMemory lb lbPad gkrPoint.length bytecode sorted)
        gkrPoint
      = prefAt gkrPoint gkrPoint.length 0 logMemory * (gamma
            - fingerPrint 1 [mleOfIndex (lastN gkrPoint logMemory) + 0,
                0 + evalMultilinearByEvals W.memory (lastN gkrPoint logMemory)] betaEq)
        + (prefAt gkrPoint gkrPoint.length (2 ^ logMemory) lb
              * (gamma - bytecodeFp betaEq gkrPoint beta bytecode lb)
            + prefAt gkrPoint gkrPoint.length (2 ^ logMemory) lbPad
              * mleOfZerosThenOnes (2 ^ lb) (lastN gkrPoint lbPad))
        + (sorted.map fun x => tableDenAt gamma betaEq gkrPoint (W.table x.1.name) x
            (offsetOf (offsets sorted (2 ^ logMemory + 2 ^ lbPad)) x.1.name)).sum
        + mleOfZerosThenOnes (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad)) gkrPoint := by
  have hpow : 2 ^ lb ≤ 2 ^ lbPad := Nat.pow_le_pow_right (by norm_num) hok.lb_le
  have hlb : lb ≤ gkrPoint.length := hok.lb_le.trans (hok.lbPad_le.trans hok.logMemory_le)
  have hpad : lbPad ≤ gkrPoint.length := hok.lbPad_le.trans hok.logMemory_le
  obtain ⟨hsec, hsecLen⟩ := seg_sections gkrPoint
    (fun x => tableDens gamma betaEq x (W.table x.1.name))
    (fun x off => tableDenAt gamma betaEq gkrPoint (W.table x.1.name) x off) sorted
    (2 ^ logMemory + 2 ^ lbPad) hok.pairwise hok.dvd hok.nodup
    (fun y hy => ⟨length_tableDens gamma betaEq gkrPoint (hok.good y hy),
      fun off hoff => seg_tableDens gamma betaEq gkrPoint (hok.good y hy) hoff⟩)
  have hfit := hok.fit
  have hlenM : (memoryDens gamma betaEq W logMemory).length = 2 ^ logMemory := by simp [memoryDens]
  have hlenBc : (bytecodeDens gamma betaEq bytecode lb).length = 2 ^ lb := by simp [bytecodeDens]
  have hlenB : (bytecodeDens gamma betaEq bytecode lb ++ List.replicate (2 ^ lbPad - 2 ^ lb) 1).length
      = 2 ^ lbPad := by
    simp only [List.length_append, hlenBc, List.length_replicate]
    omega
  have hlen : (allDens gamma betaEq W logMemory lb lbPad gkrPoint.length bytecode sorted).length
      = 2 ^ gkrPoint.length := by
    simp only [allDens, List.length_append, hlenB, hlenM, List.length_replicate]
    omega
  -- the memory
  have hA : seg gkrPoint gkrPoint.length 0 (memoryDens gamma betaEq W logMemory)
      = prefAt gkrPoint gkrPoint.length 0 logMemory * (gamma
          - fingerPrint 1 [mleOfIndex (lastN gkrPoint logMemory) + 0,
              0 + evalMultilinearByEvals W.memory (lastN gkrPoint logMemory)] betaEq) := by
    have h := evalML_memoryDens gamma betaEq W (lastN gkrPoint logMemory)
      (by rw [length_lastN hok.logMemory_le]; exact hok.memory)
    rw [length_lastN hok.logMemory_le] at h
    rw [seg_block' hok.logMemory_le (dvd_zero _) hlenM, h, prefAt]
  -- the bytecode, then ones
  have hones : seg gkrPoint gkrPoint.length (2 ^ logMemory + 2 ^ lb)
        (List.replicate (2 ^ lbPad - 2 ^ lb) 1)
      = prefAt gkrPoint gkrPoint.length (2 ^ logMemory) lbPad
        * mleOfZerosThenOnes (2 ^ lb) (lastN gkrPoint lbPad) := by
    have h := evalML_zerosThenOnes (lastN gkrPoint lbPad) (2 ^ lb)
      (by rw [length_lastN hpad]; exact hpow)
    rw [length_lastN hpad] at h
    have hblock := seg_block' (pt := gkrPoint) hpad (pow_dvd_pow 2 hok.lbPad_le)
      (B := List.replicate (2 ^ lb) 0 ++ List.replicate (2 ^ lbPad - 2 ^ lb) 1)
      (by simp only [List.length_append, List.length_replicate]; omega)
    rw [seg_append, seg_replicate_zero, zero_add, List.length_replicate, h] at hblock
    rw [hblock, prefAt]
  have hB : seg gkrPoint gkrPoint.length (2 ^ logMemory)
        (bytecodeDens gamma betaEq bytecode lb ++ List.replicate (2 ^ lbPad - 2 ^ lb) 1)
      = prefAt gkrPoint gkrPoint.length (2 ^ logMemory) lb
          * (gamma - bytecodeFp betaEq gkrPoint beta bytecode lb)
        + prefAt gkrPoint gkrPoint.length (2 ^ logMemory) lbPad
          * mleOfZerosThenOnes (2 ^ lb) (lastN gkrPoint lbPad) := by
    have h := evalML_bytecodeDens gamma bytecode (lastN gkrPoint lb) beta hbeta
      (by rw [length_lastN hlb]; exact hbytecode)
    rw [length_lastN hlb, ← hbetaEq] at h
    have hfp : bytecodeFp betaEq gkrPoint beta bytecode lb
        = evalMultilinearByEvals (bytecode.map EF.ofBase) (lastN gkrPoint lb ++ beta)
          + mleOfIndex (lastN gkrPoint lb) * betaEq.getD 12 0 + betaEq.getLastD 0 * EF.ofBase 2 := by
      simp [bytecodeFp, lastN, hbeta, prod_eq]
    rw [seg_append, hlenBc, hones,
      seg_block' hlb (pow_dvd_pow 2 (hok.lb_le.trans hok.lbPad_le)) hlenBc, h, hfp]
    rfl
  -- past the last section
  have hZ : seg gkrPoint gkrPoint.length (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad))
        (List.replicate (2 ^ gkrPoint.length - sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad)) 1)
      = mleOfZerosThenOnes (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad)) gkrPoint := by
    have h := evalML_zerosThenOnes gkrPoint _ hfit
    rw [evalML_eq_seg gkrPoint _ (by simp only [List.length_append, List.length_replicate]; omega),
      seg_append, seg_replicate_zero, zero_add, List.length_replicate, zero_add] at h
    exact h
  have e : 2 ^ lb + (2 ^ lbPad - 2 ^ lb) = 2 ^ lbPad := by omega
  rw [evalML_eq_seg gkrPoint _ hlen, allDens, seg_append, seg_append, seg_append]
  simp only [List.length_append, hlenBc, hlenM, List.length_replicate, zero_add, e]
  rw [hA, hB, hsec, hsecLen, hZ]
  simp only [zero_add]

/-! ## The claims are the fractions' extensions -/

/-- The evaluations the verifier reads are the witness's. -/
structure ClaimsTrue (W : Witness) (logMemory lb : ℕ) (tables : List (Table × ℕ))
    (claims : LogupClaims V) : Prop where
  memoryAcc : S.sem claims.memoryAccEval
    = evalMultilinearByEvals W.memoryAcc (lastN gkrPoint logMemory)
  memory : S.sem claims.memoryEval = evalMultilinearByEvals W.memory (lastN gkrPoint logMemory)
  bytecodeAcc : S.sem claims.bytecodeAccEval
    = evalMultilinearByEvals W.bytecodeAcc (lastN gkrPoint lb)
  pnums : List.Forall₂
    (fun x p => p = evalMultilinearByEvals (W.table x.1.name).pnum (lastN gkrPoint x.2)) tables
    (claims.precompileNums.map S.sem)
  pdens : List.Forall₂
    (fun x p => p = evalMultilinearByEvals (W.table x.1.name).pden (lastN gkrPoint x.2)) tables
    (claims.precompileDens.map S.sem)
  columns : List.Forall₂
    (fun x known => ∀ e ∈ known,
      S.sem e.2 = evalMultilinearByEvals ((W.table x.1.name).cols e.1) (lastN gkrPoint x.2))
    tables claims.columnEvals

theorem valOf_true {known : List (ℕ × V)} {c : ℕ} {v : ℕ → EF}
    (hfound : (known.find? (·.1 == c)).isSome) (htrue : ∀ e ∈ known, S.sem e.2 = v e.1) :
    valOf S known c = v c := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hfound
  have hmem := List.mem_of_find?_eq_some he
  have hkey : e.1 = c := by simpa using List.find?_some he
  rw [valOf, he, Option.map_some, Option.getD_some, htrue e hmem, hkey]

theorem tablesNum_eq_sum (tw : String → TableWitness) (offs : String → ℕ) :
    ∀ {tables : List (Table × ℕ)} {ps : List EF},
    List.Forall₂ (fun x p => p = evalMultilinearByEvals (tw x.1.name).pnum (lastN gkrPoint x.2))
      tables ps →
    tablesNum gkrPoint gkrPoint.length offs tables ps
      = (tables.map fun x => tableNumAt gkrPoint (tw x.1.name) x (offs x.1.name)).sum := by
  intro tables ps h
  induction h with
  | nil => simp [tablesNum]
  | cons hp _ ih => simp only [tablesNum, List.map_cons, List.sum_cons, tableNumAt, ih, hp]

theorem tablesDen_eq_sum (tw : String → TableWitness) (offs : String → ℕ) :
    ∀ (tables : List (Table × ℕ)) (ps : List EF) (ks : List (List (ℕ × V))),
    List.Forall₂ (fun x p => p = evalMultilinearByEvals (tw x.1.name).pden (lastN gkrPoint x.2))
      tables ps →
    List.Forall₂ (fun x known => ∀ e ∈ known,
      S.sem e.2 = evalMultilinearByEvals ((tw x.1.name).cols e.1) (lastN gkrPoint x.2)) tables ks →
    List.Forall₂ Found tables ks →
    tablesDen S gamma betaEq gkrPoint gkrPoint.length offs tables ps ks
      = (tables.map fun x => tableDenAt gamma betaEq gkrPoint (tw x.1.name) x (offs x.1.name)).sum
  | [], _, _, _, _, _ => by simp [tablesDen]
  | x :: tables, ps, ks, hp, hk, hf => by
    cases hp with
    | cons hp hps =>
      cases hk with
      | cons hk hks =>
        cases hf with
        | cons hf hfs =>
          simp only [tablesDen, List.map_cons, List.sum_cons, tableDenAt,
            tablesDen_eq_sum tw offs tables _ _ hps hks hfs, hp]
          rw [termsDen_congr gamma betaEq gkrPoint gkrPoint.length x.2 _ _
            fun y hy c hc => valOf_true S
              (v := fun c => evalMultilinearByEvals ((tw x.1.name).cols c) (lastN gkrPoint x.2))
              (hf.1 y hy c hc) hk]

/-- **The values `logupClaims` returns are the fractions' extensions at the GKR's point**, the
evaluations read being the witness's. -/
theorem claims_eq_fractions {W : Witness} {logMemory lb lbPad : ℕ} {sorted tables : List (Table × ℕ)}
    (hok : LayoutOk gkrPoint W logMemory lb lbPad sorted) (hperm : sorted.Perm tables)
    (beta : List EF) (hbeta : beta.length = 4) (hbetaEq : betaEq = evalEq beta)
    (bytecode : List F) (hbytecode : bytecode.length = 2 ^ (lb + 4)) {claims : LogupClaims V}
    (htrue : ClaimsTrue S gkrPoint W logMemory lb tables claims)
    (hfound : List.Forall₂ Found tables claims.columnEvals) :
    claimsNum S gkrPoint gkrPoint.length logMemory lb
        (offsets sorted (2 ^ logMemory + 2 ^ lbPad)) tables claims
      = evalMultilinearByEvals (allNums W logMemory lb lbPad gkrPoint.length sorted) gkrPoint
    ∧ claimsDen S gamma betaEq gkrPoint gkrPoint.length logMemory lb lbPad
        (sectionsEnd sorted (2 ^ logMemory + 2 ^ lbPad), offsets sorted (2 ^ logMemory + 2 ^ lbPad))
        beta bytecode tables claims
      = evalMultilinearByEvals
        (allDens gamma betaEq W logMemory lb lbPad gkrPoint.length bytecode sorted) gkrPoint := by
  constructor
  · rw [evalML_allNums gkrPoint hok, claimsNum, htrue.memoryAcc, htrue.bytecodeAcc,
      tablesNum_eq_sum gkrPoint W.table _ htrue.pnums, (hperm.map _).sum_eq]
    ring
  · rw [evalML_allDens gamma betaEq gkrPoint hok beta hbeta hbetaEq bytecode hbytecode, claimsDen,
      htrue.memory, tablesDen_eq_sum S gamma betaEq gkrPoint W.table _ _ _ _ htrue.pdens
        htrue.columns hfound, (hperm.map _).sum_eq]
    ring

/-! ## The layout the verifier computes -/

theorem sortTables_pairwise (tables : List (Table × ℕ)) :
    (sortTablesByHeight tables).Pairwise (fun a b => b.2 ≤ a.2) := by
  have h := List.pairwise_mergeSort
    (le := fun a b : Table × ℕ => a.2 > b.2 || (a.2 == b.2 && a.1.name ≤ b.1.name))
    (by
      intro a b c hab hbc
      simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
        at hab hbc ⊢
      rcases hab with hab | ⟨hab, hab'⟩ <;> rcases hbc with hbc | ⟨hbc, hbc'⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, Std.le_trans hab' hbc'⟩)
    (by
      intro a b
      simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      rcases Nat.lt_trichotomy a.2 b.2 with h | h | h
      · exact Or.inr (Or.inl h)
      · rcases Std.le_total (a := a.1.name) (b := b.1.name) with hn | hn
        · exact Or.inl (Or.inr ⟨h, hn⟩)
        · exact Or.inr (Or.inr ⟨h.symm, hn⟩)
      · exact Or.inl (Or.inl h))
    tables
  refine h.imp fun {a b} hab => ?_
  simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hab
  rcases hab with hab | ⟨hab, _⟩ <;> omega

theorem le_foldl_max : ∀ (l : List ℕ) (init : ℕ),
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init
  | [], init => by simp
  | y :: l, init => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max init y)
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

theorem le_two_pow_log2Ceil (n : ℕ) : n ≤ 2 ^ log2Ceil n := by
  unfold log2Ceil
  split
  · simpa
  · have := Nat.lt_log2_self (n := n - 1)
    omega

theorem sectionsEnd_eq : ∀ (l : List (Table × ℕ)) (off : ℕ),
    sectionsEnd l off = off + (l.map fun x => x.1.nBusInteractions * 2 ^ x.2).sum
  | [], off => by simp [sectionsEnd]
  | x :: l, off => by
    rw [sectionsEnd, sectionsEnd_eq l, List.map_cons, List.sum_cons]
    ring

/-- The tallest table is the first of the sorted. -/
theorem head_le_tallest (tables : List (Table × ℕ)) :
    ((sortTablesByHeight tables).head?.map (·.2)).getD 0 ≤ (tables.map (·.2)).foldl max 0 := by
  cases hs : sortTablesByHeight tables with
  | nil => simp
  | cons x l =>
    have hx : x ∈ tables := (List.mergeSort_perm _ _).subset (by
      rw [show List.mergeSort tables _ = _ from hs]; exact List.mem_cons_self)
    simpa using (le_foldl_max (tables.map (·.2)) 0).2 x.2 (List.mem_map_of_mem hx)

/-- **The layout the verifier computes has the sizes the fractions' table takes**: the GKR's
point as long as the verifier makes it, the memory as tall as the verifier requires, and the
witness's tables of their heights. -/
theorem layoutOk_of {W : Witness} {logMemory lb : ℕ} {tables : List (Table × ℕ)}
    (hlen : gkrPoint.length = logupNVars logMemory lb tables)
    (hpad : max ((tables.map (·.2)).foldl max 0) lb ≤ logMemory)
    (hmem : W.memory.length = 2 ^ logMemory) (hacc : W.memoryAcc.length = 2 ^ logMemory)
    (hbacc : W.bytecodeAcc.length = 2 ^ lb) (hnodup : (tables.map (·.1.name)).Nodup)
    (hgood : ∀ y ∈ tables, GoodTable gkrPoint (W.table y.1.name) y) :
    LayoutOk gkrPoint W logMemory lb
      (max lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0))
      (sortTablesByHeight tables) := by
  have hperm : (sortTablesByHeight tables).Perm tables := List.mergeSort_perm _ _
  have hhead := head_le_tallest tables
  have hsorted := sortTables_pairwise tables
  have hheights : ∀ y ∈ sortTablesByHeight tables,
      y.2 ≤ ((sortTablesByHeight tables).head?.map (·.2)).getD 0 := by
    intro y hy
    cases hs : sortTablesByHeight tables with
    | nil => rw [hs] at hy; simp at hy
    | cons x l =>
      rw [hs] at hy hsorted
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · simpa using (List.pairwise_cons.mp hsorted).1 y hy
  -- the fractions fit
  have hsum : (tables.map fun x : Table × ℕ => x.1.nBusInteractions * 2 ^ x.2).foldl (· + ·) 0
      = ((sortTablesByHeight tables).map fun x => x.1.nBusInteractions * 2 ^ x.2).sum := by
    rw [← List.sum_eq_foldl, (hperm.map _).sum_eq]
  have hpow : 2 ^ max lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0)
      ≤ max (2 ^ lb) (2 ^ (tables.map (·.2)).foldl max 0) := by
    rcases le_total lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0) with h | h
    · rw [max_eq_right h]
      exact le_max_of_le_right (Nat.pow_le_pow_right (by norm_num) hhead)
    · rw [max_eq_left h]
      exact le_max_left _ _
  have hfit : sectionsEnd (sortTablesByHeight tables)
      (2 ^ logMemory + 2 ^ max lb (((sortTablesByHeight tables).head?.map (·.2)).getD 0))
      ≤ 2 ^ gkrPoint.length := by
    rw [hlen, sectionsEnd_eq, logupNVars]
    refine le_trans ?_ (le_two_pow_log2Ceil _)
    have := hsum
    simp only at this ⊢
    omega
  refine ⟨?_, ?_, le_max_left _ _, hmem, hacc, hbacc, hsorted,
    fun y hy => (hheights y hy).trans (le_max_right _ _), (hperm.map _).nodup_iff.mpr hnodup,
    fun y hy => hgood y (hperm.subset hy), hfit⟩
  · have h1 : 2 ^ logMemory ≤ 2 ^ gkrPoint.length :=
      le_trans (by
        rw [sectionsEnd_eq]
        exact Nat.le_add_right_of_le (Nat.le_add_right _ _)) hfit
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  · exact (max_le_max_left lb hhead).trans (by rw [max_comm]; exact hpad)

end LeanVM.Logup
