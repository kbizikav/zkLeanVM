module

public import ZkLeanVM.Weights
public import ZkLeanVM.Vm.Bus

@[expose] public section

/-!
# The statements' selectors are within the polynomial

A value of a statement selects a block of the stacked polynomial. The verifier's weight reads the
selector's last bits alone, so a selector past the polynomial would mean another block. The
statements the verifier opens (`globalStatements`) select blocks within the polynomial
(`globalStatements_inRange`): the columns the LogUp verifier read are columns of lookups
(`Found`), the tables' columns lie before the polynomial's end (`tableOffset_le`), and the
polynomial has at least as many cells as the layout (`stackedSize`). So of such a statement the
verifier's weights mean what the statement says (`holdsW_iff_of_inRange`).
-/

namespace ZkLeanVM

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Vm

/-- **A statement's selectors are within a polynomial of `n` variables**: each block selected ends
before the polynomial does. -/
def InRange (n : ℕ) (st : SparseStatement) : Prop :=
  st.totalNumVariables = n ∧ ∀ v ∈ st.values, (v.1 + 1) * 2 ^ st.point.length ≤ 2 ^ n

/-- **Of a statement whose selectors are within the polynomial, the verifier's weights mean what
the statement says.** -/
theorem holdsW_iff_of_inRange {P : List EF} {n : ℕ} {st : SparseStatement}
    (hP : P.length = 2 ^ n) (h : InRange n st) : st.HoldsW P ↔ st.Holds P := by
  obtain ⟨rfl, hv⟩ := h
  refine forall_congr' fun v => forall_congr' fun hmem => ?_
  have hle := hv v hmem
  have hk : st.point.length ≤ st.totalNumVariables :=
    (Nat.pow_le_pow_iff_right (by norm_num)).mp
      (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hle)
  have e : 2 ^ st.totalNumVariables
      = 2 ^ (st.totalNumVariables - st.point.length) * 2 ^ st.point.length := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hsel : v.1 < 2 ^ (st.totalNumVariables - st.point.length) := by
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ st.point.length) ?_
    rw [← e]
    refine lt_of_lt_of_le ?_ hle
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)
  rw [cubeSum_weightAt hP hk hsel]

/-! ## The layout of the columns -/

/-- The cells of the stacked polynomial's layout: the memory and its multiplicities, the
bytecode's multiplicities, and the tables' columns. -/
def stackedSize (logMemory lb : ℕ) (wh : List (Table × ℕ)) : ℕ :=
  2 * 2 ^ logMemory + 2 ^ max lb ((wh.map (·.2)).foldl max 0)
    + (wh.map fun x => x.1.nColumns * 2 ^ x.2).sum

/-- A step of the layout: a table's columns begin where the last table's end. -/
def colStep (s : List (String × ℕ) × ℕ) (x : Table × ℕ) : List (String × ℕ) × ℕ :=
  (s.1 ++ [(x.1.name, s.2)], s.2 + x.1.nColumns * 2 ^ x.2)

theorem foldl_colStep : ∀ (l : List (Table × ℕ)) (s : List (String × ℕ) × ℕ),
    (l.foldl colStep s).2 = s.2 + (l.map fun x => x.1.nColumns * 2 ^ x.2).sum
      ∧ ∀ p ∈ (l.foldl colStep s).1, p ∈ s.1
        ∨ ∃ y ∈ l, p.1 = y.1.name ∧ p.2 + y.1.nColumns * 2 ^ y.2 ≤ (l.foldl colStep s).2
  | [], s => ⟨by simp, fun p hp => Or.inl hp⟩
  | x :: l, s => by
    obtain ⟨h1, h2⟩ := foldl_colStep l (colStep s x)
    rw [List.foldl_cons]
    refine ⟨by rw [h1]; simp [colStep, add_assoc], fun p hp => ?_⟩
    rcases h2 p hp with h | ⟨y, hy, hn, hle⟩
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · obtain rfl : p = (x.1.name, s.2) := by simpa using h
        refine Or.inr ⟨x, by simp, rfl, ?_⟩
        rw [h1]
        simp only [colStep]
        omega
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hn, hle⟩

theorem le_sum_map {α : Type} (f : α → ℕ) : ∀ (l : List α) {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | y :: l, x, hx => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := le_sum_map f l hx
      omega

/-- **A table's columns lie within the layout.** -/
theorem tableOffset_le (logMemory lb : ℕ) {wh : List (Table × ℕ)}
    (hnd : (wh.map (·.1.name)).Nodup) {x : Table × ℕ} (hx : x ∈ wh) :
    tableOffset logMemory lb wh x.1.name + x.1.nColumns * 2 ^ x.2
      ≤ stackedSize logMemory lb wh := by
  have hperm : (sortTablesByHeight wh).Perm wh := List.mergeSort_perm _ _
  obtain ⟨h1, h2⟩ := foldl_colStep (sortTablesByHeight wh)
    ([], 2 * 2 ^ logMemory + 2 ^ max lb ((wh.map (·.2)).foldl max 0))
  have hsum : ((sortTablesByHeight wh).map fun x => x.1.nColumns * 2 ^ x.2).sum
      = (wh.map fun x => x.1.nColumns * 2 ^ x.2).sum := (hperm.map _).sum_eq
  rw [hsum] at h1
  unfold tableOffset
  cases hf : (colLayout logMemory lb wh).find? (·.1 == x.1.name) with
  | none =>
    have : x.1.nColumns * 2 ^ x.2 ≤ (wh.map fun x => x.1.nColumns * 2 ^ x.2).sum :=
      le_sum_map (fun x : Table × ℕ => x.1.nColumns * 2 ^ x.2) wh hx
    rw [Option.map_none, Option.getD_none, Nat.zero_add]
    exact le_trans this (Nat.le_add_left _ _)
  | some p =>
    have hp : p ∈ ((sortTablesByHeight wh).foldl colStep
        ([], 2 * 2 ^ logMemory + 2 ^ max lb ((wh.map (·.2)).foldl max 0))).1 :=
      List.mem_of_find?_eq_some hf
    have hpn : p.1 = x.1.name := by simpa using List.find?_some hf
    rcases h2 p hp with h | ⟨y, hy, hn, hle⟩
    · simp at h
    · obtain rfl : y = x :=
        List.inj_on_of_nodup_map hnd (hperm.mem_iff.mp hy) hx (hn.symm.trans hpn)
      rw [h1] at hle
      simpa [stackedSize] using hle

/-! ## Each statement's selectors -/

theorem length_lastN_le (xs : List EF) (n : ℕ) : (lastN xs n).length ≤ n := by
  simp only [lastN, List.length_drop]
  omega

/-- Column `c` of `m`, the columns beginning at `a`, of height `2^h`: its blocks of `2^k` cells,
`k ≤ h`, end before the columns do. -/
theorem sel_bound {a h k c m : ℕ} (hk : k ≤ h) (hc : c < m) :
    (a >>> h + c + 1) * 2 ^ k ≤ a + m * 2 ^ h := by
  rw [Nat.shiftRight_eq_div_pow]
  calc (a / 2 ^ h + c + 1) * 2 ^ k ≤ (a / 2 ^ h + m) * 2 ^ h :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hk)
    _ = a / 2 ^ h * 2 ^ h + m * 2 ^ h := Nat.add_mul _ _ _
    _ ≤ a + m * 2 ^ h := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem of_mem_valuesAt {known : List (ℕ × EF)} {cb : ℕ} {v : ℕ × EF} (h : v ∈ valuesAt known cb) :
    ∃ p ∈ known, v.1 = cb + p.1 := by
  simp only [valuesAt, List.mem_map] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, List.mem_mergeSort.mp hp, rfl⟩

theorem fst_lt_of_mem_indexed {evals : List EF} {p : ℕ × EF} (h : p ∈ indexed evals) :
    p.1 < evals.length := by
  simp only [indexed, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  have := List.mem_zipIdx hq
  simpa using this.2.1

/-- The memory's, the public input's and the bytecode's statements select blocks before the
tables' columns. -/
theorem firstStatements_inRange {n logMemory lb t : ℕ} {claims : LogupClaims EF} {pm : List EF}
    {pmEval : EF} (hn : 2 * 2 ^ logMemory + 2 ^ max lb t ≤ 2 ^ n) (hpm : pm.length ≤ logMemory) :
    ∀ st ∈ firstStatements n logMemory lb claims pm pmEval, InRange n st := by
  intro st hst
  have h1 : 2 ^ (lastN claims.gkrPoint logMemory).length ≤ 2 ^ logMemory :=
    Nat.pow_le_pow_right (by norm_num) (length_lastN_le _ _)
  have h2 : 2 ^ pm.length ≤ 2 ^ logMemory := Nat.pow_le_pow_right (by norm_num) hpm
  have h3 : ((2 * 2 ^ logMemory) >>> lb + 1) * 2 ^ (lastN claims.gkrPoint lb).length
      ≤ 2 * 2 ^ logMemory + 1 * 2 ^ lb :=
    sel_bound (c := 0) (length_lastN_le claims.gkrPoint lb) Nat.one_pos
  have h4 : 2 ^ lb ≤ 2 ^ max lb t := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  simp only [firstStatements, List.mem_cons, List.mem_nil_iff, or_false] at hst
  rcases hst with rfl | rfl | rfl
  · refine ⟨rfl, fun v hv => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · show (0 + 1) * 2 ^ (lastN claims.gkrPoint logMemory).length ≤ 2 ^ n
      omega
    · show (1 + 1) * 2 ^ (lastN claims.gkrPoint logMemory).length ≤ 2 ^ n
      omega
  · refine ⟨rfl, fun v hv => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    subst hv
    show (0 + 1) * 2 ^ pm.length ≤ 2 ^ n
    omega
  · refine ⟨rfl, fun v hv => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    subst hv
    show ((2 * 2 ^ logMemory) >>> lb + 1) * 2 ^ (lastN claims.gkrPoint lb).length ≤ 2 ^ n
    omega

/-- A table's statements select blocks of its columns. -/
theorem tableStatements_inRange {n lb : ℕ} {z sc : List EF} {off : ℕ} {x : Table × ℕ}
    {known : List (ℕ × EF)} {evals : List EF}
    (hoff : off + x.1.nColumns * 2 ^ x.2 ≤ 2 ^ n) (hc : 0 < x.1.nColumns)
    (hknown : ∀ p ∈ known, p.1 < x.1.nColumns) (hevals : evals.length ≤ x.1.nColumns + x.1.nShift)
    (hshift : x.1.nShift ≤ x.1.nColumns) :
    ∀ st ∈ tableStatements n lb z sc off x known evals, InRange n st := by
  intro st hst
  have hpos : 0 < 2 ^ x.2 := Nat.two_pow_pos _
  have hmul : 2 ^ x.2 ≤ x.1.nColumns * 2 ^ x.2 := Nat.le_mul_of_pos_left _ hc
  have hz : (lastN z x.2).length ≤ x.2 := length_lastN_le _ _
  have hs : ((lastN sc x.2).reverse).length ≤ x.2 := by
    rw [List.length_reverse]; exact length_lastN_le _ _
  simp only [tableStatements, List.mem_append, List.mem_singleton] at hst
  rcases hst with ((hst | rfl) | hst) | rfl
  · split at hst
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hst
      rcases hst with rfl | rfl
      · refine ⟨rfl, fun v hv => ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        subst hv
        simp only [List.length_nil, pow_zero, mul_one]
        omega
      · refine ⟨rfl, fun v hv => ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        subst hv
        simp only [List.length_nil, pow_zero, mul_one]
        omega
    · simp at hst
  · refine ⟨rfl, fun v hv => ?_⟩
    obtain ⟨p, hp, hv1⟩ := of_mem_valuesAt hv
    rw [hv1]
    exact le_trans (sel_bound hz (hknown p hp)) hoff
  · split at hst
    · simp at hst
    · obtain rfl : st = _ := List.mem_singleton.mp hst
      refine ⟨rfl, fun v hv => ?_⟩
      obtain ⟨p, hp, hv1⟩ := of_mem_valuesAt hv
      have := fst_lt_of_mem_indexed hp
      rw [List.length_drop] at this
      rw [hv1]
      exact le_trans (sel_bound hs (by omega)) hoff
  · refine ⟨rfl, fun v hv => ?_⟩
    obtain ⟨p, hp, hv1⟩ := of_mem_valuesAt hv
    have := fst_lt_of_mem_indexed hp
    rw [List.length_take] at this
    rw [hv1]
    exact le_trans (sel_bound hs (by omega)) hoff

/-- The loop adds nothing but the tables' statements. -/
theorem mem_foldl_stackStep_inv (n logMemory lb : ℕ) (wh : List (Table × ℕ))
    (claims : LogupClaims EF) (sc colEvals : List EF) :
    ∀ (l : List (Table × ℕ)) (s : List SparseStatement × ℕ × ℕ),
    ∀ st ∈ (l.foldl (stackStep n logMemory lb wh claims sc colEvals) s).1, st ∈ s.1
      ∨ ∃ i x evals, l[i]? = some x ∧ evals.length ≤ width x
        ∧ st ∈ tableStatements n lb claims.gkrPoint sc (tableOffset logMemory lb wh x.1.name) x
          (claims.columnEvals.getD (s.2.1 + i) []) evals
  | [], s, st, h => Or.inl h
  | y :: l, s, st, h => by
    rw [List.foldl_cons] at h
    rcases mem_foldl_stackStep_inv n logMemory lb wh claims sc colEvals l _ st h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨0, y, _, rfl, by simp [width], h⟩
    · obtain ⟨i, x, evals, hi, hl, hst⟩ := h
      refine Or.inr ⟨i + 1, x, evals, by simpa using hi, hl, ?_⟩
      have e : s.2.1 + (i + 1) = s.2.1 + 1 + i := by omega
      rw [e]
      exact hst

/-- The columns of a table's lookups are columns of the table, and it has no more next-row
columns than columns. -/
theorem tables_cols : ∀ t ∈ tables,
    (∀ y ∈ busTerms t.buses.tail, ∀ c ∈ y.1.columnsAt y.2, c < t.nColumns)
      ∧ t.nShift ≤ t.nColumns ∧ 0 < t.nColumns := by
  decide +kernel

/-- **The statements the verifier opens select blocks within the polynomial**, the polynomial
having at least as many cells as the layout. -/
theorem globalStatements_inRange {n logMemory lb he hx hp : ℕ} {claims : LogupClaims EF}
    {sc colEvals pm : List EF} {pmEval : EF}
    (hfound : List.Forall₂ Found (wh3 he hx hp) claims.columnEvals)
    (hn : stackedSize logMemory lb (wh3 he hx hp) ≤ 2 ^ n) (hpm : pm.length ≤ logMemory) :
    ∀ st ∈ globalStatements n logMemory lb (wh3 he hx hp) claims sc colEvals pm pmEval,
      InRange n st := by
  intro st hst
  rw [globalStatements_eq] at hst
  have hn' : 2 * 2 ^ logMemory + 2 ^ max lb (((wh3 he hx hp).map (·.2)).foldl max 0)
      + ((wh3 he hx hp).map fun x => x.1.nColumns * 2 ^ x.2).sum ≤ 2 ^ n := hn
  rcases mem_foldl_stackStep_inv n logMemory lb _ claims sc colEvals _ _ st hst with h | h
  · exact firstStatements_inRange (le_trans (Nat.le_add_right _ _) hn') hpm st h
  · obtain ⟨i, x, evals, hi, hl, hst⟩ := h
    have hx' : x ∈ wh3 he hx hp := List.mem_of_getElem? hi
    have ht : x.1 ∈ tables :=
      (show (wh3 he hx hp).map (·.1) = tables from rfl) ▸ List.mem_map_of_mem hx'
    obtain ⟨hcols, hshift, hpos⟩ := tables_cols x.1 ht
    have hnd : ((wh3 he hx hp).map (·.1.name)).Nodup := by
      have : (wh3 he hx hp).map (·.1.name) = tables.map (·.name) := rfl
      rw [this]
      exact tables_nodup
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hfound
    have hi' : i < (wh3 he hx hp).length := (List.getElem?_eq_some_iff.mp hi).1
    have hxi : (wh3 he hx hp).get ⟨i, hi'⟩ = x := (List.getElem?_eq_some_iff.mp hi).2
    have hf := hget i hi' (hlen ▸ hi')
    rw [hxi] at hf
    refine tableStatements_inRange (le_trans (tableOffset_le logMemory lb hnd hx') hn) hpos
      (fun p hp => ?_) hl hshift st hst
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hi'),
      Option.getD_some] at hp
    obtain ⟨y, hy, hc⟩ := hf.2.1 p hp
    exact hcols y hy p.1 hc

/-! ## How many values the statements have -/

/-- The values of a list of statements, counted. -/
def valueCount (l : List SparseStatement) : ℕ := (l.map (·.values.length)).sum

/-- A bound on the values of the statements the verifier opens: the memory's, the public input's
and the bytecode's four, and of each table the two program counters, the columns its lookups read
and the evaluations at the sumcheck's point. -/
def maxValues : ℕ := 4 + (tables.map fun t => 2 + lookupCols t + (t.nColumns + t.nShift)).sum

theorem length_valuesAt {V : Type} (evals : List (ℕ × V)) (b : ℕ) :
    (valuesAt evals b).length = evals.length := by
  simp [valuesAt]

theorem valueCount_tableStatements (n lb : ℕ) (z sc : List EF) (off : ℕ) (x : Table × ℕ)
    (known : List (ℕ × EF)) (evals : List EF) :
    valueCount (tableStatements n lb z sc off x known evals) ≤ 2 + known.length + evals.length := by
  have h : (evals.drop x.1.nColumns).length + (evals.take x.1.nColumns).length = evals.length := by
    rw [List.length_drop, List.length_take]; omega
  unfold tableStatements valueCount
  split_ifs <;>
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, length_valuesAt, indexed, List.length_map,
      List.length_zipIdx] <;> omega

theorem valueCount_foldl_stackStep (n logMemory lb : ℕ) (wh : List (Table × ℕ))
    (claims : LogupClaims EF) (sc colEvals : List EF) :
    ∀ (l : List (Table × ℕ)) (s : List SparseStatement × ℕ × ℕ),
    List.Forall₂ Found l (claims.columnEvals.drop s.2.1) →
    valueCount (l.foldl (stackStep n logMemory lb wh claims sc colEvals) s).1
      ≤ valueCount s.1 + (l.map fun x => 2 + lookupCols x.1 + width x).sum
  | [], s, _ => by simp
  | x :: l, s, hf => by
    rw [List.foldl_cons]
    obtain ⟨known, rest, hk, hrest, hd⟩ := List.forall₂_cons_left_iff.mp hf
    have hlt : s.2.1 < claims.columnEvals.length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at hd
      cases hd
    rw [List.drop_eq_getElem_cons hlt] at hd
    obtain ⟨rfl, rfl⟩ := List.cons.inj hd
    refine le_trans (valueCount_foldl_stackStep n logMemory lb wh claims sc colEvals l _ hrest) ?_
    have ht := valueCount_tableStatements n lb claims.gkrPoint sc
      (tableOffset logMemory lb wh x.1.name) x (claims.columnEvals.getD s.2.1 [])
      ((colEvals.drop s.2.2).take (x.1.nColumns + x.1.nShift))
    have hkl := hk.2.2
    have hw : ((colEvals.drop s.2.2).take (x.1.nColumns + x.1.nShift)).length ≤ width x := by
      rw [List.length_take]; exact Nat.min_le_left _ _
    have hg : claims.columnEvals.getD s.2.1 [] = claims.columnEvals[s.2.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg] at ht
    have hv : valueCount (stackStep n logMemory lb wh claims sc colEvals s x).1
        = valueCount s.1 + valueCount (tableStatements n lb claims.gkrPoint sc
          (tableOffset logMemory lb wh x.1.name) x (claims.columnEvals.getD s.2.1 [])
          ((colEvals.drop s.2.2).take (x.1.nColumns + x.1.nShift))) := by
      simp [stackStep, valueCount]
    rw [hv, hg, List.map_cons, List.sum_cons]
    omega

/-- **The statements the verifier opens have at most `maxValues` values.** -/
theorem globalStatements_valueCount {n logMemory lb he hx hp : ℕ} {claims : LogupClaims EF}
    {sc colEvals pm : List EF} {pmEval : EF}
    (hfound : List.Forall₂ Found (wh3 he hx hp) claims.columnEvals) :
    valueCount (globalStatements n logMemory lb (wh3 he hx hp) claims sc colEvals pm pmEval)
      ≤ maxValues := by
  rw [globalStatements_eq]
  exact valueCount_foldl_stackStep n logMemory lb _ claims sc colEvals _ _ hfound

end ZkLeanVM
