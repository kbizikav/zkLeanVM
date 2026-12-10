module

public import ZkLeanVM.Terminal.Degree
public import ZkLeanVM.Pads

@[expose] public section

/-!
# The terminal proof's sumcheck is sound

If the terminal proof's sumcheck passes on a claim of zero, the evaluations read at its point
are the witness's and no challenge is bad, then at every row of every section

* the table's own constraints, less the two of its precompile bus, vanish;
* no fraction's denominator is zero;

and the fractions of all rows of all sections add up to zero (`grouped_sound`). The steps: the
sumcheck's summand sums to the constraints' extensions at `eqPoint`, batched, plus the weighted
balance (`grouped_sumcheck`); a weight that is not the one bad value separates the two
(`balance_zero`); a batching challenge that is not bad makes each extension vanish
(`grouped_constraints`); a point that is not bad makes each constraint vanish at each row
(`grouped_rows`); and a group's helper, its constraint holding, is the inverse of its fractions'
common denominator (`Section.row_sound`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup

/-- A section's columns at row `r`. -/
def Section.rowFlat (s : Section) (w : TableWitness) (r : ℕ) : List EF :=
  (List.range s.nFlat).map fun i => (w.cols i).getD r 0

/-- A section's shifted columns at row `r`. -/
def Section.rowNext (s : Section) (w : TableWitness) (r : ℕ) : List EF :=
  (List.range s.nShift).map fun i => (w.next i).getD r 0

/-- A section's balance at row `r`: its helpers times its groups' numerators. -/
def Section.rowBalance (s : Section) (w : TableWitness) (gamma : EF) (betaEq : List EF) (r : ℕ) :
    EF :=
  (s.relation (s.rowFlat w r) (s.rowNext w r) gamma betaEq).2

variable (tw : String → TableWitness) (gamma : EF) (betaEq eqPoint A : List EF) (weight : EF)

/-- The balance of all rows of all sections. -/
def balance (l : List (Section × List EF)) : EF :=
  (l.map fun x =>
    ((List.range (2 ^ x.1.logRows)).map (x.1.rowBalance (tw x.1.name) gamma betaEq)).sum).sum

theorem evalML_bal (s : Section) (w : TableWitness) {n : ℕ} (hle : s.logRows ≤ n) :
    evalMultilinearByEvals (constraintTable betaEq w (s.balTable gamma weight, s.logRows) 0)
        (lastN (halves n) s.logRows)
      = weight * ((List.range (2 ^ s.logRows)).map (s.rowBalance w gamma betaEq)).sum := by
  have h2 := two_ne_zero_EF
  have hpow : (2 : EF)⁻¹ ^ s.logRows * (2 : EF) ^ s.logRows = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h2, one_pow]
  have hT : constraintTable betaEq w (s.balTable gamma weight, s.logRows) 0
      = (List.range (2 ^ s.logRows)).map fun r =>
        (2 : EF) ^ s.logRows * weight * s.rowBalance w gamma betaEq r := rfl
  rw [lastN_halves hle, evalML_half _ _ (by simp [constraintTable]), hT, List.sum_map_mul_left,
    ← mul_assoc, ← mul_assoc, hpow, one_mul]

theorem dotProduct_ones : ∀ L : List EF,
    Verifier.dotProduct (List.replicate L.length 1) L = L.sum
  | [] => by simp [dotProduct_nil_left]
  | x :: L => by
    rw [List.length_cons, List.replicate_succ, dotProduct_cons, dotProduct_ones L, one_mul,
      List.sum_cons]

theorem actual_bal {n : ℕ} : ∀ l : List (Section × List EF), (∀ x ∈ l, x.1.logRows ≤ n) →
    actual tw (halves n) betaEq (balTables gamma weight l)
      = l.map fun x => weight
        * ((List.range (2 ^ x.1.logRows)).map (x.1.rowBalance (tw x.1.name) gamma betaEq)).sum
  | [], _ => rfl
  | x :: rest, h => by
    have ih := actual_bal rest fun y hy => h y (List.mem_cons_of_mem _ hy)
    show ((List.range 1).map fun k => evalMultilinearByEvals
        (constraintTable betaEq (tw x.1.name) (x.1.balTable gamma weight, x.1.logRows) k)
        (lastN (halves n) x.1.logRows))
      ++ actual tw (halves n) betaEq (balTables gamma weight rest) = _
    rw [ih, List.map_cons]
    simp only [List.range_one, List.map_cons, List.map_nil, List.singleton_append]
    rw [evalML_bal gamma betaEq weight x.1 _ (h x List.mem_cons_self)]

/-- **The sumcheck's claim.** If the sumcheck's checks pass on a claim of zero, the evaluations
read at its point are the witness's and no challenge of the sumcheck is bad, then the
constraints' extensions at `eqPoint`, batched, and the weighted balance add up to zero. -/
theorem grouped_sumcheck {l : List (Section × List EF)} {n : ℕ}
    {rounds : List (List EF × EF)} {value : EF}
    (hl : ∀ x ∈ l, x.1.Deg ∧ ColsSized (tw x.1.name) (x.1.consTable gamma, x.1.logRows)
      ∧ x.1.logRows ≤ n ∧ x.1.logRows ≤ eqPoint.length
      ∧ x.1.TrueAt (tw x.1.name) gamma x.2 (naturalPoint (rounds.map (·.2)) x.1.logRows))
    (hclaim : sumcheckClaim 0 rounds = some value) (hrounds : rounds.length = n)
    (hfinal : finalEvaluation gamma betaEq eqPoint A weight (rounds.map (·.2)) l 0 = value)
    (hav : SumcheckAvoids 11
      (fun pt => groupedSummand tw gamma betaEq eqPoint A weight n l pt.reverse) [] rounds) :
    Verifier.dotProduct A (actual tw eqPoint betaEq (consTables gamma l))
      + weight * balance tw gamma betaEq l = 0 := by
  by_contra hne
  have hcons : ∀ x ∈ consTables gamma l, AirDeg x.1 ∧ ColsSized (tw x.1.name) x ∧ x.2 ≤ n
      ∧ x.2 ≤ eqPoint.length := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨consTable_airDeg y.1 gamma (hl y hy).1, (hl y hy).2.1, (hl y hy).2.2.1,
      (hl y hy).2.2.2.1⟩
  have hbal : ∀ x ∈ balTables gamma weight l, AirDeg x.1 ∧ ColsSized (tw x.1.name) x ∧ x.2 ≤ n
      ∧ x.2 ≤ (halves n).length := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨balTable_airDeg y.1 gamma weight (hl y hy).1,
      ⟨(hl y hy).2.1.cols, (hl y hy).2.1.next⟩, (hl y hy).2.2.1, by
        simpa [halves] using (hl y hy).2.2.1⟩
  have hones := dotProduct_ones (l.map fun x => weight
    * ((List.range (2 ^ x.1.logRows)).map (x.1.rowBalance (tw x.1.name) gamma betaEq)).sum)
  rw [List.length_map, List.sum_map_mul_left] at hones
  have hcube : cubeSum rounds.length
        (fun y => groupedSummand tw gamma betaEq eqPoint A weight n l (y ++ []).reverse)
      = Verifier.dotProduct A (actual tw eqPoint betaEq (consTables gamma l))
        + weight * balance tw gamma betaEq l := by
    simp only [List.append_nil]
    rw [cubeSum_reverse, hrounds]
    show cubeSum n (fun pt => summand tw eqPoint betaEq A (consTables gamma l) 0 pt
      + summand tw (halves n) betaEq (List.replicate l.length 1) (balTables gamma weight l) 0 pt)
      = _
    rw [cubeSum_add, cubeSum_summand tw eqPoint betaEq A (consTables gamma l) 0 hcons,
      cubeSum_summand tw (halves n) betaEq _ (balTables gamma weight l) 0 hbal, List.drop_zero,
      List.drop_zero, actual_bal tw gamma betaEq weight l fun x hx => (hl x hx).2.2.1, hones]
    rfl
  have hdeg : DegLE 11 (groupedSummand tw gamma betaEq eqPoint A weight n l) :=
    (degLE_summand tw eqPoint betaEq A (consTables gamma l) 0 fun x hx =>
      ⟨(hcons x hx).1, by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact Nat.le_refl 11⟩).add
    (degLE_summand tw (halves n) betaEq _ (balTables gamma weight l) 0 fun x hx =>
      ⟨(hbal x hx).1, by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact Nat.le_refl 11⟩)
  refine sumcheck_sound hdeg.reverse rounds [] 0 value (by rw [hcube]; exact fun h => hne h.symm)
    hclaim hav ?_
  show value = groupedSummand tw gamma betaEq eqPoint A weight n l
    (sumcheckPoint rounds ++ []).reverse
  rw [List.append_nil, sumcheckPoint, List.reverse_reverse, ← hfinal,
    finalEvaluation_eq tw gamma betaEq eqPoint A weight _ l (fun x hx =>
      ⟨by rw [List.length_map, hrounds]; exact (hl x hx).2.2.1, (hl x hx).2.2.2.2⟩),
    List.length_map, hrounds]

/-! ## The weight and the batching challenge -/

/-- The one weight for which a balance that is not zero cancels the constraints' sum. -/
noncomputable def weightBad (C B : EF) : Finset EF := {-C / B}

theorem card_weightBad (C B : EF) : (weightBad C B).card = 1 := Finset.card_singleton _

theorem balance_zero {C B w : EF} (h : C + w * B = 0) (hw : w ∉ weightBad C B) : B = 0 := by
  by_contra hB
  apply hw
  rw [weightBad, Finset.mem_singleton]
  field_simp
  linear_combination h

/-- A batching challenge that is not bad: every constraint's extension vanishes at `eqPoint`. -/
theorem grouped_constraints {l : List (Section × List EF)} {N : ℕ} {alpha : EF}
    (hN : (actual tw eqPoint betaEq (consTables gamma l)).length ≤ N)
    (hzero : Verifier.dotProduct (powers alpha N) (actual tw eqPoint betaEq (consTables gamma l))
      = 0)
    (halpha : alpha ∉ coeffsBad (actual tw eqPoint betaEq (consTables gamma l))
      (List.replicate (actual tw eqPoint betaEq (consTables gamma l)).length 0)) :
    ∀ x ∈ l, ∀ k < x.1.nConstraints, evalMultilinearByEvals
      (constraintTable betaEq (tw x.1.name) (x.1.consTable gamma, x.1.logRows) k)
      (lastN eqPoint x.1.logRows) = 0 := by
  have hall : actual tw eqPoint betaEq (consTables gamma l)
      = List.replicate (actual tw eqPoint betaEq (consTables gamma l)).length 0 := by
    by_contra hne
    refine evalUnivariate_ne (by simp) hne halpha ?_
    rw [evalUnivariate_replicate_zero, ← dotProduct_powers alpha _ N hN, hzero]
  intro x hx k hk
  have hmem : evalMultilinearByEvals
      (constraintTable betaEq (tw x.1.name) (x.1.consTable gamma, x.1.logRows) k)
      (lastN eqPoint x.1.logRows) ∈ actual tw eqPoint betaEq (consTables gamma l) :=
    List.mem_flatMap.mpr ⟨(x.1.consTable gamma, x.1.logRows), List.mem_map.mpr ⟨x, hx, rfl⟩,
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
  rw [hall] at hmem
  exact List.eq_of_mem_replicate hmem

/-- A point that is not bad: every constraint vanishes at every row. -/
theorem grouped_rows (order : List ℕ) (hall : ∀ i < eqPoint.length, i ∈ order) {s : Section}
    {w : TableWitness} (hz : s.logRows ≤ eqPoint.length)
    (hzero : ∀ k < s.nConstraints, evalMultilinearByEvals
      (constraintTable betaEq w (s.consTable gamma, s.logRows) k) (lastN eqPoint s.logRows) = 0)
    (hav : ∀ k < s.nConstraints, DrawAvoids (fun z' => evalMultilinearByEvals
      (constraintTable betaEq w (s.consTable gamma, s.logRows) k) (lastN z' s.logRows))
      eqPoint [] order) :
    ∀ r < 2 ^ s.logRows, ∀ k < s.nConstraints,
      (s.relation (s.rowFlat w r) (s.rowNext w r) gamma betaEq).1.getD k 0 = 0 :=
  fun r hr k hk => constraint_rows eqPoint betaEq w (x := (s.consTable gamma, s.logRows)) hz
    order hall (hzero k hk) (hav k hk) r hr

/-! ## A row -/

theorem sum_chunks {α : Type} (φ : α → EF) : ∀ (m : ℕ) (L : List α), L.length ≤ 8 * m →
    ((List.range m).map fun g => (((L.drop (8 * g)).take 8).map φ).sum).sum = (L.map φ).sum
  | 0, L, h => by
    obtain rfl : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp
  | m + 1, L, h => by
    have ih := sum_chunks φ m (L.drop 8) (by rw [List.length_drop]; omega)
    have h2 : ((fun g => (((L.drop (8 * g)).take 8).map φ).sum) ∘ Nat.succ)
        = fun g => ((((L.drop 8).drop (8 * g)).take 8).map φ).sum := by
      funext g
      simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, h2, ih]
    simp only [Nat.mul_zero, List.drop_zero]
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]

theorem mem_chunk {α : Type} {L : List α} {m : ℕ} (h : L.length ≤ 8 * m) {f : α} (hf : f ∈ L) :
    ∃ g < m, f ∈ (L.drop (8 * g)).take 8 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  refine ⟨i / 8, by omega, List.mem_iff_getElem.mpr ⟨i % 8, ?_, ?_⟩⟩
  · rw [List.length_take, List.length_drop]
    omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega

/-- **A row whose constraints hold**: the table's own constraints hold, no fraction's
denominator is zero, and the row's balance is the sum of its fractions. -/
theorem Section.row_sound (s : Section) (hdeg : s.Deg) {flat shift : List EF}
    (hcover : (s.fractions flat shift gamma betaEq).length ≤ 8 * s.groups.length)
    (h : ∀ k < s.nConstraints, (s.relation flat shift gamma betaEq).1.getD k 0 = 0) :
    (∀ k < s.nConstraints - s.groups.length, (s.own flat shift betaEq).getD k 0 = 0)
      ∧ (∀ f ∈ s.fractions flat shift gamma betaEq, f.2 ≠ 0)
      ∧ (s.relation flat shift gamma betaEq).2
        = ((s.fractions flat shift gamma betaEq).map fun f => f.1 * f.2⁻¹).sum := by
  have hown := s.own_length betaEq hdeg flat shift
  have hle : s.groups.length ≤ s.nConstraints := by simp [Section.nConstraints]
  simp only [Section.relation_fst] at h
  have hgroup : ∀ g < s.groups.length, (s.group flat shift gamma betaEq g).1 = 0 := by
    intro g hg
    have := h (s.nConstraints - s.groups.length + g) (by omega)
    rwa [List.getD_append_right _ _ _ _ (by rw [hown]; omega), hown, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg] at this
  have hsound := fun g hg => group_sound (hgroup g hg)
  refine ⟨fun k hk => ?_, fun f hf => ?_, ?_⟩
  · have := h k (by omega)
    rwa [List.getD_append _ _ _ _ (by rw [hown]; exact hk)] at this
  · obtain ⟨g, hg, hfg⟩ := mem_chunk hcover hf
    exact (hsound g hg).1 f hfg
  · rw [Section.relation_snd, sum_eq, ← sum_chunks _ _ _ hcover]
    congr 1
    refine List.map_congr_left fun g hg => ?_
    exact (hsound g (List.mem_range.mp hg)).2

/-- **The terminal proof's sumcheck is sound.** If its checks pass on a claim of zero, the
evaluations read at its point are the witness's, and neither a challenge of the sumcheck, nor
the weight, nor the batching challenge, nor a coordinate of `eqPoint` is bad, then at every row
of every section the table's own constraints hold and no fraction's denominator is zero, and
all the fractions add up to zero. `N` is the number of constraints and `n` the tallest
section's height. -/
theorem grouped_sound {l : List (Section × List EF)} {n N : ℕ} {rounds : List (List EF × EF)}
    {value alpha : EF} (order : List ℕ)
    (hl : ∀ x ∈ l, x.1.Deg ∧ ColsSized (tw x.1.name) (x.1.consTable gamma, x.1.logRows)
      ∧ x.1.logRows ≤ n ∧ x.1.logRows ≤ eqPoint.length
      ∧ x.1.TrueAt (tw x.1.name) gamma x.2 (naturalPoint (rounds.map (·.2)) x.1.logRows))
    (hcover : ∀ x ∈ l, ∀ r < 2 ^ x.1.logRows,
      (x.1.fractions (x.1.rowFlat (tw x.1.name) r) (x.1.rowNext (tw x.1.name) r) gamma
        betaEq).length ≤ 8 * x.1.groups.length)
    (hN : (actual tw eqPoint betaEq (consTables gamma l)).length ≤ N)
    (hclaim : sumcheckClaim 0 rounds = some value) (hrounds : rounds.length = n)
    (hfinal : finalEvaluation gamma betaEq eqPoint (powers alpha N) weight (rounds.map (·.2)) l 0
      = value)
    (hav : SumcheckAvoids 11 (fun pt =>
      groupedSummand tw gamma betaEq eqPoint (powers alpha N) weight n l pt.reverse) [] rounds)
    (hweight : weight ∉ weightBad
      (Verifier.dotProduct (powers alpha N) (actual tw eqPoint betaEq (consTables gamma l)))
      (balance tw gamma betaEq l))
    (halpha : alpha ∉ coeffsBad (actual tw eqPoint betaEq (consTables gamma l))
      (List.replicate (actual tw eqPoint betaEq (consTables gamma l)).length 0))
    (hall : ∀ i < eqPoint.length, i ∈ order)
    (hdraw : ∀ x ∈ l, ∀ k < x.1.nConstraints, DrawAvoids (fun z' => evalMultilinearByEvals
      (constraintTable betaEq (tw x.1.name) (x.1.consTable gamma, x.1.logRows) k)
      (lastN z' x.1.logRows)) eqPoint [] order) :
    (∀ x ∈ l, ∀ r < 2 ^ x.1.logRows,
      (∀ k < x.1.nConstraints - x.1.groups.length,
        (x.1.own (x.1.rowFlat (tw x.1.name) r) (x.1.rowNext (tw x.1.name) r) betaEq).getD k 0 = 0)
      ∧ ∀ f ∈ x.1.fractions (x.1.rowFlat (tw x.1.name) r) (x.1.rowNext (tw x.1.name) r) gamma
        betaEq, f.2 ≠ 0)
    ∧ (l.map fun x => ((List.range (2 ^ x.1.logRows)).map fun r =>
        ((x.1.fractions (x.1.rowFlat (tw x.1.name) r) (x.1.rowNext (tw x.1.name) r) gamma
          betaEq).map fun f => f.1 * f.2⁻¹).sum).sum).sum = 0 := by
  have h0 := grouped_sumcheck tw gamma betaEq eqPoint (powers alpha N) weight hl hclaim hrounds
    hfinal hav
  have hB := balance_zero h0 hweight
  rw [hB, mul_zero, add_zero] at h0
  have hext := grouped_constraints tw gamma betaEq eqPoint hN h0 halpha
  have hrow := fun x (hx : x ∈ l) r (hr : r < 2 ^ x.1.logRows) =>
    x.1.row_sound gamma betaEq (hl x hx).1 (hcover x hx r hr)
      (grouped_rows gamma betaEq eqPoint order hall (hl x hx).2.2.2.1 (hext x hx) (hdraw x hx)
        r hr)
  refine ⟨fun x hx r hr => ⟨(hrow x hx r hr).1, (hrow x hx r hr).2.1⟩, ?_⟩
  rw [← hB, balance]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  congr 1
  exact List.map_congr_left fun r hr => ((hrow x hx r (List.mem_range.mp hr)).2.2).symm

end ZkLeanVM.Terminal
