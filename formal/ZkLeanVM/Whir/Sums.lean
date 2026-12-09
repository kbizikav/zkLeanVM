module

public import ZkLeanVM.Whir.Leaf

@[expose] public section

/-!
# The opening's sums

A round of the opening claims a sum over the cube of a weight times the committed polynomial.
The weight is the statements' weights combined with powers of a challenge, on top of the weight
the rounds before left.

* The weights are affine in each coordinate (`Aff`, `weightAt_aff`, `roundWeights_aff`), so the
  summand has degree 2 in each (`Aff.degLE`).
* The combination: a polynomial for which the claim or a statement fails keeps failing the
  combined claim, outside as many challenges as there are values (`gamma_bad`).
* The folding sumcheck binds the first coordinates, and leaves the claim of the next round
  (`gSum`, `fold_claim`).
* The verifier's last loop adds up the weights of all rounds (`wsum`, `wsum_snoc`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Air

/-! ## Functions affine in each coordinate -/

/-- Affine in each coordinate, on the points of `n` coordinates. -/
def Aff (n : ℕ) (W : List EF → EF) : Prop :=
  ∀ pre suf : List EF, pre.length + 1 + suf.length = n →
    ∃ a b : EF, ∀ c, W (pre ++ c :: suf) = a + b * c

theorem Aff.const (n : ℕ) (a : EF) : Aff n fun _ => a := fun _ _ _ => ⟨a, 0, fun c => by ring⟩

theorem Aff.add {n : ℕ} {W W' : List EF → EF} (h : Aff n W) (h' : Aff n W') :
    Aff n fun y => W y + W' y := fun pre suf hl => by
  obtain ⟨a, b, hab⟩ := h pre suf hl
  obtain ⟨a', b', hab'⟩ := h' pre suf hl
  exact ⟨a + a', b + b', fun c => by show W _ + W' _ = _; rw [hab, hab']; ring⟩

theorem Aff.mul_const {n : ℕ} {W : List EF → EF} (h : Aff n W) (k : EF) :
    Aff n fun y => W y * k := fun pre suf hl => by
  obtain ⟨a, b, hab⟩ := h pre suf hl
  exact ⟨a * k, b * k, fun c => by show W _ * k = _; rw [hab]; ring⟩

/-- A function of `k + n` coordinates, its first `k` bound. -/
theorem Aff.shift {k n : ℕ} {W : List EF → EF} (h : Aff (k + n) W) {sc : List EF}
    (hsc : sc.length = k) : Aff n fun y => W (sc ++ y) := fun pre suf hl => by
  obtain ⟨a, b, hab⟩ := h (sc ++ pre) suf (by rw [List.length_append]; omega)
  exact ⟨a, b, fun c => by rw [← hab c, List.append_assoc]⟩

/-- A point cut or filled with zeros to `n` coordinates. -/
def pad (n : ℕ) (y : List EF) : List EF := (y ++ List.replicate n 0).take n

theorem pad_of_length {n : ℕ} {y : List EF} (h : y.length = n) : pad n y = y := by
  rw [pad, List.take_append_of_le_length h.ge, List.take_of_length_le h.le]

theorem take_append_replicate {m n : ℕ} (h : m ≤ n) (l : List EF) :
    (l ++ List.replicate n 0).take m = (l ++ List.replicate m 0).take m := by
  rw [List.take_append, List.take_append, List.take_replicate, List.take_replicate]
  congr 2
  omega

/-- A function affine in each coordinate on the points of `n` coordinates has degree 1 in each,
once every point is cut or filled to `n` coordinates. -/
theorem Aff.degLE {n : ℕ} {W : List EF → EF} (h : Aff n W) : DegLE 1 fun y => W (pad n y) := by
  refine DegLE.of_affine fun pre suf => ?_
  by_cases hp : pre.length < n
  · obtain ⟨a, b, hab⟩ := h pre (pad (n - pre.length - 1) suf) (by
      rw [pad, List.length_take, List.length_append, List.length_replicate]; omega)
    refine ⟨a, b, fun c => ?_⟩
    rw [← hab c]
    congr 1
    obtain ⟨j, hj⟩ : ∃ j, n - pre.length = j + 1 := ⟨n - pre.length - 1, by omega⟩
    unfold pad
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), List.cons_append,
      hj, List.take_succ_cons, Nat.add_sub_cancel, take_append_replicate (by omega)]
  · refine ⟨W (pre.take n), 0, fun c => ?_⟩
    rw [pad, List.append_assoc, List.take_append_of_le_length (by omega)]
    ring

/-! ## The weights are affine -/

theorem eqAtIndex_affine (sel : ℕ) : ∀ (m : ℕ) (pre suf : List EF),
    ∃ a b : EF, ∀ c, eqAtIndex (pre ++ c :: suf) sel m = a + b * c
  | 0, _, _ => ⟨1, 0, fun c => by simp [eqAtIndex, prod_eq]⟩
  | m + 1, [], suf => by
    by_cases hb : (sel >>> m) % 2 = 1
    · exact ⟨0, eqAtIndex suf sel m, fun c => by
        rw [List.nil_append, eqAtIndex_cons, ite_eq_left hb]; ring⟩
    · exact ⟨eqAtIndex suf sel m, -eqAtIndex suf sel m, fun c => by
        rw [List.nil_append, eqAtIndex_cons, ite_eq_right hb]; ring⟩
  | m + 1, y :: pre, suf => by
    obtain ⟨a, b, hab⟩ := eqAtIndex_affine sel m pre suf
    exact ⟨(if (sel >>> m) % 2 = 1 then y else 1 - y) * a,
      (if (sel >>> m) % 2 = 1 then y else 1 - y) * b, fun c => by
        rw [List.cons_append, eqAtIndex_cons, hab]; ring⟩

theorem eqAtIndex_append_of_le {a b : List EF} {sel m : ℕ} (h : m ≤ a.length) :
    eqAtIndex (a ++ b) sel m = eqAtIndex a sel m := by
  simp only [eqAtIndex]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have hj := List.mem_range.mp hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < a.length by omega)]

theorem nxA_affine : ∀ (x pre suf : List EF), ∃ a b : EF, ∀ c, nxA x (pre ++ c :: suf) = a + b * c
  | [], _, _ => ⟨1, 0, fun c => by simp [nxA]⟩
  | x1 :: x, [], suf => ⟨x1 * nxA x suf, -(x1 * nxA x suf), fun c => by
      rw [List.nil_append, nxA]; ring⟩
  | x1 :: x, y1 :: pre, suf => by
    obtain ⟨a, b, hab⟩ := nxA_affine x pre suf
    exact ⟨x1 * (1 - y1) * a, x1 * (1 - y1) * b, fun c => by
      rw [List.cons_append, nxA, hab]; ring⟩

theorem nxS_affine : ∀ (x pre suf : List EF), ∃ a b : EF, ∀ c, nxS x (pre ++ c :: suf) = a + b * c
  | [], _, _ => ⟨0, 0, fun c => by simp [nxS]⟩
  | x1 :: x, [], suf =>
    ⟨(1 - x1) * nxS x suf, (1 - x1) * nxA x suf + (2 * x1 - 1) * nxS x suf, fun c => by
      rw [List.nil_append, nxS]; ring⟩
  | x1 :: x, y1 :: pre, suf => by
    obtain ⟨a, b, hab⟩ := nxA_affine x pre suf
    obtain ⟨a', b', hab'⟩ := nxS_affine x pre suf
    exact ⟨(1 - x1) * y1 * a + (x1 * y1 + (1 - x1) * (1 - y1)) * a',
      (1 - x1) * y1 * b + (x1 * y1 + (1 - x1) * (1 - y1)) * b', fun c => by
        rw [List.cons_append, nxS, hab, hab']; ring⟩

theorem nextMle_affine (x pre suf : List EF) :
    ∃ a b : EF, ∀ c, nextMle x (pre ++ c :: suf) = a + b * c := by
  obtain ⟨a, b, hab⟩ := nxS_affine x pre suf
  exact ⟨a, b + x.prod * (pre.prod * suf.prod), fun c => by
    rw [nextMle_eq, hab, List.prod_append, List.prod_cons]; ring⟩

/-- **A statement's weight is affine in each coordinate.** -/
theorem weightAt_aff (s : SparseStatement) (sel : ℕ) : Aff s.totalNumVariables (weightAt s sel) := by
  intro pre suf hl
  have hlen : ∀ c, (pre ++ c :: suf).length = s.totalNumVariables := fun c => by
    rw [List.length_append, List.length_cons]; omega
  by_cases hp : pre.length < s.totalNumVariables - s.point.length
  · obtain ⟨a, b, hab⟩ := eqAtIndex_affine sel (s.totalNumVariables - s.point.length) pre suf
    have hdrop : ∀ c, (pre ++ c :: suf).drop ((pre ++ c :: suf).length - s.point.length)
        = suf.drop (s.totalNumVariables - s.point.length - pre.length - 1) := fun c => by
      obtain ⟨j, hj⟩ : ∃ j, s.totalNumVariables - s.point.length - pre.length = j + 1 :=
        ⟨s.totalNumVariables - s.point.length - pre.length - 1, by omega⟩
      rw [hlen, List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hj,
        List.drop_succ_cons, Nat.add_sub_cancel]
    refine ⟨a * (if s.isNext then nextMle s.point (suf.drop
        (s.totalNumVariables - s.point.length - pre.length - 1))
      else eqPoly s.point (suf.drop (s.totalNumVariables - s.point.length - pre.length - 1))),
      b * (if s.isNext then nextMle s.point (suf.drop
        (s.totalNumVariables - s.point.length - pre.length - 1))
      else eqPoly s.point (suf.drop (s.totalNumVariables - s.point.length - pre.length - 1))),
      fun c => ?_⟩
    rw [weightAt, hdrop, hab]
    ring
  · have hdrop : ∀ c, (pre ++ c :: suf).drop ((pre ++ c :: suf).length - s.point.length)
        = pre.drop (s.totalNumVariables - s.point.length) ++ c :: suf := fun c => by
      rw [hlen, List.drop_append_of_le_length (by omega)]
    obtain ⟨a, b, hab⟩ : ∃ a b : EF, ∀ c,
        (if s.isNext then
          nextMle s.point (pre.drop (s.totalNumVariables - s.point.length) ++ c :: suf)
        else eqPoly s.point (pre.drop (s.totalNumVariables - s.point.length) ++ c :: suf))
          = a + b * c := by
      split
      · exact nextMle_affine _ _ _
      · exact eqPoly_affine _ _ _
    refine ⟨eqAtIndex pre sel (s.totalNumVariables - s.point.length) * a,
      eqAtIndex pre sel (s.totalNumVariables - s.point.length) * b, fun c => ?_⟩
    rw [weightAt, hdrop, hab, eqAtIndex_append_of_le (by omega)]
    ring

/-- The weights of the statements' values, as functions of the point. -/
def weightFns (stm : List SparseStatement) : List (List EF → EF) :=
  stm.flatMap fun s => s.values.map fun v => weightAt s v.1

theorem roundWeights_eq_fns (y co : List EF) (stm : List SparseStatement) :
    roundWeights y co stm = dotProduct ((weightFns stm).map (· y)) co := by
  rw [roundWeights_eq]
  congr 1
  simp [weightFns, List.map_flatMap, Function.comp_def]

theorem weightFns_aff {n : ℕ} {stm : List SparseStatement}
    (hn : ∀ st ∈ stm, st.totalNumVariables = n) : ∀ f ∈ weightFns stm, Aff n f := by
  intro f hf
  obtain ⟨s, hs, hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
  exact hn s hs ▸ weightAt_aff s v.1

theorem aff_dotProduct {n : ℕ} : ∀ (fs : List (List EF → EF)) (co : List EF),
    (∀ f ∈ fs, Aff n f) → Aff n fun y => dotProduct (fs.map (· y)) co
  | [], co, _ => by simpa [dotProduct_nil_left] using Aff.const n 0
  | f :: fs, [], _ => by simpa [dotProduct_nil_right] using Aff.const n 0
  | f :: fs, c :: co, h => by
    simp only [List.map_cons, dotProduct_cons]
    exact ((h f List.mem_cons_self).mul_const c).add
      (aff_dotProduct fs co fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- **A round's weights are affine in each coordinate.** -/
theorem roundWeights_aff {n : ℕ} {stm : List SparseStatement}
    (hn : ∀ st ∈ stm, st.totalNumVariables = n) (co : List EF) :
    Aff n fun y => roundWeights y co stm := by
  simp only [roundWeights_eq_fns]
  exact aff_dotProduct _ co (weightFns_aff hn)

/-! ## The combination of a round's statements -/

theorem cubeSum_dotProduct (n : ℕ) (p : List EF → EF) : ∀ (fs : List (List EF → EF))
    (co : List EF), cubeSum n (fun y => dotProduct (fs.map (· y)) co * p y)
      = dotProduct (fs.map fun f => cubeSum n fun y => f y * p y) co
  | [], co => by simp [dotProduct_nil_left, cubeSum_zero]
  | f :: fs, [] => by simp [dotProduct_nil_right, cubeSum_zero]
  | f :: fs, c :: co => by
    simp only [List.map_cons, dotProduct_cons]
    rw [← cubeSum_dotProduct n p fs co]
    have e : (fun y => (f y * c + dotProduct (fs.map (· y)) co) * p y)
        = fun y => c * (f y * p y) + dotProduct (fs.map (· y)) co * p y := by
      funext y; ring
    rw [e, cubeSum_add, cubeSum_mul_left]
    ring

/-- What a polynomial gives each value of the statements: the sum of the value's weight times
the polynomial. -/
def lhsVals (n : ℕ) (P : List EF) (stm : List SparseStatement) : List EF :=
  (weightFns stm).map fun f => cubeSum n fun y => f y * evalMultilinearByEvals P y

/-- The statements' values. -/
def rhsVals (stm : List SparseStatement) : List EF := stm.flatMap fun s => s.values.map (·.2)

theorem length_lhsVals (n : ℕ) (P : List EF) (stm : List SparseStatement) :
    (lhsVals n P stm).length = (rhsVals stm).length := by
  simp [lhsVals, rhsVals, weightFns, List.length_flatMap]

/-- A polynomial that gives every value its own satisfies the statements. -/
theorem holdsW_of_vals_eq {n : ℕ} {P : List EF} : ∀ {stm : List SparseStatement},
    (∀ st ∈ stm, st.totalNumVariables = n) → lhsVals n P stm = rhsVals stm →
    ∀ st ∈ stm, st.HoldsW P
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | s :: stm, hn, h => by
    have h' : (s.values.map fun v => cubeSum n fun y =>
          weightAt s v.1 y * evalMultilinearByEvals P y) ++ lhsVals n P stm
        = s.values.map (·.2) ++ rhsVals stm := by
      simpa [lhsVals, rhsVals, weightFns, List.map_flatMap, Function.comp_def] using h
    obtain ⟨h1, h2⟩ := List.append_inj h' (by simp)
    intro st hst
    rcases List.mem_cons.mp hst with rfl | hst
    · intro v hv
      rw [hn st List.mem_cons_self]
      exact (List.map_inj_left.mp h1 v hv).symm
    · exact holdsW_of_vals_eq (fun t ht => hn t (List.mem_cons_of_mem _ ht)) h2 st hst

theorem dotProduct_comm : ∀ a b : List EF, dotProduct a b = dotProduct b a
  | [], b => by rw [dotProduct_nil_left, dotProduct_nil_right]
  | _ :: _, [] => by rw [dotProduct_nil_left, dotProduct_nil_right]
  | x :: a, y :: b => by rw [dotProduct_cons, dotProduct_cons, dotProduct_comm a b, mul_comm]

/-- The powers of a challenge from the first, against values: the polynomial with one more
coefficient in front, less that coefficient. -/
theorem dotProduct_powers_drop (x t : EF) (v : List EF) (n : ℕ) (hv : v.length ≤ n) :
    dotProduct ((powers x (n + 1)).drop 1) v = evalUnivariate (t :: v) x - t := by
  have h := dotProduct_powers x (t :: v) (n + 1) (by simpa using hv)
  have hp : powers x (n + 1) = 1 :: (powers x (n + 1)).drop 1 := by
    simp only [powers, List.range_succ_eq_map, List.map_cons, List.drop_succ_cons, List.drop_zero,
      EF_pow_eq, pow_zero]
  rw [hp, dotProduct_cons] at h
  rw [← h]
  ring

theorem combine_eq (target : EF) (stm : List SparseStatement) (γ : EF) (prev : Bool) :
    combineWhirConstraints target stm γ prev
      = (target + dotProduct ((powers γ ((rhsVals stm).length + if prev then 1 else 0)).drop
          (if prev then 1 else 0)) (rhsVals stm),
        (powers γ ((rhsVals stm).length + if prev then 1 else 0)).drop
          (if prev then 1 else 0)) := rfl

/-- **The combination of a round's statements.** A polynomial for which the claim carried over
or one of the statements fails keeps failing the combined claim, outside as many challenges as
there are values. -/
theorem gamma_bad {n : ℕ} {P : List EF} {W0 : List EF → EF} {target : EF}
    {stm : List SparseStatement} (hn : ∀ st ∈ stm, st.totalNumVariables = n) (prev : Bool)
    (hprev : prev = false →
      target = cubeSum n fun y => W0 y * evalMultilinearByEvals P y)
    (hinv : ¬ ((cubeSum n fun y => W0 y * evalMultilinearByEvals P y) = target ∧
      ∀ st ∈ stm, st.HoldsW P)) :
    ∃ S : Finset EF, S.card ≤ (rhsVals stm).length + (if prev then 1 else 0) - 1 ∧ ∀ γ ∉ S,
      (combineWhirConstraints target stm γ prev).1 ≠ cubeSum n fun y =>
        (W0 y + roundWeights y (combineWhirConstraints target stm γ prev).2 stm)
          * evalMultilinearByEvals P y := by
  have hsum : ∀ co : List EF, (cubeSum n fun y =>
      (W0 y + roundWeights y co stm) * evalMultilinearByEvals P y)
      = (cubeSum n fun y => W0 y * evalMultilinearByEvals P y)
        + dotProduct co (lhsVals n P stm) := fun co => by
    rw [dotProduct_comm, lhsVals, ← cubeSum_dotProduct, ← cubeSum_add]
    refine cubeSum_congr fun y _ _ => ?_
    rw [roundWeights_eq_fns]
    ring
  have hlen := length_lhsVals n P stm
  cases prev with
  | false =>
    have ht := hprev rfl
    have hne : rhsVals stm ≠ lhsVals n P stm := fun e =>
      hinv ⟨ht.symm, holdsW_of_vals_eq hn e.symm⟩
    have hpos : 0 < (rhsVals stm).length := by
      rcases Nat.eq_zero_or_pos (rhsVals stm).length with h0 | h0
      · exact absurd ((List.length_eq_zero_iff.mp h0).trans
          (List.length_eq_zero_iff.mp (hlen.trans h0)).symm) hne
      · exact h0
    refine ⟨coeffsBad (rhsVals stm) (lhsVals n P stm), ?_, fun γ hγ => ?_⟩
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact card_coeffsBad_le (by omega) (by omega)
    · have := evalUnivariate_ne hlen.symm hne hγ
      rw [combine_eq]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero, List.drop_zero]
      rw [hsum, dotProduct_powers _ _ _ le_rfl, dotProduct_powers _ _ _ hlen.le, ← ht]
      exact fun e => this (add_left_cancel e)
  | true =>
    have hne : target :: rhsVals stm
        ≠ (cubeSum n fun y => W0 y * evalMultilinearByEvals P y) :: lhsVals n P stm := fun e => by
      obtain ⟨e1, e2⟩ := List.cons.inj e
      exact hinv ⟨e1.symm, holdsW_of_vals_eq hn e2.symm⟩
    refine ⟨coeffsBad (target :: rhsVals stm)
      ((cubeSum n fun y => W0 y * evalMultilinearByEvals P y) :: lhsVals n P stm), ?_,
      fun γ hγ => ?_⟩
    · simp only [ite_true, Nat.add_sub_cancel]
      exact card_coeffsBad_le (by simp) (by simp [hlen])
    · have := evalUnivariate_ne (by simp [hlen]) hne hγ
      rw [combine_eq]
      simp only [ite_true]
      rw [hsum, dotProduct_powers_drop γ target _ _ le_rfl,
        dotProduct_powers_drop γ (cubeSum n fun y => W0 y * evalMultilinearByEvals P y) _ _
          hlen.le]
      intro e
      apply this
      linear_combination e

/-! ## The folding sumcheck -/

/-- The summand of a round: the weight times the polynomial. -/
def gW (n : ℕ) (W : List EF → EF) (P : List EF) : List EF → EF :=
  fun y => W (pad n y) * evalMultilinearByEvals P y

/-- The summand with its first `k` coordinates bound, last first, summed over the others: what
the folding sumcheck's rounds bind. -/
def gSum (n k : ℕ) (W : List EF → EF) (P : List EF) : List EF → EF :=
  fun z => cubeSum (n - k) fun y' => gW n W P (z.reverse ++ y')

theorem degLE_gSum {n : ℕ} {W : List EF → EF} (hW : Aff n W) (k : ℕ) (P : List EF) :
    DegLE 2 (gSum n k W P) := by
  intro pre suf
  refine exists_cubeSum_poly (n - k) (fun y' c => gW n W P ((pre ++ c :: suf).reverse ++ y'))
    fun y' => ?_
  obtain ⟨p, hp, he⟩ := (hW.degLE.mul (degLE_evalML P)) suf.reverse (pre.reverse ++ y')
  exact ⟨p, hp, fun c => by rw [he]; simp [gW]⟩

theorem cubeSum_reverse : ∀ (k : ℕ) (f : List EF → EF),
    cubeSum k (fun z => f z.reverse) = cubeSum k f
  | 0, _ => rfl
  | k + 1, f => by
    show cubeSum k (fun y => f (0 :: y).reverse) + cubeSum k (fun y => f (1 :: y).reverse) = _
    simp only [List.reverse_cons]
    rw [cubeSum_reverse k fun y => f (y ++ [0]), cubeSum_reverse k fun y => f (y ++ [1]),
      cubeSum_snoc, cubeSum_add]

theorem gSum_start {n k : ℕ} (hk : k ≤ n) (W : List EF → EF) (P : List EF) :
    cubeSum k (fun z => gSum n k W P (z ++ []))
      = cubeSum n fun y => W y * evalMultilinearByEvals P y := by
  have h1 : cubeSum k (fun z => gSum n k W P (z ++ []))
      = cubeSum k fun z => cubeSum (n - k) fun y' => gW n W P (z ++ y') := by
    simp only [List.append_nil]
    exact cubeSum_reverse k fun z => cubeSum (n - k) fun y' => gW n W P (z ++ y')
  rw [h1, ← cubeSum_append, Nat.add_sub_cancel' hk]
  refine cubeSum_congr fun y _ hy => ?_
  rw [gW, pad_of_length hy]

theorem gSum_end {n k : ℕ} (hk : k ≤ n) (W : List EF → EF) (P : List EF) {cs : List EF}
    (hcs : cs.length = k) :
    gSum n k W P (cs.reverse ++ [])
      = cubeSum (n - k) fun y' => W (cs ++ y') * evalMultilinearByEvals P (cs ++ y') := by
  rw [gSum, List.append_nil, List.reverse_reverse]
  refine cubeSum_congr fun y' _ hy => ?_
  rw [gW, pad_of_length (by rw [List.length_append]; omega)]

/-- **The folding sumcheck.** If the claim is not the sum of the weight times a polynomial and
no challenge is bad for it, the last claim is not the sum, over the coordinates left, of the
weight times the polynomial, both bound at the challenges. -/
theorem fold_claim {n k : ℕ} {W : List EF → EF} {P : List EF} (hW : Aff n W) (hk : k ≤ n)
    {target value : EF} {rounds : List (List EF × EF)}
    (hne : target ≠ cubeSum n fun y => W y * evalMultilinearByEvals P y)
    (hkept : SumcheckKept 2 (gSum n k W P) k rounds) (hl : rounds.length = k)
    (hclaim : sumcheckClaim target rounds = some value) :
    value ≠ cubeSum (n - k) fun y' =>
      W (rounds.map (·.2) ++ y') * evalMultilinearByEvals P (rounds.map (·.2) ++ y') := by
  have h := sumcheck_sound (degLE_gSum hW k P) rounds [] target value
    (by rw [hl, gSum_start hk]; exact hne) hclaim (sumcheckKept_done hkept hl)
  rwa [sumcheckPoint, gSum_end hk W P (by rw [List.length_map]; exact hl)] at h

/-! ## The weights of all rounds -/

/-- **The weights the verifier's last loop adds up**: each round's, at the point without the
coordinates the rounds before it folded. -/
def wsum (fa : ℕ → ℕ) : ℕ → List EF → List (List EF × List SparseStatement) → EF
  | _, _, [] => 0
  | r, ch, x :: rest =>
    roundWeights (if r > 0 then ch.drop (fa (r - 1)) else ch) x.1 x.2
      + wsum fa (r + 1) (if r > 0 then ch.drop (fa (r - 1)) else ch) rest

/-- The coordinates dropped before the round `j` rounds after the round `r`. -/
def cum (fa : ℕ → ℕ) : ℕ → ℕ → ℕ
  | r, 0 => if r > 0 then fa (r - 1) else 0
  | r, j + 1 => (if r > 0 then fa (r - 1) else 0) + cum fa (r + 1) j

theorem cum_succ (fa : ℕ → ℕ) : ∀ (j r : ℕ), cum fa r (j + 1) = cum fa r j + fa (r + j)
  | 0, r => by simp [cum]
  | j + 1, r => by
    rw [cum, cum_succ fa j (r + 1), cum]
    rw [show r + 1 + j = r + (j + 1) by omega]
    omega

theorem wsum_snoc (fa : ℕ → ℕ) (x : List EF × List SparseStatement) :
    ∀ (rcs : List (List EF × List SparseStatement)) (r : ℕ) (ch : List EF),
      wsum fa r ch (rcs ++ [x])
        = wsum fa r ch rcs + roundWeights (ch.drop (cum fa r rcs.length)) x.1 x.2
  | [], r, ch => by
    simp only [List.nil_append, wsum, List.length_nil, cum]
    split <;> simp
  | y :: rcs, r, ch => by
    simp only [List.cons_append, wsum, List.length_cons, cum]
    rw [wsum_snoc fa x rcs (r + 1)]
    split
    · rw [List.drop_drop, add_assoc]
    · simp [add_assoc]

end ZkLeanVM.Whir
