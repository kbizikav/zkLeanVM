module

public import LeanVM.Stacked
public import LeanVM.Layout

@[expose] public section

/-!
# The weights of the opening's statements

The opening's verifier gives each value of a statement a weight, a function of the folding point
(`roundWeights`, `weightAt`). What the opening is to establish of the committed polynomial is, in
these weights, a sum over the cube: the weight times the polynomial (`Statement.HoldsW`). This is
what the statement says of the stacked polynomial (`Statement.Holds`): the selector's weight picks
a block (`cubeSum_eqAtIndex`), `eq` at the statement's point evaluates it there, and `nextMle`
evaluates the block moved up by one row (`cubeSum_nextMle`): `holdsW_iff`.
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier

/-! ## Sums over the cube -/

theorem cubeSum_append (m k : ℕ) (f : List EF → EF) :
    cubeSum (m + k) f = cubeSum m fun a => cubeSum k fun b => f (a ++ b) := by
  induction m generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.add_right_comm]
    simp only [cubeSum, ih, List.cons_append]

theorem cubeSum_comm (m k : ℕ) (f : List EF → List EF → EF) :
    (cubeSum m fun a => cubeSum k fun b => f a b) = cubeSum k fun b => cubeSum m fun a => f a b := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [cubeSum, ih, cubeSum_add]

/-- A sum over the cube, by the first coordinate. -/
theorem cubeSum_succ_congr {k : ℕ} {f g0 g1 : List EF → EF}
    (h0 : ∀ y, IsBool y → y.length = k → f (0 :: y) = g0 y)
    (h1 : ∀ y, IsBool y → y.length = k → f (1 :: y) = g1 y) :
    cubeSum (k + 1) f = cubeSum k g0 + cubeSum k g1 := by
  rw [cubeSum, cubeSum_congr h0, cubeSum_congr h1]

/-- A table of `2^(k+1)` cells is two halves. -/
theorem exists_halves {T : List EF} {k : ℕ} (h : T.length = 2 ^ (k + 1)) :
    ∃ lo hi, T = lo ++ hi ∧ lo.length = 2 ^ k ∧ hi.length = 2 ^ k := by
  have h2 : T.length = 2 * 2 ^ k := by rw [h, pow_succ, mul_comm]
  exact ⟨T.take (2 ^ k), T.drop (2 ^ k), (List.take_append_drop _ _).symm,
    by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩

theorem evalML_append_zero {y lo hi : List EF} (hlo : lo.length = 2 ^ y.length)
    (hhi : hi.length = 2 ^ y.length) :
    evalMultilinearByEvals (lo ++ hi) (0 :: y) = evalMultilinearByEvals lo y := by
  rw [evalML_append 0 y lo hi hlo hhi]; ring

theorem evalML_append_one {y lo hi : List EF} (hlo : lo.length = 2 ^ y.length)
    (hhi : hi.length = 2 ^ y.length) :
    evalMultilinearByEvals (lo ++ hi) (1 :: y) = evalMultilinearByEvals hi y := by
  rw [evalML_append 1 y lo hi hlo hhi]; ring

/-! ## The selector's weight picks a cell -/

theorem eqAtIndex_cons (c : EF) (a : List EF) (sel m : ℕ) :
    eqAtIndex (c :: a) sel (m + 1)
      = (if (sel >>> m) % 2 = 1 then c else 1 - c) * eqAtIndex a sel m := by
  simp only [eqAtIndex, prod_eq, List.range_succ_eq_map, List.map_cons, List.prod_cons,
    List.map_map]
  congr 1
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ]
  rw [show m + 1 - 1 - (j + 1) = m - 1 - j by omega]

/-- The weight reads the index's last `m` bits. -/
theorem eqAtIndex_sub (a : List EF) {sel m : ℕ} (h : 2 ^ m ≤ sel) :
    eqAtIndex a sel m = eqAtIndex a (sel - 2 ^ m) m := by
  simp only [eqAtIndex]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have hj := List.mem_range.mp hj
  have := shiftRight_block_low (h := m) (s := m - 1 - j) (by omega) 1 (sel - 2 ^ m)
  rw [show 1 * 2 ^ m + (sel - 2 ^ m) = sel by omega] at this
  simp only [this]

/-- The weight reads the point's first `m` coordinates. -/
theorem eqAtIndex_append (a b : List EF) (sel : ℕ) :
    eqAtIndex (a ++ b) sel a.length = eqAtIndex a sel a.length := by
  simp only [eqAtIndex]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have hj := List.mem_range.mp hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- **The selector's weight picks a cell**: summed over the cube against a table's extension,
it is the table's cell at the index. -/
theorem cubeSum_eqAtIndex : ∀ (m : ℕ) (R : List EF) (sel : ℕ), R.length = 2 ^ m → sel < 2 ^ m →
    cubeSum m (fun a => eqAtIndex a sel m * evalMultilinearByEvals R a) = R.getD sel 0
  | 0, R, sel, hR, hsel => by
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hR)
    obtain rfl : sel = 0 := by simpa using hsel
    simp [cubeSum, eqAtIndex, prod_eq, evalML_nil]
  | m + 1, R, sel, hR, hsel => by
    obtain ⟨lo, hi, rfl, hlo, hhi⟩ := exists_halves hR
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    refine (cubeSum_succ_congr
      (g0 := fun a => (if (sel >>> m) % 2 = 1 then 0 else 1)
        * (eqAtIndex a sel m * evalMultilinearByEvals lo a))
      (g1 := fun a => (if (sel >>> m) % 2 = 1 then 1 else 0)
        * (eqAtIndex a sel m * evalMultilinearByEvals hi a))
      (fun a _ ha => ?_) (fun a _ ha => ?_)).trans ?_
    · rw [eqAtIndex_cons, evalML_append_zero (by rw [ha]; exact hlo) (by rw [ha]; exact hhi)]
      split <;> ring
    · rw [eqAtIndex_cons, evalML_append_one (by rw [ha]; exact hlo) (by rw [ha]; exact hhi)]
      split <;> ring
    rw [cubeSum_mul_left, cubeSum_mul_left, Nat.shiftRight_eq_div_pow]
    by_cases hlt : sel < 2 ^ m
    · rw [Nat.div_eq_of_lt hlt, cubeSum_eqAtIndex m lo sel hlo hlt,
        List.getD_append _ _ _ _ (by rw [hlo]; exact hlt)]
      simp
    · have hd : sel / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hf : (fun a => eqAtIndex a sel m * evalMultilinearByEvals hi a)
          = fun a => eqAtIndex a (sel - 2 ^ m) m * evalMultilinearByEvals hi a := by
        funext a; rw [eqAtIndex_sub a (by omega)]
      rw [hd, hf, cubeSum_eqAtIndex m hi (sel - 2 ^ m) hhi (by omega),
        List.getD_append_right _ _ _ _ (by rw [hlo]; omega), hlo]
      simp

/-! ## The next row's weight -/

/-- A step of `nextMle`'s loop. -/
def nextStep (acc xy : EF × EF) : EF × EF :=
  (xy.1 * (1 - xy.2) * acc.1 + acc.2 * (1 - xy.1) * xy.2,
    acc.2 * (xy.1 * xy.2 + (1 - xy.1) * (1 - xy.2)))

/-- "`x` is all ones and `y` all zeros", extended. -/
def nxA : List EF → List EF → EF
  | x1 :: x, y1 :: y => x1 * (1 - y1) * nxA x y
  | _, _ => 1

/-- "`y` is the index after `x`", extended; no index is after the last. -/
def nxS : List EF → List EF → EF
  | x1 :: x, y1 :: y => (1 - x1) * y1 * nxA x y + (x1 * y1 + (1 - x1) * (1 - y1)) * nxS x y
  | _, _ => 0

theorem foldl_nextStep : ∀ (x y : List EF) (s e : EF),
    ((List.zip x y).foldl nextStep (s, e)).1 = s * nxA x y + e * nxS x y
  | [], _, s, e => by simp [nxA, nxS]
  | _ :: _, [], s, e => by simp [nxA, nxS]
  | x1 :: x, y1 :: y, s, e => by
    rw [List.zip_cons_cons, List.foldl_cons, nextStep, foldl_nextStep x y, nxA, nxS]
    ring

theorem nextMle_eq (x y : List EF) : nextMle x y = nxS x y + x.prod * y.prod := by
  have h : nextMle x y = ((List.zip x y).foldl nextStep (0, 1)).1 + prod (x ++ y) := rfl
  rw [h, foldl_nextStep, prod_eq, List.prod_append]
  ring

theorem cubeSum_nxA : ∀ (x T : List EF), T.length = 2 ^ x.length →
    cubeSum x.length (fun y => nxA x y * evalMultilinearByEvals T y) = x.prod * T.headD 0
  | [], T, _ => by simp [cubeSum, nxA, evalML_nil]
  | x1 :: x, T, hT => by
    obtain ⟨lo, hi, rfl, hlo, hhi⟩ := exists_halves hT
    have hpos := Nat.two_pow_pos x.length
    obtain ⟨l0, lo', rfl⟩ := List.exists_cons_of_ne_nil (l := lo)
      (by rintro rfl; rw [List.length_nil] at hlo; omega)
    rw [List.length_cons]
    refine (cubeSum_succ_congr
      (g0 := fun y => x1 * (nxA x y * evalMultilinearByEvals (l0 :: lo') y)) (g1 := fun _ => 0)
      (fun y _ hy => ?_) (fun y _ hy => ?_)).trans ?_
    · rw [nxA, evalML_append_zero (by rw [hy]; exact hlo) (by rw [hy]; exact hhi)]
      ring
    · rw [nxA]
      ring
    rw [cubeSum_mul_left, cubeSum_nxA x _ hlo, cubeSum_zero, List.prod_cons]
    simp only [List.cons_append, List.headD_cons]
    ring

/-- "`y` is all ones", against a table's extension: the table's last cell. -/
theorem cubeSum_prod : ∀ (k : ℕ) (T : List EF), T.length = 2 ^ k →
    cubeSum k (fun y => y.prod * evalMultilinearByEvals T y) = T.getD (T.length - 1) 0
  | 0, T, hT => by
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hT)
    simp [cubeSum, evalML_nil]
  | k + 1, T, hT => by
    obtain ⟨lo, hi, rfl, hlo, hhi⟩ := exists_halves hT
    have hpos := Nat.two_pow_pos k
    refine (cubeSum_succ_congr (g0 := fun _ => 0)
      (g1 := fun y => y.prod * evalMultilinearByEvals hi y)
      (fun y _ hy => ?_) (fun y _ hy => ?_)).trans ?_
    · rw [List.prod_cons]
      ring
    · rw [List.prod_cons, evalML_append_one (by rw [hy]; exact hlo) (by rw [hy]; exact hhi)]
      ring
    rw [cubeSum_zero, cubeSum_prod k hi hhi, zero_add,
      List.getD_append_right _ _ _ _ (by rw [List.length_append]; omega), List.length_append]
    congr 1
    omega

/-- A table moved up by one cell, `c` coming last, evaluated at `x`. -/
theorem evalML_tail : ∀ (x B : List EF) (c : EF), B.length = 2 ^ x.length →
    evalMultilinearByEvals (B.tail ++ [c]) x
      = cubeSum x.length (fun y => nxS x y * evalMultilinearByEvals B y) + x.prod * c
  | [], B, c, hB => by
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hB)
    simp [cubeSum, nxS, evalML_nil]
  | x1 :: x, B, c, hB => by
    obtain ⟨lo, hi, rfl, hlo, hhi⟩ := exists_halves hB
    have hpos : 0 < 2 ^ x.length := Nat.two_pow_pos _
    obtain ⟨l0, lo', rfl⟩ := List.exists_cons_of_ne_nil (l := lo) (by rintro rfl; simp at hlo; omega)
    obtain ⟨h0, hi', rfl⟩ := List.exists_cons_of_ne_nil (l := hi) (by rintro rfl; simp at hhi; omega)
    have e : ((l0 :: lo') ++ (h0 :: hi')).tail ++ [c]
        = ((l0 :: lo').tail ++ [h0]) ++ ((h0 :: hi').tail ++ [c]) := by simp
    have hlo' : ((l0 :: lo').tail ++ [h0]).length = 2 ^ x.length := by
      simp only [List.tail_cons, List.length_append, List.length_singleton]
      simpa using hlo
    have hhi' : ((h0 :: hi').tail ++ [c]).length = 2 ^ x.length := by
      simp only [List.tail_cons, List.length_append, List.length_singleton]
      simpa using hhi
    rw [e, evalML_append x1 x _ _ hlo' hhi', evalML_tail x _ h0 hlo, evalML_tail x _ c hhi,
      List.length_cons]
    refine Eq.symm ((congrArg (· + _) (cubeSum_succ_congr
      (g0 := fun y => (1 - x1) * (nxS x y * evalMultilinearByEvals (l0 :: lo') y))
      (g1 := fun y => (1 - x1) * (nxA x y * evalMultilinearByEvals (h0 :: hi') y)
          + x1 * (nxS x y * evalMultilinearByEvals (h0 :: hi') y))
      (fun y _ hy => ?_) (fun y _ hy => ?_))).trans ?_)
    · rw [nxS, evalML_append_zero (by rw [hy]; exact hlo) (by rw [hy]; exact hhi)]
      ring
    · rw [nxS, evalML_append_one (by rw [hy]; exact hlo) (by rw [hy]; exact hhi)]
      ring
    rw [cubeSum_mul_left, cubeSum_add, cubeSum_mul_left, cubeSum_mul_left, cubeSum_nxA x _ hhi,
      List.prod_cons]
    simp only [List.headD_cons]
    ring

/-- **The next row's weight evaluates the table moved up by one row**, the last row kept. -/
theorem cubeSum_nextMle (x B : List EF) (hB : B.length = 2 ^ x.length) :
    cubeSum x.length (fun y => nextMle x y * evalMultilinearByEvals B y)
      = evalMultilinearByEvals (B.tail ++ [B.getD (B.length - 1) 0]) x := by
  have hf : (fun y => nextMle x y * evalMultilinearByEvals B y)
      = fun y => nxS x y * evalMultilinearByEvals B y
        + x.prod * (y.prod * evalMultilinearByEvals B y) := by
    funext y; rw [nextMle_eq]; ring
  rw [hf, cubeSum_add, cubeSum_mul_left, cubeSum_prod _ B hB, evalML_tail x B _ hB]

/-! ## A statement in the verifier's weights -/

/-- **The weight the verifier gives a value of a statement**, at a point: the selector's weight
on the first coordinates, times `eq` at the statement's point, or the next row's weight, on the
last (`roundWeights`). -/
def weightAt (s : SparseStatement) (sel : ℕ) (challenges : List EF) : EF :=
  eqAtIndex challenges sel (s.totalNumVariables - s.point.length) *
    if s.isNext then nextMle s.point (challenges.drop (challenges.length - s.point.length))
    else eqPoly s.point (challenges.drop (challenges.length - s.point.length))

/-- The verifier's weights are those of the statements' values. -/
theorem roundWeights_eq (challenges coefficients : List EF) (statements : List SparseStatement) :
    roundWeights challenges coefficients statements
      = dotProduct (statements.flatMap fun s => s.values.map fun v => weightAt s v.1 challenges)
          coefficients := rfl

/-- **What a statement says of a polynomial, in the verifier's weights**: each value is the sum
over the cube of the value's weight times the polynomial. -/
def _root_.LeanVMStatement.Verifier.Statement.HoldsW (P : List EF) (s : SparseStatement) : Prop :=
  ∀ v ∈ s.values, v.2 = cubeSum s.totalNumVariables fun y =>
    weightAt s v.1 y * evalMultilinearByEvals P y

theorem take_drop_eq_blockAt {P : List EF} {k sel : ℕ} (h : (sel + 1) * 2 ^ k ≤ P.length) :
    (P.drop (sel * 2 ^ k)).take (2 ^ k) = blockAt P k sel := by
  have h' : sel * 2 ^ k + 2 ^ k ≤ P.length := by rw [Nat.add_mul, one_mul] at h; exact h
  apply List.ext_getElem
  · rw [length_blockAt, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    rw [length_blockAt] at h2
    simp only [blockAt, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

theorem tail_blockAt (P : List EF) (k sel : ℕ) :
    (blockAt P k sel).tail ++ [(blockAt P k sel).getD ((blockAt P k sel).length - 1) 0]
      = nextBlock P k sel := by
  have hpos := Nat.two_pow_pos k
  apply List.ext_getElem
  · rw [length_nextBlock, List.length_append, List.length_tail, length_blockAt,
      List.length_singleton]
    omega
  · intro i h1 h2
    rw [length_nextBlock] at h2
    by_cases hi : i < 2 ^ k - 1
    · rw [List.getElem_append_left (by rw [List.length_tail, length_blockAt]; exact hi),
        List.getElem_tail]
      simp only [blockAt, nextBlock, List.getElem_map, List.getElem_range]
      rw [min_eq_left (by omega)]
    · have hi' : i = 2 ^ k - 1 := by omega
      subst hi'
      rw [List.getElem_append_right (by rw [List.length_tail, length_blockAt])]
      simp only [List.getElem_singleton]
      rw [length_blockAt]
      simp [blockAt, nextBlock, List.getD_eq_getElem?_getD]

/-- **A value's weight, summed over the cube against the polynomial, evaluates a block** at the
statement's point: the block the value selects, or that block moved up by one row. -/
theorem cubeSum_weightAt {P : List EF} {s : SparseStatement}
    (hP : P.length = 2 ^ s.totalNumVariables) (hk : s.point.length ≤ s.totalNumVariables)
    {sel : ℕ} (hsel : sel < 2 ^ (s.totalNumVariables - s.point.length)) :
    cubeSum s.totalNumVariables (fun y => weightAt s sel y * evalMultilinearByEvals P y)
      = evalMultilinearByEvals (if s.isNext then nextBlock P s.point.length sel
          else blockAt P s.point.length sel) s.point := by
  obtain ⟨m, hm⟩ : ∃ m, s.totalNumVariables = m + s.point.length :=
    ⟨_, (Nat.sub_add_cancel hk).symm⟩
  have hmk : s.totalNumVariables - s.point.length = m := by omega
  rw [hmk] at hsel
  have hle : (sel + 1) * 2 ^ s.point.length ≤ P.length := by
    rw [hP, hm, pow_add]
    exact Nat.mul_le_mul_right _ hsel
  -- the selector picks the block
  have h1 : cubeSum s.totalNumVariables (fun y => weightAt s sel y * evalMultilinearByEvals P y)
      = cubeSum s.point.length fun b =>
          (if s.isNext then nextMle s.point b else eqPoly s.point b)
            * evalMultilinearByEvals (blockAt P s.point.length sel) b := by
    rw [hm, cubeSum_append, cubeSum_comm]
    refine cubeSum_congr fun b _ hb => ?_
    have hc : (cubeSum m fun a => weightAt s sel (a ++ b) * evalMultilinearByEvals P (a ++ b))
        = cubeSum m fun a => (if s.isNext then nextMle s.point b else eqPoly s.point b)
          * (eqAtIndex a sel m * evalMultilinearByEvals ((List.range (2 ^ m)).map fun row =>
            evalMultilinearByEvals ((P.drop (row * 2 ^ b.length)).take (2 ^ b.length)) b) a) := by
      refine cubeSum_congr fun a _ ha => ?_
      have hd : (a ++ b).drop ((a ++ b).length - s.point.length) = b := by
        rw [List.length_append, hb, Nat.add_sub_cancel, List.drop_left]
      rw [weightAt, hd, hmk, ← ha, eqAtIndex_append,
        evalML_split a b P (by rw [hP, hm, ha, hb])]
      ring
    rw [hc, cubeSum_mul_left, cubeSum_eqAtIndex m _ sel (by simp) hsel]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hsel, Option.map_some, Option.getD_some]
    rw [hb, take_drop_eq_blockAt hle]
  rw [h1]
  split
  · rw [cubeSum_nextMle _ _ (length_blockAt _ _ _), tail_blockAt]
  · exact (evalML_eq_cubeSum _ _).symm

/-- **The verifier's weights mean what the statement says of the stacked polynomial.** -/
theorem holdsW_iff {P : List EF} {s : SparseStatement} (hP : P.length = 2 ^ s.totalNumVariables)
    (hk : s.point.length ≤ s.totalNumVariables)
    (hsel : ∀ v ∈ s.values, v.1 < 2 ^ (s.totalNumVariables - s.point.length)) :
    s.HoldsW P ↔ s.Holds P := by
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  rw [cubeSum_weightAt hP hk (hsel v hv)]

end LeanVM
