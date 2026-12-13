module

public import ZkGuest.Chain
public import ZkGuest.Dot
public import ZkLeanVM.Vm.PoseidonSym

@[expose] public section

/-!
# The tables' constraints, evaluated

`evaluate_air_constraints_table_*` (written by the compiler from the tables' constraints,
compilation.rs): the constraints of a table at the values of its columns, summed by the powers
of a challenge. What they say is the statement's `Table.constraints`, as the statement's
verifier sums it.

The first two are small enough to be written out and compared as polynomials. The Poseidon
table's is not: two full rounds are of degree 9 in sixteen values, and the code's MDS product
is a transform whose constants agree with the matrix only in the field. It is followed round by
round instead, each state of the statement's being cells of the frame: a cube is a cube
(`cube_of`), a value of the MDS product is a sum of the cubes by coefficients of the base field
that the kernel computes (`lin`, `mds_of`), and a partial round on the sparse factors is a
product with a row of constants and fifteen sums (`spStep_of`).
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (m : Memory)

namespace Air

/-- **What an evaluator says**: of the columns' values at `evals` (a row's, then the shifted
ones'), the powers at `alphas` and the bus's weights at `betas`, the value at `out` is the
statement's sum of the table's constraints. -/
def Eval (t : Table) (K : ℕ) (m : Memory) (evals alphas betas out : F) : Prop :=
  ef m out = Verifier.dotProduct (efs m alphas t.nConstraints)
    (t.constraints ((efs m evals (t.nColumns + t.nShift)).take t.nColumns)
      ((efs m evals (t.nColumns + t.nShift)).drop t.nColumns) (efs m betas K))

/-- An evaluator's frame: the three at its cells from the second, the value at its fifth. -/
def Spec (t : Table) (K : ℕ) (m : Memory) (fp : F) : Prop :=
  Eval t K m (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5))

theorem Spec.eval {t : Table} {K : ℕ} {m : Memory} {fp : F} (h : Spec t K m fp) :
    Eval t K m (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5)) := h

/-- The tables, by their number. -/
def table : ℕ → Table
  | 0 => executionTable
  | 1 => extensionTable
  | _ => poseidonTable

theorem const_half : const ((P + 1) / 2) = EF.ofBase (natToF 1065353217) := rfl

/-- A product of two rows of the memory, as the statement's. -/
theorem dot_at {n : ℕ} (hn : 0 < n) {a b a' b' res : F} (ca cb : ℕ)
    (ha : a' = a + natToF ca) (hb : b' = b + natToF cb)
    (h : ef m res = extVal m .dotProduct false a' b' 0 n) :
    ef m res = Verifier.dotProduct ((List.range n).map fun j => ef m (a + natToF (ca + 5 * j)))
      ((List.range n).map fun j => ef m (b + natToF (cb + 5 * j))) := by
  subst ha hb
  rw [dotSum_of m hn h, dotSum, Verifier.dotProduct, Verifier.sum, List.zipWith_map,
    List.zipWith_self, ← List.sum_eq_foldl]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [ExtensionOp.term, extA, zero_add, natToF_add, add_assoc, Bool.false_eq_true,
    ↓reduceIte]

/-- A product of a row of constants and a row of the memory, as the statement's. -/
theorem dotb_at {n : ℕ} (hn : 0 < n) {b b' res : F} (ca cb : ℕ) {fp : F}
    (hb : b' = b + natToF cb)
    (h : ef m res = extVal m .dotProduct true (fp + natToF ca) b' 0 n) (cs : List ℕ)
    (hc : ∀ j < n, cell m (fp + natToF (ca + j)) = natToF (cs.getD j 0)) :
    ef m res = Verifier.dotProduct ((List.range n).map fun j => ef m (b + natToF (cb + 5 * j)))
      ((List.range n).map fun j => const (cs.getD j 0)) := by
  subst hb
  rw [dotSum_of m hn h, dotSum, Verifier.dotProduct, Verifier.sum, List.zipWith_map,
    List.zipWith_self, ← List.sum_eq_foldl]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  simp only [ExtensionOp.term, extA, zero_add, natToF_add, add_assoc, ↓reduceIte, const,
    ← hc j (List.mem_range.mp hj), mul_comm]

/-! ## The Poseidon table's rounds -/

open ZkStatement.Verifier.PoseidonAir ZkLeanVM.Vm Finset

theorem cube_of {a t b p : EF} {c : ℕ} (ha : a = EF.ofBase (natToF c) + p) (ht : t = a * a)
    (hb : b = t * a) : b = cube (p + const c) := by
  rw [hb, ht, ha, cube, const, add_comm]

/-- A sum of sixteen values by coefficients of the base field. -/
def lin (B : List EF) (a : List F) : EF := ∑ j ∈ range 16, EF.ofBase (a.getD j 0) * B.getD j 0

def unitF (j : ℕ) : List F := (List.range 16).map fun u => if u = j then 1 else 0

def addF (a b : List F) : List F := (List.range 16).map fun u => a.getD u 0 + b.getD u 0

def subF (a b : List F) : List F := (List.range 16).map fun u => a.getD u 0 - b.getD u 0

def smulF (c : F) (a : List F) : List F := (List.range 16).map fun u => c * a.getD u 0

theorem lin_var (B : List EF) {j : ℕ} (hj : j < 16) {u : List F} (hu : u = unitF j) :
    B.getD j 0 = lin B u := by
  subst hu
  rw [lin, sum_eq_single j]
  · simp only [unitF, getD_map_range' _ _ hj, ↓reduceIte]
    rw [show EF.ofBase 1 = (1 : EF) from rfl, one_mul]
  · intro u hu hne
    simp only [unitF, getD_map_range' _ _ (mem_range.mp hu), hne, ↓reduceIte]
    rw [show EF.ofBase 0 = (0 : EF) from rfl, zero_mul]
  · exact fun h => absurd (mem_range.mpr hj) h

theorem lin_add {B : List EF} {x y z : EF} {a b c : List F} (hy : y = lin B a)
    (hz : z = lin B b) (h : c = addF a b) (d : x = y + z) : x = lin B c := by
  rw [d, hy, hz, h, lin, lin, lin, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [addF, getD_map_range' _ _ (mem_range.mp hj), ofBase_add, add_mul]

theorem lin_sub {B : List EF} {x y z : EF} {a b c : List F} (hy : y = lin B a)
    (hz : z = lin B b) (h : c = subF a b) (d : x = y - z) : x = lin B c := by
  rw [d, hy, hz, h, lin, lin, lin, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [subF, getD_map_range' _ _ (mem_range.mp hj), ofBase_sub, sub_mul]

theorem lin_smul {B : List EF} {x y : EF} {k : ℕ} {a c : List F} (hy : y = lin B a)
    (h : c = smulF (natToF k) a) (d : x = EF.ofBase (natToF k) * y) : x = lin B c := by
  rw [d, hy, h, lin, lin, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [smulF, getD_map_range' _ _ (mem_range.mp hj), ofBase_mul, mul_assoc]

/-- A row of the MDS matrix. -/
def mrowF (i : ℕ) : List F :=
  (List.range 16).map fun j => natToF (Poseidon.mdsColumn[(i + 16 - j) % 16]!)

/-- Sixteen cases, given one by one (the frame's facts are too many to go through by cases
there). -/
theorem all16 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) : ∀ i < 16, P i := by
  intro i hi
  interval_cases i <;> assumption

theorem all15 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) : ∀ i < 15, P i := by
  intro i hi
  interval_cases i <;> assumption

theorem ext16 {a b : List EF} (ha : a.length = 16) (hb : b.length = 16)
    (h : ∀ i < 16, a.getD i 0 = b.getD i 0) : a = b := by
  refine List.ext_getElem (ha.trans hb.symm) fun i h1 h2 => ?_
  have := h i (ha ▸ h1)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- Sixteen values that are the rows' sums are the MDS product. -/
theorem mds_of (B q : List EF) (rows : List (List F)) (hrows : rows = (List.range 16).map mrowF)
    (hl : q.length = 16) (hq : ∀ i < 16, q.getD i 0 = lin B (rows.getD i [])) : mds B = q := by
  refine ext16 (by simp [mds]) hl fun i hi => ?_
  rw [hq i hi, hrows, getD_map_range' _ _ hi, mds, getD_map_range' _ _ hi, sum_eq,
    sum_map_range, lin]
  refine sum_congr rfl fun j hj => ?_
  rw [mrowF, getD_map_range' _ _ (mem_range.mp hj), const]

/-- A full round: the cubes, then their MDS product. -/
theorem full_of (p b q : List EF) (r : ℕ) (rcs : List ℕ)
    (hrc : (List.range 16).map (fun i => Poseidon.roundConstants[16 * r + i]!) = rcs)
    (hl : b.length = 16)
    (hb : ∀ i < 16, b.getD i 0 = cube (p.getD i 0 + const (rcs.getD i 0)))
    (hm : mds b = q) : fullRound p r = q := by
  subst hrc
  rw [fullRound, ← hm]
  congr 1
  refine ext16 (by rw [List.length_map, List.length_range]) hl fun i hi => ?_
  rw [hb i hi, getD_map_range' _ _ hi, getD_map_range' _ _ hi]

/-- The state the partial rounds start from. -/
theorem spInit_of (s a b : List EF)
    (ha : List.zipWith (· + ·) s (row sparseFirstRoundConstants) = a) (hl : b.length = 16)
    (hb : ∀ i < 16, b.getD i 0 = Verifier.dotProduct a (row (sparseMI.getD i []))) :
    Pos.spInit s = b := by
  refine ext16 (by simp [Pos.spInit, Pos.sparseMI_lengths.1]) hl fun i hi => ?_
  rw [Pos.spInit, ha, getD_map_of_lt _ _ _ [] (Pos.sparseMI_lengths.1 ▸ hi), hb i hi]

/-- A sum with a row of constants, value by value. -/
theorem zip_add_of (s a : List EF) (cs : List ℕ) (hs : s.length = 16) (hc : cs.length = 16)
    (hl : a.length = 16)
    (h : ∀ j < 16, a.getD j 0 = EF.ofBase (natToF (cs.getD j 0)) + s.getD j 0) :
    List.zipWith (· + ·) s (row cs) = a := by
  refine ext16 (by simp [row, hs, hc]) hl fun i hi => ?_
  rw [h i hi, zipWith_getD _ _ (hs ▸ hi) (by rw [row_length, hc]; exact hi), row_getD,
    ← const_eq, const, add_comm]

/-- A partial round's cube with its constant. -/
theorem first_of (f : List EF) {r c : ℕ} (hr : r < 19) {x fst : EF}
    (hc : sparseScalarRoundConstants.getD r 0 = c) (hx : f.getD (58 + r) 0 = x)
    (d : fst = EF.ofBase (natToF c) + x) : Pos.first f r = fst := by
  have : Pos.first f r = f.getD (58 + r) 0 + const (sparseScalarRoundConstants.getD r 0) := by
    simp only [Pos.first, hr, ↓reduceIte]
  rw [this, hc, hx, d, const, add_comm]

/-- A sum with a multiple by a constant. -/
theorem axpy_of {s s' w fst : EF} {v : ℕ} (dw : w = EF.ofBase (natToF v) * fst)
    (ds : s' = s + w) : s' = s + fst * const v := by
  rw [ds, dw, const, mul_comm]

theorem axpy_of' {s s' w fst : EF} {v : ℕ} (dw : w = EF.ofBase (natToF v) * fst)
    (ds : s' = w + s) : s' = s + fst * const v := axpy_of dw (ds.trans (add_comm _ _))

/-- A partial round on the sparse factors: a product with a row, and fifteen sums. -/
theorem spStep_of (f s s' : List EF) (r : ℕ) (fst : EF) (hf : Pos.first f r = fst)
    (hs : s.length = 16) (hl : s'.length = 16) (hv : (sparseV.getD r []).length = 16)
    (h0 : s'.getD 0 0
      = Verifier.dotProduct (fst :: s.drop 1) (row (sparseFirstRow.getD r [])))
    (hi : ∀ i < 15, s'.getD (i + 1) 0
      = s.getD (i + 1) 0 + fst * const ((sparseV.getD r []).getD i 0)) :
    Pos.spStep f r s = s' := by
  rw [Pos.spStep, hf]
  have len : (Verifier.dotProduct (fst :: s.drop 1) (row (sparseFirstRow.getD r [])) ::
      List.zipWith (fun x vi => x + fst * vi) (s.drop 1) (row (sparseV.getD r []))).length
      = 16 := by
    rw [List.length_cons, List.length_zipWith, List.length_drop, row_length, hs, hv]
    decide
  refine ext16 len hl fun i hi16 => ?_
  rcases i with _ | i
  · rw [List.getD_cons_zero, h0]
  · rw [List.getD_cons_succ, zipWith_getD _ _ (by simp [hs]; omega)
      (by rw [row_length, hv]; omega), getD_drop_one, row_getD, hi i (by omega), const_eq]

theorem of (t : Table) (K : ℕ) (m : Memory) {fp : F} (_ : ef m 32 = 1) (_ : ef m 8 = 0)
    (h : Spec t K m fp) : Spec t K m fp := h

end Air

/-! ## `evaluate_air_constraints`: the evaluator of a table, by the table's number -/

namespace Evaluate

variable {fp : F}

/-- The table's number at the second cell is one of the three; of the columns' values at the
third, the powers at the fourth and the bus's weights at the fifth, the value at the sixth is
the statement's sum of that table's constraints. -/
def Spec (m : Memory) (fp : F) : Prop :=
  ∃ k, k < 3 ∧ cell m (fp + 2) = natToF k
    ∧ Air.Eval (Air.table k) 16 m (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5))
      (cell m (fp + 6))

/-- The table's number is one the function has an evaluator for (the code asserts it in debug
builds only: here it is the caller's to show). -/
theorem index (_ : ef m 32 = 1) (_ : ef m 8 = 0) (k : ℕ) (hk : k < 3)
    (harg : cell m (fp + 2) = natToF k) (_ : cell m (fp + 8) = 6 * cell m (fp + 2)) :
    ∃ k, k < 3 ∧ cell m (fp + 2) = natToF k := ⟨k, hk, harg⟩

theorem of (_ : ef m 32 = 1) (_ : ef m 8 = 0) (k : ℕ) (_ : k < 3)
    (_ : cell m (fp + 2) = natToF k) (_ : cell m (fp + 8) = 6 * cell m (fp + 2)) (i : ℕ)
    (hi : i < 3) (ha : cell m (fp + 2) = natToF i)
    (h : Air.Eval (Air.table i) 16 m (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5))
      (cell m (fp + 6))) : Spec m fp := ⟨i, hi, ha, h⟩

end Evaluate

end ZkGuest
