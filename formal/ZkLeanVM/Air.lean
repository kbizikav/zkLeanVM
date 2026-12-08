module

public import ZkLeanVM.ZeroCheck
public import ZkLeanVM.Sumcheck
public import ZkLeanVM.Logup.Fractions
public import ZkStatement.Verifier.Execution

@[expose] public section

/-!
# The AIR's sumcheck

One sumcheck proves, for every table and every constraint, the sum over the table's rows of the
constraint against `eq(z, row)`, `z` the last coordinates of LogUp's point: batched by the powers
of a challenge `alpha`. The first two constraints of a table are no constraints but its
precompile bus's numerator and denominator, whose sums LogUp claimed; the sums of the others are
claimed zero.

If the checks pass, the column evaluations read at the sumcheck's point are the witness's, and
neither a sumcheck challenge nor `alpha` is bad, then each of these sums is what is claimed
(`air_sound`): the two LogUp claims are the extensions at `z` of the bus's columns, and every
constraint's extension vanishes at `z`. Then a constraint vanishes on every row, no coordinate of
`z` being bad (`constraint_rows`).
-/

namespace ZkLeanVM.Air

open ZkStatement ZkStatement.Verifier Polynomial ZkLeanVM.Logup

/-! ## The dot product -/

theorem dotProduct_nil_left (L : List EF) : Verifier.dotProduct [] L = 0 := by
  simp [Verifier.dotProduct, sum_eq]

theorem dotProduct_nil_right (a : List EF) : Verifier.dotProduct a [] = 0 := by
  simp [Verifier.dotProduct, sum_eq]

theorem dotProduct_cons (a x : EF) (as L : List EF) :
    Verifier.dotProduct (a :: as) (x :: L) = a * x + Verifier.dotProduct as L := by
  simp [Verifier.dotProduct, sum_eq]

theorem dotProduct_append : ∀ (u B v : List EF),
    Verifier.dotProduct B (u ++ v)
      = Verifier.dotProduct (B.take u.length) u + Verifier.dotProduct (B.drop u.length) v
  | [], B, v => by simp [dotProduct_nil_right]
  | x :: u, [], v => by simp [dotProduct_nil_left]
  | x :: u, b :: B, v => by
    simp only [List.cons_append, dotProduct_cons, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons, dotProduct_append u B v]
    ring

/-- The dot product from an offset, against a list's head. -/
theorem dotProduct_drop_cons (A : List EF) (o : ℕ) (x : EF) (L : List EF) :
    Verifier.dotProduct (A.drop o) (x :: L)
      = A.getD o 0 * x + Verifier.dotProduct (A.drop (o + 1)) L := by
  rcases Nat.lt_or_ge o A.length with h | h
  · rw [List.drop_eq_getElem_cons h, dotProduct_cons]
    simp [List.getD, h]
  · rw [List.drop_of_length_le h, List.drop_of_length_le (by omega)]
    simp [dotProduct_nil_left, List.getD, List.getElem?_eq_none h]

theorem dotProduct_drop_zeros (A : List EF) (L : List EF) : ∀ (m o : ℕ),
    Verifier.dotProduct (A.drop o) (List.replicate m 0 ++ L)
      = Verifier.dotProduct (A.drop (o + m)) L
  | 0, o => by simp
  | m + 1, o => by
    rw [List.replicate_succ, List.cons_append, dotProduct_drop_cons, mul_zero, zero_add,
      dotProduct_drop_zeros A L m (o + 1)]
    congr 2
    omega

/-- The dot product against a list of `m` values, by index. -/
theorem dotProduct_eq_sum_range : ∀ (a L : List EF) (m : ℕ), L.length = m →
    Verifier.dotProduct a L = ((List.range m).map fun k => a.getD k 0 * L.getD k 0).sum
  | _, [], m, h => by
    subst h
    simp [dotProduct_nil_right]
  | [], x :: L, m, h => by
    subst h
    simp [dotProduct_nil_left, List.getD]
  | b :: a, x :: L, m, h => by
    subst h
    rw [dotProduct_cons, dotProduct_eq_sum_range a L L.length rfl, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rfl

/-! ## What the claims and the witness say the sums are -/

variable {V : Type} [LinearValue V] (S : LinearSem V)

/-- What the claims say each sum is: per table, its precompile bus's numerator and denominator
as LogUp claimed them, then zeros. -/
def claimed (gamma : EF) (pns pds : List V) : List Table → ℕ → List EF
  | [], _ => []
  | t :: ts, idx =>
    ((if t.pushes then 1 else 0 - 1) * (pns[idx]?.map S.sem).getD 0)
      :: (gamma - (pds[idx]?.map S.sem).getD 0)
      :: (List.replicate (t.nConstraints - 2) 0 ++ claimed gamma pns pds ts (idx + 1))

/-- **`airInitialSum` is the claims against the powers.** -/
theorem sem_airInitialSum (claims : LogupClaims V) (gamma : EF) (A : List EF)
    (h2 : ∀ t ∈ tables, 2 ≤ t.nConstraints) :
    S.sem (airInitialSum claims gamma A)
      = Verifier.dotProduct A
          (claimed S gamma claims.precompileNums claims.precompileDens tables 0) := by
  unfold airInitialSum
  generalize tables = ts at h2 ⊢
  simp only [Id.run, bind, pure]
  suffices hgen : ∀ (ts : List Table) (s : V × ℕ × ℕ), (∀ t ∈ ts, 2 ≤ t.nConstraints) →
      S.sem (forIn (m := Id) ts s fun a b =>
        match claims.precompileNums[b.2.2]? with
        | some n =>
          match claims.precompileDens[b.2.2]? with
          | some d =>
            ForInStep.yield
              (LinearValue.addScaled
                  (LinearValue.addScaled
                    (LinearValue.addScaled b.1
                      (A.getD b.2.1 0 * if a.pushes = true then 1 else 0 - 1) n)
                    (A.getD (b.2.1 + 1) 0 * gamma) (LinearValue.const 1))
                  (0 - A.getD (b.2.1 + 1) 0) d,
                b.2.1 + a.nConstraints, b.2.2 + 1)
          | x =>
            ForInStep.yield
              (LinearValue.addScaled
                  (LinearValue.addScaled b.1
                    (A.getD b.2.1 0 * if a.pushes = true then 1 else 0 - 1) n)
                  (A.getD (b.2.1 + 1) 0 * gamma) (LinearValue.const 1),
                b.2.1 + a.nConstraints, b.2.2 + 1)
        | x =>
          match claims.precompileDens[b.2.2]? with
          | some d =>
            ForInStep.yield
              (LinearValue.addScaled
                  (LinearValue.addScaled b.1 (A.getD (b.2.1 + 1) 0 * gamma) (LinearValue.const 1))
                  (0 - A.getD (b.2.1 + 1) 0) d,
                b.2.1 + a.nConstraints, b.2.2 + 1)
          | x =>
            ForInStep.yield
              (LinearValue.addScaled b.1 (A.getD (b.2.1 + 1) 0 * gamma) (LinearValue.const 1),
                b.2.1 + a.nConstraints, b.2.2 + 1)).1
      = S.sem s.1 + Verifier.dotProduct (A.drop s.2.1)
          (claimed S gamma claims.precompileNums claims.precompileDens ts s.2.2) by
    refine (hgen ts (LinearValue.const 0, 0, 0) h2).trans ?_
    show S.sem (LinearValue.const 0) + Verifier.dotProduct (A.drop 0) _ = _
    rw [S.sem_const, List.drop_zero, zero_add]
  intro ts
  induction ts with
  | nil => intro s _; simp [claimed, dotProduct_nil_right, pure]
  | cons t ts ih =>
    intro s h2
    have ht := h2 t List.mem_cons_self
    have hrest : ∀ t' ∈ ts, 2 ≤ t'.nConstraints := fun t' h => h2 t' (List.mem_cons_of_mem _ h)
    have hn : s.2.1 + 1 + 1 + (t.nConstraints - 2) = s.2.1 + t.nConstraints := by omega
    rw [List.forIn_cons]
    cases hpn : claims.precompileNums[s.2.2]? <;> cases hpd : claims.precompileDens[s.2.2]? <;>
      simp only [bind, ih _ hrest, S.sem_addScaled, S.sem_const, claimed, hpn, hpd,
        Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        dotProduct_drop_cons, dotProduct_drop_zeros, hn] <;>
      ring

/-- The evaluations of a table's columns, and of its next-row columns, at a point. -/
def flatAt (w : TableWitness) (t : Table) (pt : List EF) : List EF :=
  (List.range t.nColumns).map fun i => evalMultilinearByEvals (w.cols i) pt

def nextAt (w : TableWitness) (t : Table) (pt : List EF) : List EF :=
  (List.range t.nShift).map fun i => evalMultilinearByEvals (w.next i) pt

variable (tw : String → TableWitness) (z betaEq A : List EF)

/-- **The summand** of the AIR's sumcheck, a function of the point: per table of height `h`, the
product of all but the last `h` coordinates, times `eq(z, ·)` and the batched constraints at the
last `h`, reversed. `ao` is the table's first power. -/
def summand : List (Table × ℕ) → ℕ → List EF → EF
  | [], _, _ => 0
  | x :: rest, ao, pt =>
    Verifier.prod (pt.take (pt.length - x.2))
        * (eqPoly (lastN z x.2) (pt.drop (pt.length - x.2)).reverse
          * Verifier.dotProduct ((A.drop ao).take x.1.nConstraints)
              (x.1.constraints (flatAt (tw x.1.name) x.1 (pt.drop (pt.length - x.2)).reverse)
                (nextAt (tw x.1.name) x.1 (pt.drop (pt.length - x.2)).reverse) betaEq))
      + summand rest (ao + x.1.nConstraints) pt

/-- **`airFinalValue` is the summand at the sumcheck's point**, the column evaluations read
being the witness's. -/
theorem airFinalValue_eq (wh : List (Table × ℕ)) (sc : List EF) :
    airFinalValue wh z sc betaEq A (wh.flatMap fun x =>
        flatAt (tw x.1.name) x.1 (lastN sc x.2).reverse
          ++ nextAt (tw x.1.name) x.1 (lastN sc x.2).reverse)
      = summand tw z betaEq A wh 0 sc := by
  unfold airFinalValue
  simp only [Id.run, bind, pure]
  generalize hcol : (wh.flatMap fun x => flatAt (tw x.1.name) x.1 (lastN sc x.2).reverse
    ++ nextAt (tw x.1.name) x.1 (lastN sc x.2).reverse) = colEvals
  suffices hgen : ∀ (rest : List (Table × ℕ)) (pre : List EF) (s : EF × ℕ × ℕ),
      colEvals = pre ++ (rest.flatMap fun x => flatAt (tw x.1.name) x.1 (lastN sc x.2).reverse
        ++ nextAt (tw x.1.name) x.1 (lastN sc x.2).reverse) →
      s.2.2 = pre.length →
      (forIn (m := Id) rest s fun x __s =>
        ForInStep.yield
          (__s.1 +
              Verifier.prod (List.take (sc.length - x.2) sc)
                  * eqPoly (lastN z x.2) (lastN sc x.2).reverse *
                Verifier.dotProduct (List.take x.1.nConstraints (List.drop __s.2.1 A))
                  (x.1.constraints
                    (List.take x.1.nColumns
                      (List.take (x.1.nColumns + x.1.nShift) (List.drop __s.2.2 colEvals)))
                    (List.drop x.1.nColumns
                      (List.take (x.1.nColumns + x.1.nShift) (List.drop __s.2.2 colEvals)))
                    betaEq),
            __s.2.1 + x.1.nConstraints, __s.2.2 + x.1.nColumns + x.1.nShift)).1
      = s.1 + summand tw z betaEq A rest s.2.1 sc by
    have := hgen wh [] (0, 0, 0) (by simp [hcol]) rfl
    simpa using this
  intro rest
  induction rest with
  | nil => intro pre s _ _; simp [summand, pure]
  | cons x rest ih =>
    intro pre s hpre hs
    have hf : (flatAt (tw x.1.name) x.1 (lastN sc x.2).reverse).length = x.1.nColumns := by
      simp [flatAt]
    have hn : (nextAt (tw x.1.name) x.1 (lastN sc x.2).reverse).length = x.1.nShift := by
      simp [nextAt]
    have hdrop : List.take (x.1.nColumns + x.1.nShift) (List.drop s.2.2 colEvals)
        = flatAt (tw x.1.name) x.1 (lastN sc x.2).reverse
          ++ nextAt (tw x.1.name) x.1 (lastN sc x.2).reverse := by
      rw [hpre, hs, List.drop_left, List.flatMap_cons, List.take_left' (by simp [hf, hn])]
    rw [List.forIn_cons]
    simp only [bind]
    rw [ih (pre ++ (flatAt (tw x.1.name) x.1 (lastN sc x.2).reverse
        ++ nextAt (tw x.1.name) x.1 (lastN sc x.2).reverse)) _
      (by rw [hpre, List.flatMap_cons]; simp only [List.append_assoc])
      (by simp only [List.length_append, hf, hn, hs]; omega)]
    simp only [hdrop, List.take_left' hf, List.drop_left' hf]
    simp only [summand, lastN]
    ring

/-! ## The tables' constraints are polynomials -/

/-- What the sumcheck needs of a table's constraints: there are as many as the table says, and
each is a polynomial of degree at most `airDegree` in a coordinate the column evaluations are
affine in. -/
structure AirDeg (t : Table) : Prop where
  length : ∀ flat next betaEq : List EF, (t.constraints flat next betaEq).length = t.nConstraints
  degree : ∀ (betaEq : List EF) (F N : EF → List EF),
    (∀ c, (F c).length = t.nColumns) → (∀ c, (N c).length = t.nShift) →
    (∀ i, ∃ a b : EF, ∀ c, (F c).getD i 0 = a + b * c) →
    (∀ i, ∃ a b : EF, ∀ c, (N c).getD i 0 = a + b * c) →
    ∀ k, ∃ p : EF[X], p.natDegree ≤ t.airDegree
      ∧ ∀ c, p.eval c = (t.constraints (F c) (N c) betaEq).getD k 0

theorem exists_poly_sum {d : ℕ} : ∀ (l : List ℕ) (f : ℕ → EF → EF),
    (∀ k, ∃ p : EF[X], p.natDegree ≤ d ∧ ∀ c, p.eval c = f k c) →
    ∃ p : EF[X], p.natDegree ≤ d ∧ ∀ c, p.eval c = (l.map fun k => f k c).sum
  | [], _, _ => ⟨0, by simp, by simp⟩
  | k :: l, f, h => by
    obtain ⟨p, hp, he⟩ := h k
    obtain ⟨q, hq, hqe⟩ := exists_poly_sum l f h
    exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun c => by simp [he, hqe]⟩

theorem flatAt_affine (w : TableWitness) (t : Table) (pre suf : List EF) (i : ℕ) :
    ∃ a b : EF, ∀ c, (flatAt w t (pre ++ c :: suf)).getD i 0 = a + b * c := by
  rcases Nat.lt_or_ge i t.nColumns with h | h
  · obtain ⟨a, b, hab⟩ := evalML_affine (w.cols i) pre suf
    exact ⟨a, b, fun c => by
      rw [flatAt, List.getD, List.getElem?_map, List.getElem?_range h]; exact hab c⟩
  · exact ⟨0, 0, fun c => by
      rw [flatAt, List.getD, List.getElem?_eq_none (by simpa using h)]; simp⟩

theorem nextAt_affine (w : TableWitness) (t : Table) (pre suf : List EF) (i : ℕ) :
    ∃ a b : EF, ∀ c, (nextAt w t (pre ++ c :: suf)).getD i 0 = a + b * c := by
  rcases Nat.lt_or_ge i t.nShift with h | h
  · obtain ⟨a, b, hab⟩ := evalML_affine (w.next i) pre suf
    exact ⟨a, b, fun c => by
      rw [nextAt, List.getD, List.getElem?_map, List.getElem?_range h]; exact hab c⟩
  · exact ⟨0, 0, fun c => by
      rw [nextAt, List.getD, List.getElem?_eq_none (by simpa using h)]; simp⟩

/-- A table's term of the summand is a polynomial of degree at most `airDegree + 1` in each
coordinate. -/
theorem degLE_table (w : TableWitness) (x : Table × ℕ) (hx : AirDeg x.1) (alphas : List EF) :
    DegLE (x.1.airDegree + 1) fun pt =>
      Verifier.prod (pt.take (pt.length - x.2))
        * (eqPoly (lastN z x.2) (pt.drop (pt.length - x.2)).reverse
          * Verifier.dotProduct alphas
              (x.1.constraints (flatAt w x.1 (pt.drop (pt.length - x.2)).reverse)
                (nextAt w x.1 (pt.drop (pt.length - x.2)).reverse) betaEq)) := by
  have h2 : DegLE x.1.airDegree fun y =>
      Verifier.dotProduct alphas (x.1.constraints (flatAt w x.1 y) (nextAt w x.1 y) betaEq) := by
    intro pre suf
    obtain ⟨p, hp, he⟩ := exists_poly_sum (d := x.1.airDegree) (List.range x.1.nConstraints)
      (fun k c => alphas.getD k 0 * (x.1.constraints (flatAt w x.1 (pre ++ c :: suf))
        (nextAt w x.1 (pre ++ c :: suf)) betaEq).getD k 0) (fun k => by
      obtain ⟨q, hq, hqe⟩ := hx.degree betaEq (fun c => flatAt w x.1 (pre ++ c :: suf))
        (fun c => nextAt w x.1 (pre ++ c :: suf)) (by simp [flatAt]) (by simp [nextAt])
        (flatAt_affine w x.1 pre suf) (nextAt_affine w x.1 pre suf) k
      exact ⟨C (alphas.getD k 0) * q, (natDegree_C_mul_le _ _).trans hq, fun c => by simp [hqe]⟩)
    exact ⟨p, hp, fun c => by
      rw [he]; exact (dotProduct_eq_sum_range _ _ _ (hx.length _ _ _)).symm⟩
  have hG := ((degLE_eqPoly (lastN z x.2)).mul h2).mono
    (show 1 + x.1.airDegree ≤ x.1.airDegree + 1 by omega)
  exact (hG.reverse).prefix (by omega) x.2

/-- **The summand is a polynomial of degree at most `D` in each coordinate.** -/
theorem degLE_summand {D : ℕ} : ∀ (wh : List (Table × ℕ)) (ao : ℕ),
    (∀ x ∈ wh, AirDeg x.1 ∧ x.1.airDegree + 1 ≤ D) → DegLE D (summand tw z betaEq A wh ao)
  | [], _, _ => fun _ _ => ⟨0, by simp, fun c => by simp [summand]⟩
  | x :: rest, ao, h => by
    have h1 := (degLE_table z betaEq (tw x.1.name) x (h x List.mem_cons_self).1
      ((A.drop ao).take x.1.nConstraints)).mono (h x List.mem_cons_self).2
    have h2 := degLE_summand rest (ao + x.1.nConstraints)
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact h1.add h2

/-! ## The sum of the summand -/

/-- A table's constraints on row `r`. -/
def rowVals (w : TableWitness) (t : Table) (r : ℕ) : List EF :=
  t.constraints ((List.range t.nColumns).map fun i => (w.cols i).getD r 0)
    ((List.range t.nShift).map fun i => (w.next i).getD r 0) betaEq

/-- Constraint `k` of a table, row by row. -/
def constraintTable (w : TableWitness) (x : Table × ℕ) (k : ℕ) : List EF :=
  (List.range (2 ^ x.2)).map fun r => (rowVals betaEq w x.1 r).getD k 0

/-- What the witness says each sum is: the extension at `z` of each constraint's table. -/
def actual (wh : List (Table × ℕ)) : List EF :=
  wh.flatMap fun x => (List.range x.1.nConstraints).map fun k =>
    evalMultilinearByEvals (constraintTable betaEq (tw x.1.name) x k) (lastN z x.2)

/-- The columns the AIR reads have the table's height. -/
structure ColsSized (w : TableWitness) (x : Table × ℕ) : Prop where
  cols : ∀ i < x.1.nColumns, (w.cols i).length = 2 ^ x.2
  next : ∀ i < x.1.nShift, (w.next i).length = 2 ^ x.2

theorem cubeSum_table {h n : ℕ} (hle : h ≤ n) (G : List EF → EF) :
    cubeSum n (fun pt => Verifier.prod (pt.take (pt.length - h)) * G (pt.drop (pt.length - h)))
      = cubeSum h G := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [← cubeSum_prefix h G a]
  exact cubeSum_congr fun y _ hy => by rw [hy, Nat.add_sub_cancel_left]

/-- A table's sum over its rows: its constraints' extensions at `z`, batched. -/
theorem cubeSum_tableTerm (w : TableWitness) (x : Table × ℕ) (hdeg : AirDeg x.1)
    (hsz : ColsSized w x) (hz : x.2 ≤ z.length) (alphas : List EF) :
    cubeSum x.2 (fun y => eqPoly (lastN z x.2) y.reverse
        * Verifier.dotProduct alphas
            (x.1.constraints (flatAt w x.1 y.reverse) (nextAt w x.1 y.reverse) betaEq))
      = Verifier.dotProduct alphas ((List.range x.1.nConstraints).map fun k =>
          evalMultilinearByEvals (constraintTable betaEq w x k) (lastN z x.2)) := by
  rw [cubeSum_reverse x.2 (fun y => eqPoly (lastN z x.2) y
    * Verifier.dotProduct alphas (x.1.constraints (flatAt w x.1 y) (nextAt w x.1 y) betaEq))]
  have hzlen : (lastN z x.2).length = x.2 := length_lastN hz
  -- the batched constraints, row by row
  have hstep : cubeSum x.2 (fun y => eqPoly (lastN z x.2) y
        * Verifier.dotProduct alphas (x.1.constraints (flatAt w x.1 y) (nextAt w x.1 y) betaEq))
      = cubeSum x.2 (fun y => eqPoly (lastN z x.2) y * evalMultilinearByEvals
          ((List.range (2 ^ x.2)).map fun r =>
            Verifier.dotProduct alphas (rowVals betaEq w x.1 r)) y) :=
    cubeSum_congr fun y hy hlen => by
      obtain ⟨r, hr, hT⟩ := evalML_bool hy
      rw [hlen] at hr hT
      have hflat : flatAt w x.1 y = (List.range x.1.nColumns).map fun i => (w.cols i).getD r 0 :=
        List.map_congr_left fun i hi => hT _ (hsz.cols i (List.mem_range.mp hi))
      have hnext : nextAt w x.1 y = (List.range x.1.nShift).map fun i => (w.next i).getD r 0 :=
        List.map_congr_left fun i hi => hT _ (hsz.next i (List.mem_range.mp hi))
      rw [hT _ (by simp), hflat, hnext]
      simp [List.getD, hr, rowVals]
  have hcube := evalML_eq_cubeSum (lastN z x.2) ((List.range (2 ^ x.2)).map fun r =>
    Verifier.dotProduct alphas (rowVals betaEq w x.1 r))
  rw [hzlen] at hcube
  rw [hstep, ← hcube]
  -- a row is a combination of the constraints' tables
  have hrows : ((List.range (2 ^ x.2)).map fun r =>
        Verifier.dotProduct alphas (rowVals betaEq w x.1 r))
      = (List.range (2 ^ (lastN z x.2).length)).map fun row => 0 + 1
        * (((List.range x.1.nConstraints).map fun k =>
            (alphas.getD k 0, (0 : EF), constraintTable betaEq w x k)).map
          fun e => e.1 * e.2.2.getD row 0).sum := by
    rw [hzlen]
    refine List.map_congr_left fun r hr => ?_
    rw [rowVals, dotProduct_eq_sum_range _ _ _ (hdeg.length _ _ _), List.map_map, zero_add,
      one_mul]
    refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
    simp [constraintTable, List.getD, List.mem_range.mp hr, rowVals]
  rw [hrows, evalML_rows _ 0 1 _ (by
      intro e he
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      simp [constraintTable, hzlen]),
    dotProduct_eq_sum_range _ _ x.1.nConstraints (by simp), List.map_map, zero_add, one_mul]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  simp [List.getD, List.mem_range.mp hk]

/-- **The summand's sum over the cube is the witness's sums against the powers.** -/
theorem cubeSum_summand {n : ℕ} : ∀ (wh : List (Table × ℕ)) (ao : ℕ),
    (∀ x ∈ wh, AirDeg x.1 ∧ ColsSized (tw x.1.name) x ∧ x.2 ≤ n ∧ x.2 ≤ z.length) →
    cubeSum n (summand tw z betaEq A wh ao)
      = Verifier.dotProduct (A.drop ao) (actual tw z betaEq wh)
  | [], ao, _ => by
    show cubeSum n (fun _ => 0) = _
    simp [actual, cubeSum_zero, dotProduct_nil_right]
  | x :: rest, ao, h => by
    obtain ⟨hdeg, hsz, hn, hz⟩ := h x List.mem_cons_self
    have hadd : cubeSum n (summand tw z betaEq A (x :: rest) ao)
        = cubeSum n (fun pt => Verifier.prod (pt.take (pt.length - x.2))
            * (eqPoly (lastN z x.2) (pt.drop (pt.length - x.2)).reverse
              * Verifier.dotProduct ((A.drop ao).take x.1.nConstraints)
                  (x.1.constraints (flatAt (tw x.1.name) x.1 (pt.drop (pt.length - x.2)).reverse)
                    (nextAt (tw x.1.name) x.1 (pt.drop (pt.length - x.2)).reverse) betaEq)))
          + cubeSum n (summand tw z betaEq A rest (ao + x.1.nConstraints)) :=
      cubeSum_add n _ _
    have hG := cubeSum_table hn (fun y => eqPoly (lastN z x.2) y.reverse
      * Verifier.dotProduct ((A.drop ao).take x.1.nConstraints)
          (x.1.constraints (flatAt (tw x.1.name) x.1 y.reverse)
            (nextAt (tw x.1.name) x.1 y.reverse) betaEq))
    rw [hadd, hG, cubeSum_tableTerm z betaEq _ x hdeg hsz hz,
      cubeSum_summand rest _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    conv_rhs => rw [actual, List.flatMap_cons]
    rw [dotProduct_append, List.length_map, List.length_range, List.drop_drop]
    rfl

/-! ## The sumcheck is sound -/

theorem length_claimed (gamma : EF) (pns pds : List V) : ∀ (ts : List Table) (idx : ℕ),
    (∀ t ∈ ts, 2 ≤ t.nConstraints) →
    (claimed S gamma pns pds ts idx).length = (ts.map (·.nConstraints)).sum
  | [], _, _ => rfl
  | t :: ts, idx, h => by
    have := h t List.mem_cons_self
    simp only [claimed, List.length_cons, List.length_append, List.length_replicate,
      length_claimed gamma pns pds ts (idx + 1) fun t' ht' => h t' (List.mem_cons_of_mem _ ht'),
      List.map_cons, List.sum_cons]
    omega

theorem length_actual (wh : List (Table × ℕ)) :
    (actual tw z betaEq wh).length = ((wh.map (·.1)).map (·.nConstraints)).sum := by
  induction wh with
  | nil => rfl
  | cons x rest ih =>
    rw [actual, List.flatMap_cons, List.length_append, List.length_map, List.length_range] at *
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]

/-- **The AIR's sumcheck is sound.** If its checks pass, the column evaluations read at its
point are the witness's, and neither a sumcheck challenge nor `alpha` is bad, then the sums are
what the claims say: each table's precompile numerator and denominator as LogUp claimed them, and
zero for every constraint. `N` is the number of constraints, `n` the tallest table's height and
`D` the sumcheck's degree. -/
theorem air_sound {claims : LogupClaims EF} {gamma alpha : EF} {wh : List (Table × ℕ)}
    {N n D : ℕ} {rounds : List (List EF × EF)} {value : EF} {colEvals : List EF}
    (h2 : ∀ t ∈ tables, 2 ≤ t.nConstraints) (hts : wh.map (·.1) = tables)
    (hwh : ∀ x ∈ wh, AirDeg x.1 ∧ x.1.airDegree + 1 ≤ D ∧ ColsSized (tw x.1.name) x
      ∧ x.2 ≤ n ∧ x.2 ≤ z.length)
    (hN : N = (tables.map (·.nConstraints)).sum)
    (hclaim : sumcheckClaim (airInitialSum claims gamma (powers alpha N)) rounds = some value)
    (hrounds : rounds.length = n)
    (hfinal : airFinalValue wh z (rounds.map (·.2)) betaEq (powers alpha N) colEvals = value)
    (htrue : colEvals = wh.flatMap fun x =>
      flatAt (tw x.1.name) x.1 (lastN (rounds.map (·.2)) x.2).reverse
        ++ nextAt (tw x.1.name) x.1 (lastN (rounds.map (·.2)) x.2).reverse)
    (hav : SumcheckAvoids D (fun pt => summand tw z betaEq (powers alpha N) wh 0 pt.reverse) []
      rounds)
    (halpha : alpha ∉ coeffsBad
      (claimed LinearSem.id gamma claims.precompileNums claims.precompileDens tables 0)
      (actual tw z betaEq wh)) :
    claimed LinearSem.id gamma claims.precompileNums claims.precompileDens tables 0
      = actual tw z betaEq wh := by
  by_contra hne
  have hlenv := length_claimed LinearSem.id gamma claims.precompileNums claims.precompileDens
    tables 0 h2
  have hlenw := length_actual tw z betaEq wh
  rw [hts] at hlenw
  have hneq := evalUnivariate_ne (hlenv.trans hlenw.symm) hne halpha
  rw [← dotProduct_powers alpha _ N (by rw [hlenv, hN]),
    ← dotProduct_powers alpha _ N (by rw [hlenw, hN])] at hneq
  have hinit : airInitialSum claims gamma (powers alpha N) = Verifier.dotProduct (powers alpha N)
      (claimed LinearSem.id gamma claims.precompileNums claims.precompileDens tables 0) :=
    sem_airInitialSum LinearSem.id claims gamma _ h2
  have hcube : cubeSum rounds.length
        (fun y => summand tw z betaEq (powers alpha N) wh 0 (y ++ []).reverse)
      = Verifier.dotProduct (powers alpha N) (actual tw z betaEq wh) := by
    simp only [List.append_nil]
    rw [cubeSum_reverse, hrounds, cubeSum_summand tw z betaEq (powers alpha N) wh 0
      fun x hx => ⟨(hwh x hx).1, (hwh x hx).2.2.1, (hwh x hx).2.2.2.1, (hwh x hx).2.2.2.2⟩,
      List.drop_zero]
  refine sumcheck_sound (degLE_summand tw z betaEq (powers alpha N) wh 0
      fun x hx => ⟨(hwh x hx).1, (hwh x hx).2.1⟩).reverse rounds [] _ value
    (by rw [hcube, hinit]; exact hneq) hclaim hav ?_
  rw [List.append_nil, sumcheckPoint, List.reverse_reverse, ← hfinal, htrue, airFinalValue_eq]

/-- What `air_sound` gives, table by table: the two LogUp claims are the extensions at `z` of the
precompile bus's columns, and every constraint's extension vanishes at `z`. -/
theorem claimed_eq_actual {gamma : EF} {pns pds : List V} : ∀ (wh : List (Table × ℕ)) (idx : ℕ),
    (∀ x ∈ wh, 2 ≤ x.1.nConstraints) →
    claimed S gamma pns pds (wh.map (·.1)) idx = actual tw z betaEq wh →
    ∀ (i : ℕ) (x : Table × ℕ), wh[i]? = some x →
      (if x.1.pushes then 1 else 0 - 1) * (pns[idx + i]?.map S.sem).getD 0
          = evalMultilinearByEvals (constraintTable betaEq (tw x.1.name) x 0) (lastN z x.2)
        ∧ gamma - (pds[idx + i]?.map S.sem).getD 0
          = evalMultilinearByEvals (constraintTable betaEq (tw x.1.name) x 1) (lastN z x.2)
        ∧ ∀ k, 2 ≤ k → k < x.1.nConstraints →
          evalMultilinearByEvals (constraintTable betaEq (tw x.1.name) x k) (lastN z x.2) = 0
  | [], _, _, _, i, x, hx => by simp at hx
  | y :: rest, idx, h2, heq, i, x, hx => by
    have hy := h2 y List.mem_cons_self
    rw [List.map_cons, claimed, actual, List.flatMap_cons] at heq
    have hsplit : ∀ (a b : EF) (l r : List EF), a :: b :: (l ++ r) = (a :: b :: l) ++ r :=
      fun _ _ _ _ => rfl
    rw [hsplit] at heq
    obtain ⟨hhead, htail⟩ := List.append_inj heq (by simp; omega)
    cases i with
    | zero =>
      obtain rfl : y = x := by simpa using hx
      refine ⟨?_, ?_, fun k hk hkn => ?_⟩
      · have := congrArg (·.getD 0 0) hhead
        simpa [List.getD, show 0 < y.1.nConstraints by omega] using this
      · have := congrArg (·.getD 1 0) hhead
        simpa [List.getD, show 1 < y.1.nConstraints by omega] using this
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have := congrArg (·.getD (j + 2) 0) hhead
        simp only [List.getD, List.getElem?_cons_succ, List.getElem?_map,
          List.getElem?_range hkn, Option.map_some, Option.getD_some] at this
        rw [← this]
        simp only [List.getElem?_replicate]
        split <;> rfl
    | succ i =>
      have := claimed_eq_actual rest (idx + 1) (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
        htail i x (by simpa using hx)
      rwa [show idx + 1 + i = idx + (i + 1) by omega] at this

/-! ## A constraint whose extension vanishes at `z` vanishes on every row -/

/-- **A constraint vanishes on every row**, its extension vanishing at `z` and no coordinate of
`z` bad, the coordinates drawn in the order `order`. -/
theorem constraint_rows (w : TableWitness) {x : Table × ℕ} {k : ℕ} (hz : x.2 ≤ z.length)
    (order : List ℕ) (hall : ∀ i < z.length, i ∈ order)
    (hzero : evalMultilinearByEvals (constraintTable betaEq w x k) (lastN z x.2) = 0)
    (hav : DrawAvoids
      (fun z' => evalMultilinearByEvals (constraintTable betaEq w x k) (lastN z' x.2)) z []
      order) :
    ∀ r < 2 ^ x.2, (rowVals betaEq w x.1 r).getD k 0 = 0 := by
  intro r hr
  by_contra hne
  have hCT : constraintTable betaEq w x k ≠ List.replicate (2 ^ x.2) 0 := fun h => hne (by
    have := congrArg (·.getD r 0) h
    simpa [constraintTable, List.getD, hr] using this)
  have hex : ∃ y : List EF, y.length = x.2
      ∧ evalMultilinearByEvals (constraintTable betaEq w x k) y ≠ 0 := by
    by_contra hall0
    refine hCT (evalML_injective x.2 (by simp [constraintTable]) (by simp) fun y hy => ?_)
    have h0 := evalML_replicate_zero y
    rw [hy] at h0
    rw [h0]
    exact not_not.mp fun hne' => hall0 ⟨y, hy, hne'⟩
  obtain ⟨y, hy, hyne⟩ := hex
  refine drawAvoids_ne order [] ⟨List.replicate (z.length - x.2) 0 ++ y, ?_, by simp, ?_⟩ hav
    (fun i hi => Or.inr (hall i hi)) hzero
  · simp only [List.length_append, List.length_replicate, hy]
    omega
  · have : lastN (List.replicate (z.length - x.2) 0 ++ y) x.2 = y := by
      simp [lastN, hy]
    rw [this]
    exact hyne

end ZkLeanVM.Air
