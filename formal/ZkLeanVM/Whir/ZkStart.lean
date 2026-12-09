module

public import ZkLeanVM.Whir.ZkRel
public import ZkLeanVM.Fs.Zk

@[expose] public section

/-!
# The relation the hiding opening starts from

The verifier batches the statement's values, and the pads' claim, with the powers of a challenge
`α` (`startRel`). If a table fails the statement, or the statement and the pads' claim
(`ZkHoldsW`), then but for as many `α` as values the relation it starts from fails of the table
(`start_bad_plain`, `start_bad_pads`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Air Polynomial

/-- The statements' values, with their statements. -/
def valuesOf (statement : List SparseStatement) : List (SparseStatement × ℕ × EF) :=
  statement.flatMap fun s => s.values.map fun v => (s, v)

/-- The term of a value. -/
def stmtTerm (x : SparseStatement × ℕ × EF) (coeff : EF) : Term :=
  { selector := x.2.1, selectorVars := x.1.totalNumVariables - x.1.point.length,
    point := x.1.point, isNext := x.1.isNext, coeff := coeff, skip := 0 }

/-- **The relation the opening starts from**: the statement's values batched with the powers of
`alpha`, then the pads' claim. -/
def startRel (statement : List SparseStatement) (pads : Option PadClaim) (n : ℕ) (alpha : EF) :
    Relation :=
  match pads with
  | none =>
    { target := Verifier.dotProduct (powers alpha (valuesOf statement).length)
        ((valuesOf statement).map (·.2.2))
      terms := List.zipWith stmtTerm (valuesOf statement)
        (powers alpha (valuesOf statement).length)
      masks := [], challenges := [] }
  | some pc =>
    { target := Verifier.dotProduct (powers alpha (valuesOf statement).length)
        ((valuesOf statement).map (·.2.2)) + (pc.batched alpha).2
      terms := List.zipWith stmtTerm (valuesOf statement)
          (powers alpha (valuesOf statement).length)
        ++ (pc.batched alpha).1.zipIdx.map fun x => pc.term x.2 x.1 n
      masks := [], challenges := [] }

/-! ## The statement's values -/

theorem tW_stmt : ∀ (vals : List (SparseStatement × ℕ × EF)) (co y : List EF),
    (∀ x ∈ vals, x.1.totalNumVariables = y.length) →
    tW (List.zipWith stmtTerm vals co) y
      = Verifier.dotProduct (vals.map fun x => weightAt x.1 x.2.1 y) co
  | [], co, y, _ => by simp [tW, dotProduct_nil_left]
  | _ :: _, [], y, _ => by simp [tW, dotProduct_nil_right]
  | x :: vals, c :: co, y, h => by
    have ih := tW_stmt vals co y fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hx := h x List.mem_cons_self
    simp only [tW, List.zipWith_cons_cons, List.map_cons, List.sum_cons, dotProduct_cons] at ih ⊢
    rw [ih]
    congr 1
    simp only [stmtTerm, Term.evaluate, weightAt, List.drop_zero, ← hx]
    split <;> ring

theorem cubeSum_roundWeights (n : ℕ) (P co : List EF) (stm : List SparseStatement) :
    (cubeSum n fun y => roundWeights y co stm * evalMultilinearByEvals P y)
      = Verifier.dotProduct co (lhsVals n P stm) := by
  rw [dotProduct_comm, lhsVals, ← cubeSum_dotProduct]
  refine cubeSum_congr fun y _ _ => ?_
  rw [roundWeights_eq_fns]

theorem cubeSum_stmt {n : ℕ} {stm : List SparseStatement}
    (hn : ∀ st ∈ stm, st.totalNumVariables = n) (P co : List EF) :
    (cubeSum n fun y => tW (List.zipWith stmtTerm (valuesOf stm) co) y
        * evalMultilinearByEvals P y)
      = Verifier.dotProduct co (lhsVals n P stm) := by
  rw [← cubeSum_roundWeights]
  refine cubeSum_congr fun y _ hy => ?_
  rw [tW_stmt _ _ _ fun x hx => by
    obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    rw [hy]
    exact hn s hs, roundWeights_eq]
  congr 2
  simp [valuesOf, List.map_flatMap, Function.comp_def]

theorem values_rhs (stm : List SparseStatement) :
    (valuesOf stm).map (·.2.2) = rhsVals stm := by
  simp [valuesOf, rhsVals, List.map_flatMap, Function.comp_def]

theorem length_valuesOf (stm : List SparseStatement) :
    (valuesOf stm).length = (rhsVals stm).length := by
  rw [← values_rhs, List.length_map]

/-- **The first challenge, of a statement alone.** -/
theorem start_bad_plain {n : ℕ} {statement : List SparseStatement}
    (hn : ∀ st ∈ statement, st.totalNumVariables = n) {P : List EF}
    (hno : ¬ ∀ st ∈ statement, st.HoldsW P) :
    ∃ S : Finset EF, S.card ≤ (valuesOf statement).length ∧ ∀ α ∉ S, ∀ ξ,
      ¬ RelAt n (startRel statement none n α) P ξ := by
  have hne : lhsVals n P statement ≠ rhsVals statement := fun e =>
    hno (holdsW_of_vals_eq hn e)
  have hlen := length_lhsVals n P statement
  refine ⟨coeffsBad (lhsVals n P statement) (rhsVals statement),
    card_coeffsBad_le (by rw [hlen, length_valuesOf]; omega) (by rw [length_valuesOf]; omega),
    fun α hα ξ hrel => evalUnivariate_ne hlen hne hα ?_⟩
  unfold RelAt startRel at hrel
  simp only [List.nil_append, mdot_nil_right, add_zero] at hrel
  rw [cubeSum_stmt hn, values_rhs, dotProduct_powers _ _ _ (by rw [hlen, length_valuesOf]),
    dotProduct_powers _ _ _ (by rw [length_valuesOf])] at hrel
  exact hrel

/-! ## The pads' claim -/

/-- A step of the batching of the corrections. -/
def bStep (alpha : EF) (st : Array EF × EF) (correction : Option (ℕ × EF)) : Array EF × EF :=
  (match correction with
    | some (pad, scale) => st.1.modify pad (· + st.2 * scale)
    | none => st.1, st.2 * alpha)

theorem batched_eq (pc : PadClaim) (alpha : EF) :
    pc.batched alpha
      = (List.zipWith (fun c own => c
            + (pc.corrections.foldl (bStep alpha) (Array.replicate pc.covector.length 0, 1)).2 * own)
          (pc.corrections.foldl (bStep alpha) (Array.replicate pc.covector.length 0, 1)).1.toList
          pc.covector,
        (pc.corrections.foldl (bStep alpha) (Array.replicate pc.covector.length 0, 1)).2
          * pc.target) := rfl

/-- What a correction adds to a value: a multiple of a pad. -/
def corrVal (pad : ℕ → EF) : Option (ℕ × EF) → EF
  | some (p, s) => s * pad p
  | none => 0

theorem bfold (pad : ℕ → EF) (alpha : EF) : ∀ (cs : List (Option (ℕ × EF)))
    (st : Array EF × EF), (∀ p s, some (p, s) ∈ cs → p < st.1.size) →
    (cs.foldl (bStep alpha) st).1.size = st.1.size
      ∧ (cs.foldl (bStep alpha) st).2 = st.2 * alpha ^ cs.length
      ∧ padDot pad (cs.foldl (bStep alpha) st).1
        = padDot pad st.1 + st.2 * evalUnivariate (cs.map (corrVal pad)) alpha
  | [], st, _ => by simp [evalUnivariate]
  | none :: cs, st, h => by
    obtain ⟨h1, h2, h3⟩ := bfold pad alpha cs (bStep alpha st none)
      fun p s hm => h p s (List.mem_cons_of_mem _ hm)
    rw [List.foldl_cons]
    refine ⟨h1, ?_, ?_⟩
    · rw [h2]
      show st.2 * alpha * _ = _
      rw [List.length_cons, pow_succ]
      ring
    · rw [h3]
      show padDot pad st.1 + st.2 * alpha * _ = _
      simp only [List.map_cons, corrVal, evalUnivariate, List.foldr_cons]
      ring
  | some (p, s) :: cs, st, h => by
    have hp := h p s List.mem_cons_self
    have hsz : (bStep alpha st (some (p, s))).1.size = st.1.size := by
      show (st.1.modify p _).size = _
      exact Array.size_modify
    obtain ⟨h1, h2, h3⟩ := bfold pad alpha cs (bStep alpha st (some (p, s)))
      fun p' s' hm => by rw [hsz]; exact h p' s' (List.mem_cons_of_mem _ hm)
    rw [List.foldl_cons]
    refine ⟨h1.trans hsz, ?_, ?_⟩
    · rw [h2]
      show st.2 * alpha * _ = _
      rw [List.length_cons, pow_succ]
      ring
    · rw [h3]
      show padDot pad (st.1.modify p (· + st.2 * s)) + st.2 * alpha * _ = _
      rw [padDot_modify pad (fun hle => absurd hle (by omega))]
      simp only [List.map_cons, corrVal, evalUnivariate, List.foldr_cons]
      ring

/-- Pads against a list of coefficients, from an index. -/
def ldot (pad : ℕ → EF) (k : ℕ) (l : List EF) : EF :=
  ((l.zipIdx k).map fun x => x.1 * pad x.2).sum

theorem ldot_zipWith (pad : ℕ → EF) (coeff : EF) : ∀ (l l' : List EF) (k : ℕ),
    l.length = l'.length →
    ldot pad k (List.zipWith (fun c own => c + coeff * own) l l')
      = ldot pad k l + coeff * ldot pad k l'
  | [], [], _, _ => by simp [ldot]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', k, h => by
    have ih := ldot_zipWith pad coeff l l' (k + 1) (by simpa using h)
    simp only [ldot, List.zipWith_cons_cons, List.zipIdx_cons, List.map_cons, List.sum_cons]
      at ih ⊢
    rw [ih]
    ring

theorem ldot_eq_sum (pad : ℕ → EF) : ∀ (l : List EF) (k : ℕ),
    ldot pad k l = ∑ j ∈ Finset.range l.length, pad (k + j) * l[j]?.getD 0
  | [], _ => by simp [ldot]
  | a :: l, k => by
    have ih := ldot_eq_sum pad l (k + 1)
    simp only [ldot, List.zipIdx_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
    rw [add_comm, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [show k + 1 + j = k + (j + 1) by omega]

theorem ldot_toArray (pad : ℕ → EF) (l : List EF) : ldot pad 0 l = padDot pad l.toArray := by
  rw [ldot_eq_sum, padDot]
  simp

theorem tW_cons (t : Term) (ts : List Term) (ch : List EF) :
    tW (t :: ts) ch = t.evaluate (ch.drop t.skip) + tW ts ch := by
  simp [tW]

theorem term_evaluate (pc : PadClaim) (j : ℕ) (c : EF) (n : ℕ) (y : List EF) :
    (pc.term j c n).evaluate y
      = c * ((⟨pc.firstCell, pc.zeta, [], 0, []⟩ : PadClaim).term j 1 n).evaluate y := by
  simp only [PadClaim.term, Term.evaluate, Bool.false_eq_true, ↓reduceIte]
  ring

/-- The pads' terms against a table: the pads the table holds, against the coefficients. -/
theorem cubeSum_padTerms (pc : PadClaim) (n : ℕ) (P : List EF) : ∀ (cov : List EF) (k : ℕ),
    (cubeSum n fun y => tW ((cov.zipIdx k).map fun x => pc.term x.2 x.1 n) y
        * evalMultilinearByEvals P y)
      = ldot (padAt pc.firstCell pc.zeta n P) k cov
  | [], _ => by simp [tW, ldot, cubeSum_zero]
  | c :: cov, k => by
    have ih := cubeSum_padTerms pc n P cov (k + 1)
    have e : ldot (padAt pc.firstCell pc.zeta n P) k (c :: cov)
        = c * padAt pc.firstCell pc.zeta n P k
          + ldot (padAt pc.firstCell pc.zeta n P) (k + 1) cov := by
      simp [ldot, List.zipIdx_cons]
    rw [e, ← ih, padAt, ← cubeSum_mul_left, ← cubeSum_add]
    refine cubeSum_congr fun y _ _ => ?_
    rw [List.zipIdx_cons, List.map_cons, tW_cons]
    show ((pc.term k c n).evaluate (y.drop 0) + _) * _ = _
    rw [List.drop_zero, term_evaluate]
    ring

theorem evalUnivariate_zipWith_add (x : EF) : ∀ a b : List EF, a.length = b.length →
    evalUnivariate (List.zipWith (· + ·) a b) x = evalUnivariate a x + evalUnivariate b x
  | [], [], _ => by simp [evalUnivariate]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: a, d :: b, h => by
    have ih := evalUnivariate_zipWith_add x a b (by simpa using h)
    simp only [evalUnivariate, List.zipWith_cons_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    ring

theorem zip_of_zipWith_eq {α β : Type} (f h : α → EF) (g : β → EF) : ∀ (vs : List α)
    (cs : List β), List.zipWith (· + ·) (vs.map f) (cs.map g) = vs.map h →
    ∀ x ∈ vs.zip cs, h x.1 = f x.1 + g x.2
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | v :: vs, c :: cs, e => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at e
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact e.1.symm
    · exact zip_of_zipWith_eq f h g vs cs e.2 x hx

theorem foldl_add_eq_sum : ∀ (l : List ℕ) (a : ℕ), l.foldl (· + ·) a = a + l.sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add_eq_sum l, List.sum_cons]; omega

/-- **The first challenge, of a statement and a claim on pads.** -/
theorem start_bad_pads {n : ℕ} {statement : List SparseStatement} {pc : PadClaim}
    (hn : ∀ st ∈ statement, st.totalNumVariables = n) (hfit : pc.fits statement n = true)
    {P : List EF} (hno : ¬ ZkHoldsW P n statement pc) :
    ∃ S : Finset EF, S.card ≤ (valuesOf statement).length ∧ ∀ α ∉ S, ∀ ξ,
      ¬ RelAt n (startRel statement (some pc) n α) P ξ := by
  set pad := padAt pc.firstCell pc.zeta n P with hpad
  have hlen := length_lhsVals n P statement
  have hN := length_valuesOf statement
  simp only [PadClaim.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hfit
  obtain ⟨⟨⟨hcl, _⟩, _⟩, hall⟩ := hfit
  have hcl' : pc.corrections.length = (valuesOf statement).length := by
    rw [hcl, foldl_add_eq_sum, Nat.zero_add, valuesOf, List.length_flatMap]
    simp
  have hsome : ∀ p s, some (p, s) ∈ pc.corrections → p < pc.covector.length := fun p s hm => by
    simpa using hall _ hm
  set LL := List.zipWith (· + ·) (lhsVals n P statement) (pc.corrections.map (corrVal pad))
    ++ [padDot pad pc.covector.toArray] with hLL
  set RR := rhsVals statement ++ [pc.target] with hRR
  have hzl : (List.zipWith (· + ·) (lhsVals n P statement)
      (pc.corrections.map (corrVal pad))).length = (valuesOf statement).length := by
    rw [List.length_zipWith, List.length_map, hlen, hcl', hN, Nat.min_self]
  have hne : LL ≠ RR := by
    intro e
    apply hno
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [hzl, hN])
    refine ⟨fun x hx => ?_, by simpa using e2⟩
    have hl : lhsVals n P statement = (valuesOf statement).map fun x =>
        cubeSum n fun y => weightAt x.1 x.2.1 y * evalMultilinearByEvals P y := by
      simp [lhsVals, weightFns, valuesOf, List.map_flatMap, Function.comp_def]
    rw [hl, ← values_rhs] at e1
    have key := zip_of_zipWith_eq _ _ _ _ _ e1 x hx
    have hxs : x.1.1 ∈ statement := by
      obtain ⟨s, hs, hx'⟩ := List.mem_flatMap.mp (List.of_mem_zip hx).1
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hx'
      rw [← hv]
      exact hs
    rw [hn _ hxs, key]
    congr 1
  refine ⟨coeffsBad LL RR, card_coeffsBad_le (by rw [hLL, List.length_append, hzl]; simp)
    (by rw [hRR, List.length_append, ← hN]; simp), fun α hα ξ hrel =>
      evalUnivariate_ne (by rw [hLL, hRR, List.length_append, List.length_append, hzl, hN]; rfl)
        hne hα ?_⟩
  obtain ⟨h1, h2, h3⟩ := bfold pad α pc.corrections (Array.replicate pc.covector.length 0, 1)
    fun p s hm => by simpa using hsome p s hm
  unfold RelAt startRel at hrel
  simp only [List.nil_append, mdot_nil_right, add_zero] at hrel
  have hsum : (cubeSum n fun y =>
      tW (List.zipWith stmtTerm (valuesOf statement) (powers α (valuesOf statement).length)
        ++ (pc.batched α).1.zipIdx.map fun x => pc.term x.2 x.1 n) y
        * evalMultilinearByEvals P y)
      = Verifier.dotProduct (powers α (valuesOf statement).length) (lhsVals n P statement)
        + ldot pad 0 (pc.batched α).1 := by
    rw [← cubeSum_stmt hn, ← cubeSum_padTerms, ← cubeSum_add]
    refine cubeSum_congr fun y _ _ => ?_
    rw [tW_append]
    ring
  rw [hsum, batched_eq, ldot_zipWith _ _ _ _ _ (by rw [Array.length_toList, h1]; simp),
    ldot_toArray, ldot_toArray, Array.toArray_toList, h3, h2, values_rhs,
    dotProduct_powers _ _ _ (by rw [hlen, hN]), dotProduct_powers _ _ _ hN.ge] at hrel
  rw [hLL, hRR, evalUnivariate_append, evalUnivariate_append,
    evalUnivariate_zipWith_add _ _ _ (by rw [List.length_map, hlen, hcl', hN]), hzl, ← hN, ← hcl']
  simp only [evalUnivariate, List.foldr_cons, List.foldr_nil, zero_mul, zero_add] at hrel ⊢
  have hz : padDot pad (Array.replicate pc.covector.length (0 : EF)) = 0 := by
    rw [padDot]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < pc.covector.length := by simpa using hj
    simp [hj']
  rw [hz] at hrel
  linear_combination hrel

end ZkLeanVM.Whir
