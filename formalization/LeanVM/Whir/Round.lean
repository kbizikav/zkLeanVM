module

public import LeanVM.Whir.Steps

@[expose] public section

/-!
# A round of the opening, without the transcript

What a round's challenges do to the polynomials close to the round's tree, as statements about
sets of bad challenges.

* The combination's challenge, for all the close polynomials at once (`gamma_all`).
* The folding sumcheck's challenges: none is bad for a close polynomial, and the polynomials
  close to the tree folded so far come from ones close to the tree (`Lifts`, `fold_step`); at
  the end, the claim is not the sum of the folded weight times any polynomial close to the
  folded tree (`next_clause`).
* Out-of-domain points that separate the polynomials close to the next tree leave one of them
  (`sepSet`, `eq_of_sep`), and a query's statement holds of a polynomial exactly where the folded
  tree agrees with it (`query_holds_iff`): the queries all fall where a polynomial far from the
  folded tree agrees with it (`missSet`).
* The polynomial sent at the end (`final_check_iff`, `final_claim`).
-/

namespace LeanVM.Whir

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

/-! ## Statements at a point -/

/-- A statement of one value at a whole point: the polynomial's value there. -/
theorem holdsW_point {Q : List EF} {st : SparseStatement} {v : EF}
    (hQ : Q.length = 2 ^ st.totalNumVariables) (hp : st.point.length = st.totalNumVariables)
    (hv : st.values = [(0, v)]) (hn : st.isNext = false) :
    st.HoldsW Q ↔ v = evalMultilinearByEvals Q st.point := by
  unfold Statement.HoldsW
  rw [hv]
  simp only [List.mem_singleton, forall_eq]
  rw [cubeSum_weightAt hQ hp.le (by rw [hp, Nat.sub_self]; exact Nat.one_pos), hn]
  simp only [Bool.false_eq_true, ite_false]
  rw [hp, blockAt_zero hQ]

/-- **A query's statement holds of a polynomial exactly where the folded tree agrees with it.** -/
theorem query_holds_iff {N m lh : ℕ} {u : ℕ → List EF} {cs Q : List EF} {j : ℕ} (hj : j < N)
    (hu : (u j).length = 2 ^ cs.length) (hQ : Q.length = 2 ^ m) :
    (queryStmt lh m cs (u j) j).HoldsW Q
      ↔ j ∈ Agr N m 0 (domPt lh) (fun j => bindAll cs (u j)) Q := by
  rw [holdsW_point (st := queryStmt lh m cs (u j) j) (v := evalMultilinearByEvals (u j) cs) hQ
    (length_expand _ _) rfl rfl, mem_Agr, bindAll_eq_singleton cs _ hu, encLeaf_zero hQ]
  simp [hj, queryStmt]

theorem rhsVals_append (a b : List SparseStatement) : rhsVals (a ++ b) = rhsVals a ++ rhsVals b :=
  List.flatMap_append

theorem length_rhsVals_queries (lh nv : ℕ) (cs : List EF) (u : ℕ → List EF) : ∀ idx : List ℕ,
    (rhsVals (idx.map fun j => queryStmt lh nv cs (u j) j)).length = idx.length
  | [] => rfl
  | j :: idx => by
    have := length_rhsVals_queries lh nv cs u idx
    simp only [rhsVals, List.map_cons, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons] at this ⊢
    rw [this]
    show 1 + idx.length = idx.length + 1
    omega

/-! ## Out-of-domain statements -/

theorem ood_numVars (c : WhirCommitment) :
    ∀ st ∈ c.oodsConstraints, st.totalNumVariables = c.numVariables := by
  unfold WhirCommitment.oodsConstraints
  generalize c.oodPoints = pts
  generalize c.oodAnswers = ans
  induction pts generalizing ans with
  | nil => simp
  | cons p pts ih =>
    cases ans with
    | nil => simp
    | cons a ans =>
      intro st hst
      rcases List.mem_cons.mp hst with rfl | hst
      · rfl
      · exact ih ans st hst

theorem length_rhsVals_ood (c : WhirCommitment) :
    (rhsVals c.oodsConstraints).length ≤ c.oodPoints.length := by
  unfold WhirCommitment.oodsConstraints
  generalize c.oodPoints = pts
  generalize c.oodAnswers = ans
  induction pts generalizing ans with
  | nil => simp [rhsVals]
  | cons p pts ih =>
    cases ans with
    | nil => simp [rhsVals]
    | cons a ans =>
      have := ih ans
      simp only [rhsVals, List.zipWith_cons_cons, List.flatMap_cons, List.length_append,
        List.length_map, List.length_cons, List.length_nil] at this ⊢
      omega

/-- Two polynomials that satisfy a commitment's out-of-domain statements agree at its points. -/
theorem ood_agree {c : WhirCommitment} {Q Q' : List EF}
    (hl : c.oodAnswers.length = c.oodPoints.length) (hQ : Q.length = 2 ^ c.numVariables)
    (hQ' : Q'.length = 2 ^ c.numVariables) (h : ∀ st ∈ c.oodsConstraints, st.HoldsW Q)
    (h' : ∀ st ∈ c.oodsConstraints, st.HoldsW Q') :
    ∀ x ∈ c.oodPoints, evalMultilinearByEvals Q (expandFromUnivariate x c.numVariables)
      = evalMultilinearByEvals Q' (expandFromUnivariate x c.numVariables) := by
  unfold WhirCommitment.oodsConstraints at h h'
  generalize c.oodPoints = pts at *
  generalize c.oodAnswers = ans at *
  induction pts generalizing ans with
  | nil => exact fun x hx => absurd hx List.not_mem_nil
  | cons p pts ih =>
    cases ans with
    | nil => simp at hl
    | cons a ans =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have e := (holdsW_point (v := a) hQ (length_expand _ _) rfl rfl).mp
          (h _ List.mem_cons_self)
        have e' := (holdsW_point (v := a) hQ' (length_expand _ _) rfl rfl).mp
          (h' _ List.mem_cons_self)
        exact e.symm.trans e'
      · exact ih ans (by simpa using hl) (fun st hst => h st (List.mem_cons_of_mem _ hst))
          (fun st hst => h' st (List.mem_cons_of_mem _ hst)) x hx

/-! ## Points that separate two polynomials -/

open Classical in
/-- The points two different polynomials of `n` variables agree at. -/
noncomputable def sepSet (n : ℕ) (Q Q' : List EF) : Finset EF :=
  if Q.length = 2 ^ n ∧ Q'.length = 2 ^ n ∧ Q ≠ Q' then
    Finset.univ.filter fun x : EF => evalMultilinearByEvals Q (expandFromUnivariate x n)
      = evalMultilinearByEvals Q' (expandFromUnivariate x n)
  else ∅

theorem card_sepSet_le (n : ℕ) (Q Q' : List EF) : (sepSet n Q Q').card ≤ 2 ^ n - 1 := by
  unfold sepSet
  split
  · next h => exact card_agree_le h.1 h.2.1 h.2.2
  · simp

/-- Points that separate the polynomials of a list leave one that takes given values at them. -/
theorem eq_of_sep {n : ℕ} {cl : List (List EF)} {pts : List EF}
    (hpw : cl.Pairwise fun Q Q' => ∃ x ∈ pts, x ∉ sepSet n Q Q') {Q Q' : List EF}
    (hQ : Q ∈ cl) (hQ' : Q' ∈ cl) (hl : Q.length = 2 ^ n) (hl' : Q'.length = 2 ^ n)
    (hag : ∀ x ∈ pts, evalMultilinearByEvals Q (expandFromUnivariate x n)
      = evalMultilinearByEvals Q' (expandFromUnivariate x n)) : Q = Q' := by
  by_contra hne
  have hsym : ∀ A B : List EF, (∃ x ∈ pts, x ∉ sepSet n A B) ∨ (∃ x ∈ pts, x ∉ sepSet n B A) →
      (A.length = 2 ^ n → B.length = 2 ^ n → A ≠ B →
        ∃ x ∈ pts, evalMultilinearByEvals A (expandFromUnivariate x n)
          ≠ evalMultilinearByEvals B (expandFromUnivariate x n)) := by
    intro A B hAB hA hB hne
    rcases hAB with ⟨x, hx, hxs⟩ | ⟨x, hx, hxs⟩
    · rw [sepSet, ite_eq_left ⟨hA, hB, hne⟩] at hxs
      exact ⟨x, hx, by simpa using hxs⟩
    · rw [sepSet, ite_eq_left ⟨hB, hA, Ne.symm hne⟩] at hxs
      exact ⟨x, hx, fun e => by simp [e] at hxs⟩
  have hor : (∃ x ∈ pts, x ∉ sepSet n Q Q') ∨ (∃ x ∈ pts, x ∉ sepSet n Q' Q) := by
    induction cl with
    | nil => exact absurd hQ List.not_mem_nil
    | cons A cl ih =>
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hQ with rfl | hQt
      · rcases List.mem_cons.mp hQ' with rfl | hQt'
        · exact absurd rfl hne
        · exact Or.inl (hpw.1 _ hQt')
      · rcases List.mem_cons.mp hQ' with rfl | hQt'
        · exact Or.inr (hpw.1 _ hQt)
        · exact ih hpw.2 hQt hQt'
  obtain ⟨x, hx, hxne⟩ := hsym Q Q' hor hl hl' hne
  exact hxne (hag x hx)

/-! ## The queries of a polynomial far from the folded tree -/

open Classical in
/-- **Where the queries must fall**: where the folded tree agrees with a candidate far from it,
if there is one. -/
noncomputable def missSet (N m : ℕ) (xs : ℕ → EF) (a : ℕ) (fold : ℕ → List EF)
    (C : List EF → Prop) : Finset ℕ :=
  if h : ∃ Q, C Q ∧ ¬ Close N m 0 xs a fold Q then Agr N m 0 xs fold (Classical.choose h) else ∅

theorem card_missSet_le {N m : ℕ} {xs : ℕ → EF} {a : ℕ} {fold : ℕ → List EF}
    {C : List EF → Prop} (hC : ∀ Q, C Q → Q.length = 2 ^ m) :
    (missSet N m xs a fold C).card ≤ a - 1 := by
  unfold missSet
  split
  · next h =>
    have hs := Classical.choose_spec h
    have hlen := hC _ hs.1
    have : ¬ a ≤ (Agr N m 0 xs fold (Classical.choose h)).card := fun hle =>
      hs.2 ⟨by rw [Nat.zero_add]; exact hlen, hle⟩
    omega
  · simp

theorem missSet_eq {N m : ℕ} {xs : ℕ → EF} {a : ℕ} {fold : ℕ → List EF} {C : List EF → Prop}
    (huniq : ∀ Q Q', C Q → C Q' → Q = Q') {Q : List EF} (hQ : C Q)
    (hfar : ¬ Close N m 0 xs a fold Q) : missSet N m xs a fold C = Agr N m 0 xs fold Q := by
  unfold missSet
  split
  · next h => rw [huniq _ _ (Classical.choose_spec h).1 hQ]
  · next h => exact absurd ⟨Q, hQ, hfar⟩ h

/-! ## The combination and the folding, for all close polynomials -/

/-- **The combination's challenge, for a list of polynomials.** -/
theorem gamma_all {n : ℕ} {W0 : List EF → EF} {target : EF} {stm : List SparseStatement}
    {C : List EF → Prop} {ℓ b : ℕ} (prev : Bool)
    (hlist : ∃ cl : List (List EF), cl.length ≤ ℓ ∧ ∀ P, C P → P ∈ cl)
    (hn : ∀ st ∈ stm, st.totalNumVariables = n)
    (hb : (rhsVals stm).length + (if prev then 1 else 0) - 1 ≤ b)
    (hprev : prev = false →
      ∀ P, target = cubeSum n fun y => W0 y * evalMultilinearByEvals P y)
    (hinv : ∀ P, C P → ¬ ((cubeSum n fun y => W0 y * evalMultilinearByEvals P y) = target ∧
      ∀ st ∈ stm, st.HoldsW P)) :
    ∃ S : Finset EF, S.card ≤ ℓ * b ∧ ∀ γ ∉ S, ∀ P, C P →
      (combineWhirConstraints target stm γ prev).1 ≠ cubeSum n fun y =>
        (W0 y + roundWeights y (combineWhirConstraints target stm γ prev).2 stm)
          * evalMultilinearByEvals P y := by
  classical
  obtain ⟨cl, hcl, hmem⟩ := hlist
  obtain ⟨S, hS, hbad⟩ := exists_bad_all cl b (fun P γ => C P →
    (combineWhirConstraints target stm γ prev).1 ≠ cubeSum n fun y =>
      (W0 y + roundWeights y (combineWhirConstraints target stm γ prev).2 stm)
        * evalMultilinearByEvals P y) fun P _ => by
    by_cases hP : C P
    · obtain ⟨S, hS, hbad⟩ := gamma_bad hn prev (fun e => hprev e P) (hinv P hP)
      exact ⟨S, hS.trans hb, fun γ hγ _ => hbad γ hγ⟩
    · exact ⟨∅, by simp, fun _ _ h => absurd h hP⟩
  exact ⟨S, hS.trans (Nat.mul_le_mul_right _ hcl), fun γ hγ P hP => hbad γ hγ P (hmem P hP) hP⟩

/-- **Polynomials close to the tree folded so far come from ones close to the tree.** -/
def Lifts (N m k : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ℕ → List EF) (cs : List EF) : Prop :=
  cs.length ≤ k → ∀ Q, Close N m (k - cs.length) xs a (fun j => bindAll cs (u j)) Q →
    ∃ P, Close N m k xs a u P ∧ bindAll cs P = Q

theorem lifts_nil (N m k : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ℕ → List EF) : Lifts N m k xs a u [] :=
  fun _ Q hQ => ⟨Q, hQ, rfl⟩

theorem lifts_snoc {N m k : ℕ} {xs : ℕ → EF} {a ℓ e : ℕ} (hc : RoundCode N m xs a ℓ e)
    {u : ℕ → List EF} (hu : ∀ j < N, (u j).length = 2 ^ k) {cs : List EF}
    (h : Lifts N m k xs a u cs) :
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ r ∉ bad, Lifts N m k xs a u (cs ++ [r]) := by
  by_cases hl : cs.length < k
  · obtain ⟨bad, hb, hbad⟩ := hc.step (k - cs.length - 1) u cs fun j hj => by
      rw [hu j hj]; congr 1; omega
    refine ⟨bad, hb, fun r hr _ Q hQ => ?_⟩
    have e1 : k - (cs ++ [r]).length = k - cs.length - 1 := by simp; omega
    rw [e1] at hQ
    obtain ⟨P', hP', rfl⟩ := hbad r hr Q hQ
    rw [show k - cs.length - 1 + 1 = k - cs.length by omega] at hP'
    obtain ⟨P, hP, rfl⟩ := h hl.le P' hP'
    exact ⟨P, hP, bindAll_snoc cs r P⟩
  · exact ⟨∅, by simp, fun r _ hlen => by simp at hlen; omega⟩

/-- No challenge of the folding sumcheck so far is bad: for a close polynomial's sum, or for the
folded tree. -/
def FoldKept (N m k : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ℕ → List EF) (n : ℕ) (W : List EF → EF)
    (pre : List (List EF × EF)) : Prop :=
  (∀ P, Close N m k xs a u P → SumcheckKept 2 (gSum n k W P) k pre)
    ∧ Lifts N m k xs a u (pre.map (·.2))

theorem foldKept_nil (N m k : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ℕ → List EF) (n : ℕ)
    (W : List EF → EF) : FoldKept N m k xs a u n W [] :=
  ⟨fun _ _ => sumcheckKept_nil _ _ _, lifts_nil N m k xs a u⟩

/-- **A challenge of the folding sumcheck** keeps this, outside twice the list plus the tree's
exceptions. -/
theorem fold_step {N m k : ℕ} {xs : ℕ → EF} {a ℓ e : ℕ} (hc : RoundCode N m xs a ℓ e)
    {u : ℕ → List EF} (hu : ∀ j < N, (u j).length = 2 ^ k) (n : ℕ) (W : List EF → EF)
    {pre : List (List EF × EF)} {coeffs : List EF} (hlen : coeffs.length = 2 + 1)
    (hA : FoldKept N m k xs a u n W pre) :
    ∃ S : Finset EF, S.card ≤ ℓ * 2 + e ∧
      ∀ c ∉ S, FoldKept N m k xs a u n W (pre ++ [(coeffs, c)]) := by
  classical
  obtain ⟨cl, hcl, hmem⟩ := hc.list k u
  obtain ⟨S₁, hS₁, hbad₁⟩ := exists_bad_all cl 2 (fun P c => Close N m k xs a u P →
    SumcheckKept 2 (gSum n k W P) k (pre ++ [(coeffs, c)])) fun P _ =>
      ⟨sumcheckBad 2 (gSum n k W P) (k - pre.length - 1) (sumcheckPoint pre) coeffs,
        card_sumcheckBad_le _ _ _ hlen.le, fun c hc hP => sumcheckKept_snoc (hA.1 P hP) hc⟩
  obtain ⟨S₂, hS₂, hbad₂⟩ := lifts_snoc hc hu hA.2
  refine ⟨S₁ ∪ S₂, (Finset.card_union_le _ _).trans (Nat.add_le_add
    (hS₁.trans (Nat.mul_le_mul_right _ hcl)) hS₂), fun c hc => ?_⟩
  rw [Finset.mem_union, not_or] at hc
  refine ⟨fun P hP => hbad₁ c hc.1 P (hmem P hP) hP, ?_⟩
  rw [List.map_append]
  exact hbad₂ c hc.2

/-- **After the folding**: the claim is not the sum of the folded weight times a polynomial
close to the folded tree. -/
theorem next_clause {N m k a n : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} (hn : n = k + m)
    {W : List EF → EF} (hW : Aff n W) {target value : EF} {rounds : List (List EF × EF)}
    (hne : ∀ P, Close N m k xs a u P →
      target ≠ cubeSum n fun y => W y * evalMultilinearByEvals P y)
    (hkept : FoldKept N m k xs a u n W rounds) (hl : rounds.length = k)
    (hclaim : sumcheckClaim target rounds = some value) {Q : List EF}
    (hQ : Close N m 0 xs a (fun j => bindAll (rounds.map (·.2)) (u j)) Q) :
    value ≠ cubeSum m fun y' =>
      W (rounds.map (·.2) ++ y') * evalMultilinearByEvals Q y' := by
  obtain ⟨P, hP, rfl⟩ := hkept.2 (by simp [hl]) Q (by
    rw [List.length_map, hl, Nat.sub_self]; exact hQ)
  have h := fold_claim hW (by omega) (hne P hP) (hkept.1 P hP) hl hclaim
  rw [show n - k = m by omega] at h
  intro e
  apply h
  rw [e]
  refine cubeSum_congr fun y' _ hy => ?_
  rw [evalML_bindAll _ _ _ (by rw [hP.1, List.length_map, hl, hy])]

/-! ## The weights after a round -/

theorem cum_zero_succ (fa : ℕ → ℕ) (j : ℕ) : cum fa 0 (j + 1) = cum fa 0 j + fa j := by
  rw [cum_succ, Nat.zero_add]

/-- The weights of the rounds so far with one more round's, at a point after the round's
challenges: the weights before the round and the round's, at the challenges and the point. -/
theorem wsum_step (fa : ℕ → ℕ) (fc cs y co : List EF) (stm : List SparseStatement)
    (rcs : List (List EF × List SparseStatement)) (hfc : fc.length = cum fa 0 rcs.length) :
    wsum fa 0 (fc ++ cs ++ y) (rcs ++ [(co, stm)])
      = wsum fa 0 (fc ++ (cs ++ y)) rcs + roundWeights (cs ++ y) co stm := by
  rw [wsum_snoc, List.append_assoc, ← hfc, List.drop_left]

/-- The verifier's last loop: the weights of all rounds. -/
theorem weights_forIn (fa : ℕ → ℕ) : ∀ (l : List (List EF × List SparseStatement))
    (ch : List EF) (w : EF) (r : ℕ),
    ∃ ch' : List EF, (forIn l (ch, w, r) fun x s =>
      if s.2.2 > 0 then
        (pure (ForInStep.yield (List.drop (fa (s.2.2 - 1)) s.1,
          s.2.1 + roundWeights (List.drop (fa (s.2.2 - 1)) s.1) x.1 x.2, s.2.2 + 1)) : VP _)
      else pure (ForInStep.yield (s.1, s.2.1 + roundWeights s.1 x.1 x.2, s.2.2 + 1)))
      = pure (ch', w + wsum fa r ch l, r + l.length)
  | [], ch, w, r => ⟨ch, by simp [wsum]⟩
  | x :: l, ch, w, r => by
    by_cases hr : r > 0
    · obtain ⟨ch', h⟩ := weights_forIn fa l (List.drop (fa (r - 1)) ch)
        (w + roundWeights (List.drop (fa (r - 1)) ch) x.1 x.2) (r + 1)
      refine ⟨ch', ?_⟩
      rw [List.forIn_cons]
      simp only [hr, ↓reduceIte, pure_bind]
      rw [h]
      simp only [wsum, hr, ↓reduceIte, List.length_cons]
      exact congrArg pure (Prod.ext rfl (Prod.ext (add_assoc _ _ _)
        (by show r + 1 + l.length = r + (l.length + 1); omega)))
    · obtain ⟨ch', h⟩ := weights_forIn fa l ch (w + roundWeights ch x.1 x.2) (r + 1)
      refine ⟨ch', ?_⟩
      rw [List.forIn_cons]
      simp only [hr, ↓reduceIte, pure_bind]
      rw [h]
      simp only [wsum, hr, ↓reduceIte, List.length_cons]
      exact congrArg pure (Prod.ext rfl (Prod.ext (add_assoc _ _ _)
        (by show r + 1 + l.length = r + (l.length + 1); omega)))

/-! ## The polynomial sent at the end -/

theorem evalUnivariate_headD {m : ℕ} {c : List EF} (hc : c.length = 2 ^ m) (x : EF) :
    evalUnivariate c ((expandFromUnivariate x m).headD 0)
      = evalMultilinearByEvals (evalsOf m c) (expandFromUnivariate x m) := by
  rw [evalML_evalsOf_expand m c x hc]
  cases m with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hc)
    simp [expandFromUnivariate, evalUnivariate]
  | succ m => rfl

/-- **The check of a query against the polynomial sent at the end** passes exactly where the
folded tree agrees with it. -/
theorem final_check_iff {N m lh : ℕ} {u : ℕ → List EF} {cs F : List EF} {j : ℕ} (hj : j < N)
    (hu : (u j).length = 2 ^ cs.length) (hF : F.length = 2 ^ m) :
    ((queryStmt lh m cs (u j) j).values.all fun v =>
        v.2 == evalUnivariate F ((queryStmt lh m cs (u j) j).point.headD 0)) = true
      ↔ j ∈ Agr N m 0 (domPt lh) (fun j => bindAll cs (u j)) (evalsOf m F) := by
  rw [mem_Agr, bindAll_eq_singleton cs _ hu, encLeaf_zero (length_evalsOf m F),
    ← evalUnivariate_headD hF]
  simp [queryStmt, hj]

/-- **The last sumcheck**: the last claim is not the weights times the polynomial sent, at the
challenges. -/
theorem final_claim {m : ℕ} {W : List EF → EF} (hW : Aff m W) {F : List EF} {value value' : EF}
    {rounds : List (List EF × EF)}
    (hne : value ≠ cubeSum m fun y => W y * evalMultilinearByEvals (evalsOf m F) y)
    (hkept : SumcheckKept 2 (gSum m m W (evalsOf m F)) m rounds) (hl : rounds.length = m)
    (hclaim : sumcheckClaim value rounds = some value') :
    value' ≠ W (rounds.map (·.2))
      * evalMultilinearByCoeffs F (rounds.map (·.2)).reverse := by
  have h := fold_claim hW le_rfl hne hkept hl hclaim
  rw [Nat.sub_self] at h
  simpa [cubeSum, evalML_evalsOf m F _ (show (rounds.map (·.2)).length = m by simp [hl])] using h

end LeanVM.Whir
