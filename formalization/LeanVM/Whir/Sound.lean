module

public import LeanVM.Whir.Round

@[expose] public section

/-!
# The opening is sound round by round

`opening_sound`: if no polynomial close to the committed word satisfies the statements, the
opening's first group of challenges escapes with at most the list's size times the number of
values, over the field, whatever follows the opening.

The hypotheses are a configuration's parameters (`Params`): for each round, the agreement that
makes a polynomial close to the round's tree, with the code's list size and its exceptions to
mutual correlated agreement at that agreement (`RoundCode`), and each group's bad challenges
being few against `ε`:

* the folding sumcheck's rounds, after their proof of work: twice the list plus the exceptions;
* the out-of-domain points: the pairs of the next list, times the points a pair agrees on to
  the power of the number of points;
* the queries, after their proof of work, with the next round's combination: all queries where
  a far polynomial agrees, plus the next list times the next round's values;
* the last sumcheck's rounds: 2.

The proof carries, round by round (`Inv`): no polynomial close to the round's tree both has the
claim as the sum of the weights so far times it, and satisfies the round's statements.
-/

namespace LeanVM.Whir

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

variable {ε : ℚ}

/-! ## The rounds' sizes -/

/-- The variables left at a round. -/
def nv (cfg : WhirConfig) (i : ℕ) : ℕ := cfg.numVariables - cum cfg.factorAt 0 i

/-- The logarithm of the domain at a round. -/
def logDom (cfg : WhirConfig) (i : ℕ) : ℕ :=
  cfg.numVariables + cfg.logInvRate
    - (if i = 0 then 0 else cfg.rsDomainInitialReductionFactor + (i - 1))

/-- The height of a round's tree. -/
def lh (cfg : WhirConfig) (i : ℕ) : ℕ := logDom cfg i - cfg.factorAt i

/-- The values of a round's statements, at most: the first round's are the commitment's
out-of-domain answers and the opening's `M`; a later round's, the out-of-domain answers and the
queries of the round before. -/
def cnt (cfg : WhirConfig) (M : ℕ) : ℕ → ℕ
  | 0 => cfg.commitmentOodSamples + M
  | i + 1 => cfg.rounds[i]!.oodSamples + cfg.rounds[i]!.numQueries

theorem nv_zero (cfg : WhirConfig) : nv cfg 0 = cfg.numVariables := by simp [nv, cum]

theorem nv_succ (cfg : WhirConfig) (i : ℕ) : nv cfg (i + 1) = nv cfg i - cfg.factorAt i := by
  rw [nv, nv, cum_zero_succ, Nat.sub_sub]

theorem logDom_succ (cfg : WhirConfig) (i : ℕ) :
    logDom cfg i - (if i = 0 then cfg.rsDomainInitialReductionFactor else 1)
      = logDom cfg (i + 1) := by
  unfold logDom
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp
  · have h0 : i ≠ 0 := by omega
    simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    omega

/-- **A configuration's parameters**: each round's agreement, list size and exceptions, for
which the round's code is as `RoundCode` says, and each group's bad challenges are few. -/
structure Params (cfg : WhirConfig) (ε : ℚ) where
  a : ℕ → ℕ
  ℓ : ℕ → ℕ
  e : ℕ → ℕ
  fold_le : ∀ i ≤ cfg.nRounds, cfg.factorAt i ≤ nv cfg i
  code : ∀ i ≤ cfg.nRounds, RoundCode (2 ^ lh cfg i) (nv cfg (i + 1)) (domPt (lh cfg i)) (a i)
    (ℓ i) (e i)
  ood_pos : ∀ i < cfg.nRounds, 0 < cfg.rounds[i]!.oodSamples
  queries_pos : ∀ i ≤ cfg.nRounds, 0 < cfg.rounds[i]!.numQueries
  hfold : ∀ i ≤ cfg.nRounds, powFrac cfg.rounds[i]!.foldingPowBits
    * (((ℓ i * 2 + e i : ℕ) : ℚ) / (Fintype.card EF : ℚ)) ≤ ε
  hood : ∀ i < cfg.nRounds, ((ℓ (i + 1)).choose 2 : ℚ)
    * (((2 ^ nv cfg (i + 1) - 1 : ℕ) : ℚ) / (Fintype.card EF : ℚ)) ^ cfg.rounds[i]!.oodSamples ≤ ε
  hquery : ∀ i < cfg.nRounds, powFrac cfg.rounds[i]!.queryPowBits
    * (((ℓ (i + 1) * (cfg.rounds[i]!.oodSamples + cfg.rounds[i]!.numQueries) : ℕ) : ℚ)
        / (Fintype.card EF : ℚ)
      + idxFrac (lh cfg i) (a i - 1) ^ cfg.rounds[i]!.numQueries) ≤ ε
  hlast : powFrac cfg.rounds[cfg.nRounds]!.queryPowBits
    * idxFrac (lh cfg cfg.nRounds) (a cfg.nRounds - 1) ^ cfg.rounds[cfg.nRounds]!.numQueries ≤ ε
  hfinal : (2 : ℚ) / (Fintype.card EF : ℚ) ≤ ε

variable {cfg : WhirConfig}

theorem Params.eps_nonneg (p : Params cfg ε) : 0 ≤ ε := le_trans (by positivity) p.hfinal

/-- What a round's combination escapes with: the list times the values. -/
noncomputable def bd (p : Params cfg ε) (M i : ℕ) : ℚ :=
  ((p.ℓ i * (cnt cfg M i + (if i = 0 then 0 else 1) - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ)

theorem bd_nonneg (p : Params cfg ε) (M i : ℕ) : 0 ≤ bd p M i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem bd_succ (p : Params cfg ε) (M i : ℕ) : bd p M (i + 1)
    = ((p.ℓ (i + 1) * (cfg.rounds[i]!.oodSamples + cfg.rounds[i]!.numQueries) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) := by
  simp [bd, cnt]

/-! ## The verifier's rounds -/

/-- The verifier's state between rounds: the variables left, the logarithm of the domain, the
claim, the statements, the commitment, the rounds' weights and the folding challenges. -/
abbrev St : Type :=
  ℕ × ℕ × EF × List SparseStatement × WhirCommitment × List (List EF × List SparseStatement)
    × List EF

/-- A round after its folding sumcheck. -/
def roundRestP (cfg : WhirConfig) (round : ℕ) (s : St) (gamma : EF) (x : List EF × EF) :
    VP (ForInStep St) := do
  requireP (decide (cfg.factorAt round ≤ s.1 ∧ cfg.factorAt round ≤ s.2.1))
  let newCommitment ← parseP (s.1 - cfg.factorAt round) cfg.rounds[round]!.oodSamples
  let stir ← whirQueriesP s.2.2.2.2.1.root (s.2.1 - cfg.factorAt round) cfg.rounds[round]!
    (round == 0) (cfg.factorAt round) (s.1 - cfg.factorAt round) x.1
  requireP (decide ((if round = 0 then cfg.rsDomainInitialReductionFactor else 1) ≤ s.2.1))
  pure (ForInStep.yield
    (s.1 - cfg.factorAt round, s.2.1 - if round = 0 then cfg.rsDomainInitialReductionFactor else 1,
      x.2, newCommitment.oodsConstraints ++ stir, newCommitment,
      s.2.2.2.2.2.1 ++
        [((combineWhirConstraints s.2.2.1 s.2.2.2.1 gamma (decide (round > 0))).2, s.2.2.2.1)],
      s.2.2.2.2.2.2 ++ x.1))

/-- A round of the verifier. -/
def whirRoundP (cfg : WhirConfig) (round : ℕ) (s : St) : VP (ForInStep St) := do
  duplexP
  let gamma ← sampleEFP
  let x ← verifySumcheckP
    (combineWhirConstraints s.2.2.1 s.2.2.2.1 gamma (decide (round > 0))).1
    (cfg.factorAt round) 2 cfg.rounds[round]!.foldingPowBits
  roundRestP cfg round s gamma x

/-- The last round after its folding sumcheck. -/
def finalRestP (cfg : WhirConfig) (s : St) (gamma : EF) (x : List EF × EF) : VP Unit := do
  requireP (decide (cfg.factorAt cfg.nRounds ≤ s.1 ∧ cfg.factorAt cfg.nRounds ≤ s.2.1))
  let finalCoeffs ← nextEFsP (2 ^ (s.1 - cfg.factorAt cfg.nRounds))
  let finalStir ← whirQueriesP s.2.2.2.2.1.root (s.2.1 - cfg.factorAt cfg.nRounds)
    cfg.rounds[cfg.nRounds]! (cfg.nRounds == 0) (cfg.factorAt cfg.nRounds)
    (s.1 - cfg.factorAt cfg.nRounds) x.1
  forIn finalStir PUnit.unit fun statement _ => do
    requireP (statement.values.all fun v =>
      v.2 == evalUnivariate finalCoeffs (statement.point.headD 0))
    pure (ForInStep.yield PUnit.unit)
  let x1 ← verifySumcheckP x.2 (s.1 - cfg.factorAt cfg.nRounds) 2 0
  let s' ← forIn
    (s.2.2.2.2.2.1 ++
      [((combineWhirConstraints s.2.2.1 s.2.2.2.1 gamma (decide (cfg.nRounds > 0))).2,
        s.2.2.2.1)])
    (s.2.2.2.2.2.2 ++ x.1 ++ x1.1, (0 : EF), 0) fun x s =>
      if s.2.2 > 0 then
        pure (ForInStep.yield (List.drop (cfg.factorAt (s.2.2 - 1)) s.1,
          s.2.1 + roundWeights (List.drop (cfg.factorAt (s.2.2 - 1)) s.1) x.1 x.2, s.2.2 + 1))
      else pure (ForInStep.yield (s.1, s.2.1 + roundWeights s.1 x.1 x.2, s.2.2 + 1))
  requireP (x1.2 == s'.2.1 * evalMultilinearByCoeffs finalCoeffs x1.1.reverse)

/-- The last round of the verifier. -/
def whirFinalP (cfg : WhirConfig) (s : St) : VP Unit := do
  duplexP
  let gamma ← sampleEFP
  let x ← verifySumcheckP
    (combineWhirConstraints s.2.2.1 s.2.2.2.1 gamma (decide (cfg.nRounds > 0))).1
    (cfg.factorAt cfg.nRounds) 2 cfg.rounds[cfg.nRounds]!.foldingPowBits
  finalRestP cfg s gamma x

theorem verifyWhirP_eq (cfg : WhirConfig) (c : WhirCommitment) (st : List SparseStatement) :
    verifyWhirP cfg c st = (do
      requireP (decide (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs
        ≤ cfg.numVariables))
      requireP (decide (cfg.subsequentFoldingFactor > 0))
      requireP (cfg.rounds.length == cfg.nRounds + 1)
      let s ← forIn (List.range' 0 cfg.nRounds)
        ((cfg.numVariables, cfg.numVariables + cfg.logInvRate, (0 : EF), c.oodsConstraints ++ st,
          c, [], []) : St) (whirRoundP cfg)
      whirFinalP cfg s) := by
  unfold verifyWhirP
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rfl

/-! ## Loops -/

/-- **A loop with an invariant on its state and history**: if each step, from a state the
invariant holds of, escapes with at most its bound when the rest does from every state the
invariant holds of next, the loop does. -/
theorem E_forIn_range_le {β : Type} (g : ℕ → β → VP (ForInStep β))
    (I : ℕ → β → List Ev → Prop) (b : ℕ → ℚ) (n : ℕ) {K : β → List Ev → View → ℚ}
    (hK1 : ∀ a h v, K a h v ≤ 1)
    (hstep : ∀ i < n, ∀ s h v (K' : ForInStep β → List Ev → View → ℚ), I i s h →
      (∀ r h v, K' r h v ≤ 1) →
      (∀ s' h' v', h <+: h' → I (i + 1) s' h' → K' (.yield s') h' v' ≤ b (i + 1)) →
      E ε (g i s) K' h v ≤ b i)
    (hfin : ∀ s h v, I n s h → K s h v ≤ b n) :
    ∀ (j i : ℕ), i + j = n → ∀ s h v, I i s h → E ε (forIn (List.range' i j) s g) K h v ≤ b i
  | 0, i, hij, s, h, v, hI => by
    obtain rfl : i = n := by omega
    rw [List.range'_zero, E_forIn_nil]
    exact hfin s h v hI
  | j + 1, i, hij, s, h, v, hI => by
    rw [List.range'_succ, E_forIn_cons]
    exact hstep i (by omega) s h v _ hI (loopK_le_one hK1) fun s' h' v' _ hI' =>
      E_forIn_range_le g I b n hK1 hstep hfin j (i + 1) (by omega) s' h' v' hI'

/-- A loop of tests: all of them. -/
theorem E_forIn_require {α : Type} (c : α → Bool) : ∀ (l : List α)
    (K : PUnit → List Ev → View → ℚ) (h : List Ev) (v : View),
    E ε (forIn l PUnit.unit fun x _ =>
      (do requireP (c x); pure (ForInStep.yield PUnit.unit) : VP (ForInStep PUnit))) K h v
      = if l.all c then K PUnit.unit h v else 0
  | [], K, h, v => by rw [E_forIn_nil]; simp
  | a :: l, K, h, v => by
    rw [E_forIn_cons, E_seq, E_requireP]
    by_cases ha : c a
    · simp only [ha, ↓reduceIte, E_pure, loopK, List.all_cons, Bool.true_and]
      exact E_forIn_require c l K h v
    · simp [ha]

/-! ## The invariant -/

/-- **What holds between rounds**: the state's sizes, and no polynomial close to the round's
tree both has the claim as the sum of the weights so far times it and satisfies the round's
statements. -/
def Inv (cfg : WhirConfig) (a : ℕ → ℕ) (M i : ℕ) (s : St) (h : List Ev) : Prop :=
  s.1 = nv cfg i ∧ s.2.1 = logDom cfg i ∧ s.2.2.2.2.2.2.length = cum cfg.factorAt 0 i ∧
  s.2.2.2.2.2.1.length = i ∧ (∀ st ∈ s.2.2.2.1, st.totalNumVariables = nv cfg i) ∧
  (rhsVals s.2.2.2.1).length ≤ cnt cfg M i ∧
  Aff (nv cfg i) (fun y => wsum cfg.factorAt 0 (s.2.2.2.2.2.2 ++ y) s.2.2.2.2.2.1) ∧
  (i = 0 → s.2.2.1 = 0 ∧ s.2.2.2.2.2.1 = []) ∧
  ∃ w, wordOf h s.2.2.2.2.1.root = some w ∧
    ∀ P, Close (2 ^ lh cfg i) (nv cfg (i + 1)) (cfg.factorAt i) (domPt (lh cfg i)) (a i)
        (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i)) P →
      ¬ ((cubeSum (nv cfg i) fun y =>
          wsum cfg.factorAt 0 (s.2.2.2.2.2.2 ++ y) s.2.2.2.2.2.1 * evalMultilinearByEvals P y)
            = s.2.2.1 ∧ ∀ st ∈ s.2.2.2.1, st.HoldsW P)

/-! ## A round's combination and folding -/

/-- **The combination and the folding sumcheck of a round.** They escape with at most the list
times the values, if what follows escapes nothing whenever the claim is not the sum of the
folded weights times any polynomial close to the folded tree. -/
theorem E_front (p : Params cfg ε) {M i : ℕ} (hi : i ≤ cfg.nRounds) {s : St} {h : List Ev}
    (hI : Inv cfg p.a M i s h) {β : Type} (f : EF → List EF × EF → VP β)
    {K : β → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1) (v : View)
    (hrest : ∀ (γ : EF) (sc : List EF) (value : EF) (h' : List Ev) (v' : View), h <+: h' →
      sc.length = cfg.factorAt i →
      Aff (nv cfg (i + 1)) (fun y => wsum cfg.factorAt 0 (s.2.2.2.2.2.2 ++ sc ++ y)
        (s.2.2.2.2.2.1 ++
          [((combineWhirConstraints s.2.2.1 s.2.2.2.1 γ (decide (i > 0))).2, s.2.2.2.1)])) →
      (∀ w, wordOf h s.2.2.2.2.1.root = some w → ∀ Q,
        Close (2 ^ lh cfg i) (nv cfg (i + 1)) 0 (domPt (lh cfg i)) (p.a i)
          (fun j => bindAll sc (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i) j)) Q →
        value ≠ cubeSum (nv cfg (i + 1)) fun y =>
          wsum cfg.factorAt 0 (s.2.2.2.2.2.2 ++ sc ++ y)
            (s.2.2.2.2.2.1 ++
              [((combineWhirConstraints s.2.2.1 s.2.2.2.1 γ (decide (i > 0))).2, s.2.2.2.1)])
            * evalMultilinearByEvals Q y) →
      E ε (f γ (sc, value)) K h' v' ≤ 0) :
    E ε (do
      duplexP
      let gamma ← sampleEFP
      let x ← verifySumcheckP
        (combineWhirConstraints s.2.2.1 s.2.2.2.1 gamma (decide (i > 0))).1
        (cfg.factorAt i) 2 cfg.rounds[i]!.foldingPowBits
      f gamma x) K h v ≤ bd p M i := by
  obtain ⟨cv, ld, tg, cons, com, rcs, fc⟩ := s
  obtain ⟨hcv, hld, hfc, hrcs, hnum, hcnt, hAff, hzero, w, hw, hcl⟩ := hI
  dsimp only at hcv hld hfc hrcs hnum hcnt hAff hzero hw hcl hrest ⊢
  have hk := p.fold_le i hi
  have hnv : nv cfg i = cfg.factorAt i + nv cfg (i + 1) := by rw [nv_succ]; omega
  have hb : (rhsVals cons).length + (if decide (i > 0) = true then 1 else 0) - 1
      ≤ cnt cfg M i + (if i = 0 then 0 else 1) - 1 := by
    by_cases h0 : i = 0
    · subst h0
      simpa using Nat.sub_le_sub_right hcnt 1
    · have hpos : 0 < i := Nat.pos_of_ne_zero h0
      simp only [gt_iff_lt, hpos, decide_true, ↓reduceIte, h0]
      omega
  have hprev : decide (i > 0) = false → ∀ P, tg = cubeSum (nv cfg i) fun y =>
      wsum cfg.factorAt 0 (fc ++ y) rcs * evalMultilinearByEvals P y := by
    intro hd P
    have h0 : i = 0 := by simpa using hd
    obtain ⟨rfl, rfl⟩ := hzero h0
    simp [wsum, cubeSum_zero]
  obtain ⟨S, hS, hbad⟩ := gamma_all (decide (i > 0)) ((p.code i hi).list _ _) hnum hb hprev hcl
  simp only [E_seq, E_duplexP]
  refine (Eavg_sampleEFP_le S le_rfl h
    (fun _ _ _ => E_le_one _ (fun _ _ _ => E_le_one _ hK1 _ _) _ _)
    fun γ h' v' hp hγ => ?_).trans ?_
  · have hAffγ : Aff (nv cfg i) (fun y => wsum cfg.factorAt 0 (fc ++ y) rcs
        + roundWeights y (combineWhirConstraints tg cons γ (decide (i > 0))).2 cons) :=
      hAff.add (roundWeights_aff hnum _)
    refine E_verifySumcheckPow
      (FoldKept (2 ^ lh cfg i) (nv cfg (i + 1)) (cfg.factorAt i) (domPt (lh cfg i)) (p.a i)
        (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i)) (nv cfg i)
        (fun y => wsum cfg.factorAt 0 (fc ++ y) rcs
          + roundWeights y (combineWhirConstraints tg cons γ (decide (i > 0))).2 cons))
      (p.ℓ i * 2 + p.e i) _ _ le_rfl (by rw [zero_add]; exact p.hfold i hi)
      (fun pre coeffs hA hlen => fold_step (p.code i hi)
        (fun j _ => length_tableOf _ _ _ _ _) _ _ hlen hA)
      (fun _ _ _ => E_le_one _ hK1 _ _) _ h' v' (foldKept_nil _ _ _ _ _ _ _ _)
      fun rounds value h'' v'' hp' hA hclaim hl _ => ?_
    have hW' : ∀ y, wsum cfg.factorAt 0 (fc ++ rounds.map (·.2) ++ y)
          (rcs ++ [((combineWhirConstraints tg cons γ (decide (i > 0))).2, cons)])
        = wsum cfg.factorAt 0 (fc ++ (rounds.map (·.2) ++ y)) rcs
          + roundWeights (rounds.map (·.2) ++ y)
            (combineWhirConstraints tg cons γ (decide (i > 0))).2 cons :=
      fun y => wsum_step _ _ _ _ _ _ _ (by rw [hfc, hrcs])
    refine hrest γ (rounds.map (·.2)) value h'' v'' (hp.trans hp') (by simp [hl]) ?_ ?_
    · simp only [hW']
      exact Aff.shift (k := cfg.factorAt i) (n := nv cfg (i + 1))
        (W := fun y => wsum cfg.factorAt 0 (fc ++ y) rcs
          + roundWeights y (combineWhirConstraints tg cons γ (decide (i > 0))).2 cons)
        (sc := rounds.map (·.2)) (by rw [← hnv]; exact hAffγ) (by rw [List.length_map, hl])
    · intro w' hw' Q hQ
      obtain rfl : w = w' := Option.some.inj (hw.symm.trans hw')
      simp only [hW']
      exact next_clause hnv hAffγ (hbad γ hγ) hA hl hclaim hQ
  · rw [zero_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hS) (Nat.cast_nonneg _)

theorem ite_zero_le {c : Prop} [Decidable c] {x b : ℚ} (hx : x ≤ b) (hb : 0 ≤ b) :
    (if c then x else 0) ≤ b := by
  split
  · exact hx
  · exact hb

/-! ## The polynomials close to a round's tree -/

/-- **The polynomials close to a round's tree**: a list of the size the round's code gives. -/
noncomputable def nearList (p : Params cfg ε) (i : ℕ) (hi : i ≤ cfg.nRounds) (w : Word) :
    List (List EF) :=
  Classical.choose ((p.code i hi).list (cfg.factorAt i)
    (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i)))

theorem length_nearList (p : Params cfg ε) (i : ℕ) (hi : i ≤ cfg.nRounds) (w : Word) :
    (nearList p i hi w).length ≤ p.ℓ i :=
  (Classical.choose_spec ((p.code i hi).list (cfg.factorAt i)
    (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i)))).1

theorem mem_nearList (p : Params cfg ε) (i : ℕ) (hi : i ≤ cfg.nRounds) (w : Word) {P : List EF}
    (hP : Close (2 ^ lh cfg i) (nv cfg (i + 1)) (cfg.factorAt i) (domPt (lh cfg i)) (p.a i)
      (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i)) P) : P ∈ nearList p i hi w :=
  (Classical.choose_spec ((p.code i hi).list (cfg.factorAt i)
    (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i)))).2 P hP

/-- A root committed to holds a word: the one first committed under it. -/
theorem wordOf_commit (h : List Ev) (root : List F) (word : Word) :
    wordOf (h ++ [Ev.commit root word]) root
      = some ((wordOf (h ++ [Ev.commit root word]) root).getD word) := by
  cases hw : wordOf h root with
  | some w' =>
    rw [wordOf_mono (h' := h ++ [Ev.commit root word]) (List.prefix_append _ _) hw]
    rfl
  | none =>
    have : wordOf (h ++ [Ev.commit root word]) root = some word := by
      rw [wordOf] at hw ⊢
      rw [List.findSome?_append, hw]
      simp
    rw [this]
    rfl

/-! ## A round -/

set_option maxHeartbeats 1600000 in
/-- **A round of the opening**: it escapes with at most the list times the values, if the rest
does from every state the invariant holds of. -/
theorem E_round (p : Params cfg ε) {M i : ℕ} (hi : i < cfg.nRounds) {s : St} {h : List Ev}
    (hI : Inv cfg p.a M i s h) (v : View) {K' : ForInStep St → List Ev → View → ℚ}
    (hK1 : ∀ r h v, K' r h v ≤ 1)
    (hK' : ∀ s' h' v', h <+: h' → Inv cfg p.a M (i + 1) s' h' →
      K' (.yield s') h' v' ≤ bd p M (i + 1)) :
    E ε (whirRoundP cfg i s) K' h v ≤ bd p M i := by
  classical
  refine E_front p hi.le hI (roundRestP cfg i s) hK1 v
    fun γ sc value h' v' hp hsc hAff' hclause => ?_
  obtain ⟨cv, ld, tg, cons, com, rcs, fc⟩ := s
  obtain ⟨hcv, hld, hfc, hrcs, hnum, hcnt, hAff, hzero, w, hw, hcl⟩ := hI
  dsimp only at hcv hld hfc hrcs hnum hcnt hAff hzero hw hcl hAff' hclause hK'
  subst hcv hld
  have hk' := p.fold_le (i + 1) hi
  have hnv' : nv cfg i - cfg.factorAt i = nv cfg (i + 1) := (nv_succ cfg i).symm
  have hlh' : logDom cfg i - cfg.factorAt i = lh cfg i := rfl
  have hlen' : cfg.factorAt (i + 1) + nv cfg (i + 1 + 1) = nv cfg (i + 1) := by
    rw [nv_succ cfg (i + 1)]; omega
  have hε0 := p.eps_nonneg
  unfold roundRestP
  simp only [E_seq, E_requireP, E_pure, hnv', hlh']
  split
  swap
  · exact le_rfl
  refine (E_parseP_good (nv cfg (i + 1)) (p.ood_pos i hi)
    (fun root word pts => (nearList p (i + 1) hi
      ((wordOf (h' ++ [Ev.commit root word]) root).getD word)).Pairwise
        fun Q Q' => ∃ x ∈ pts, x ∉ sepSet (nv cfg (i + 1)) Q Q')
    (fun _ _ _ => E_le_one _ (fun _ _ _ => ite_zero_le (hK1 _ _ _) zero_le_one) _ _)
    h' v' ?_ ?_).le
  · -- the out-of-domain points separate the next list
    intro root word _
    refine le_trans (le_of_eq ?_) ((avgList_pairwise_le (sepSet (nv cfg (i + 1)))
      (card_sepSet_le _) _ (nearList p (i + 1) hi
        ((wordOf (h' ++ [Ev.commit root word]) root).getD word))).trans
      (le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.choose_le_choose 2 (length_nearList p (i + 1) hi _)))
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) (p.hood i hi)))
    exact congrArg _ (funext fun pts => by congr)
  · -- the queries
    intro root word pts values h'' hr hlp hlv hp'' hgood
    have hw'' : wordOf (h'' ++ [Ev.read values]) com.root = some w :=
      wordOf_mono ((hp.trans ((List.prefix_append _ _).trans hp'')).trans
        (List.prefix_append _ _)) hw
    refine Eavg_whirQueriesP_le hε0 hw'' _ _ _ _ _ _ (p.queries_pos i hi.le)
      (missSet (2 ^ lh cfg i) (nv cfg (i + 1)) (domPt (lh cfg i)) (p.a i)
        (fun j => bindAll sc (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i) j))
        (fun Q => Close (2 ^ lh cfg (i + 1)) (nv cfg (i + 1 + 1)) (cfg.factorAt (i + 1))
            (domPt (lh cfg (i + 1))) (p.a (i + 1))
            (tableOf ((wordOf (h' ++ [Ev.commit root word]) root).getD word) (lh cfg (i + 1))
              (i + 1 == 0) (cfg.factorAt (i + 1))) Q
          ∧ ∀ st ∈ (⟨nv cfg (i + 1), root, pts, embedEF values⟩ :
            WhirCommitment).oodsConstraints, st.HoldsW Q))
      (card_missSet_le fun Q hQ => by rw [hQ.1.1, hlen'])
      (bd_nonneg p M (i + 1)) (by rw [bd_succ]; exact p.hquery i hi)
      (fun _ _ _ => ite_zero_le (hK1 _ _ _) zero_le_one) ?_
    intro idx h3 v3 hp3 hl hlt hex hok
    refine ite_zero_le ?_ (bd_nonneg _ _ _)
    refine hK' _ h3 v3
      (hp.trans ((List.prefix_append _ _).trans (hp''.trans ((List.prefix_append _ _).trans hp3))))
      ⟨rfl, logDom_succ cfg i, ?_, ?_, ?_, ?_, hAff', fun h0 => absurd h0 (Nat.succ_ne_zero i),
        _, wordOf_mono (hp''.trans ((List.prefix_append _ _).trans hp3))
          (wordOf_commit h' root word), ?_⟩
    · rw [List.length_append, hfc, hsc, cum_zero_succ]
    · rw [List.length_append, hrcs]
      rfl
    · intro st hst
      rcases List.mem_append.mp hst with h1 | h1
      · exact ood_numVars _ st h1
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
        rfl
    · rw [rhsVals_append, List.length_append,
        length_rhsVals_queries _ _ _ (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i)) idx, hl]
      exact Nat.add_le_add ((length_rhsVals_ood _).trans hlp.le) le_rfl
    · intro Q hQ ⟨hsum, hall⟩
      have hQlen : Q.length = 2 ^ nv cfg (i + 1) := by rw [hQ.1, hlen']
      by_cases hcf : Close (2 ^ lh cfg i) (nv cfg (i + 1)) 0 (domPt (lh cfg i)) (p.a i)
          (fun j => bindAll sc (tableOf w (lh cfg i) (i == 0) (cfg.factorAt i) j)) Q
      · exact hclause w hw Q hcf hsum.symm
      · obtain ⟨j, hj, hjG⟩ := hex
        apply hjG
        rw [missSet_eq (Q := Q) (fun Q₁ Q₂ h₁ h₂ => eq_of_sep hgood
            (mem_nearList p (i + 1) hi _ h₁.1) (mem_nearList p (i + 1) hi _ h₂.1)
            (by rw [h₁.1.1, hlen']) (by rw [h₂.1.1, hlen'])
            (ood_agree (c := ⟨nv cfg (i + 1), root, pts, embedEF values⟩)
              (by simp [length_embedEF, hlv, hlp]) (by rw [h₁.1.1, hlen'])
              (by rw [h₂.1.1, hlen']) h₁.2 h₂.2))
          ⟨hQ, fun st hst => hall st (List.mem_append_left _ hst)⟩ hcf]
        exact (query_holds_iff (hlt j hj) (by rw [length_tableOf, hsc]) hQlen).mp
          (hall _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))

/-! ## The last round -/

set_option maxHeartbeats 1600000 in
/-- **The last round of the opening**: it escapes with at most the list times the values. -/
theorem E_final (p : Params cfg ε) {M : ℕ} {s : St} {h : List Ev}
    (hI : Inv cfg p.a M cfg.nRounds s h) (v : View) {K : Unit → List Ev → View → ℚ}
    (hK1 : ∀ a h v, K a h v ≤ 1) :
    E ε (whirFinalP cfg s) K h v ≤ bd p M cfg.nRounds := by
  classical
  refine E_front p le_rfl hI (finalRestP cfg s) hK1 v
    fun γ sc value h' v' hp hsc hAff' hclause => ?_
  obtain ⟨cv, ld, tg, cons, com, rcs, fc⟩ := s
  obtain ⟨hcv, hld, hfc, hrcs, hnum, hcnt, hAff, hzero, w, hw, hcl⟩ := hI
  dsimp only at hcv hld hfc hrcs hnum hcnt hAff hzero hw hcl hAff' hclause
  subst hcv hld
  have hnv' : nv cfg cfg.nRounds - cfg.factorAt cfg.nRounds = nv cfg (cfg.nRounds + 1) :=
    (nv_succ cfg _).symm
  have hlh' : logDom cfg cfg.nRounds - cfg.factorAt cfg.nRounds = lh cfg cfg.nRounds := rfl
  have hε0 := p.eps_nonneg
  unfold finalRestP
  simp only [E_seq, E_requireP, hnv', hlh']
  split
  swap
  · exact le_rfl
  refine (E_nextEFsP (Nat.pow_pos (by norm_num)) fun values hlv => ?_).le
  have hF : (embedEF values).length = 2 ^ nv cfg (cfg.nRounds + 1) := by
    rw [length_embedEF, hlv]; omega
  have hw' : wordOf (h' ++ [Ev.read values]) com.root = some w :=
    wordOf_mono (hp.trans (List.prefix_append _ _)) hw
  refine Eavg_whirQueriesP_le hε0 hw' _ _ _ _ _ _ (p.queries_pos _ le_rfl)
    (missSet (2 ^ lh cfg cfg.nRounds) (nv cfg (cfg.nRounds + 1)) (domPt (lh cfg cfg.nRounds))
      (p.a cfg.nRounds)
      (fun j => bindAll sc
        (tableOf w (lh cfg cfg.nRounds) (cfg.nRounds == 0) (cfg.factorAt cfg.nRounds) j))
      (· = evalsOf (nv cfg (cfg.nRounds + 1)) (embedEF values)))
    (card_missSet_le fun Q hQ => by rw [hQ, length_evalsOf]) le_rfl
    (by rw [zero_add]; exact p.hlast)
    (fun _ _ _ => E_le_one _ (fun _ _ _ => E_le_one _ (fun _ _ _ => E_le_one _
      (fun _ _ _ => ite_zero_le (hK1 _ _ _) zero_le_one) _ _) _ _) _ _) ?_
  intro idx h3 v3 hp3 hl hlt hex hok
  rw [E_forIn_require]
  split
  swap
  · exact le_rfl
  next hall =>
  by_cases hcf : Close (2 ^ lh cfg cfg.nRounds) (nv cfg (cfg.nRounds + 1)) 0
      (domPt (lh cfg cfg.nRounds)) (p.a cfg.nRounds)
      (fun j => bindAll sc
        (tableOf w (lh cfg cfg.nRounds) (cfg.nRounds == 0) (cfg.factorAt cfg.nRounds) j))
      (evalsOf (nv cfg (cfg.nRounds + 1)) (embedEF values))
  · -- the polynomial sent is a folding of a close one: the last sumcheck
    have hne := hclause w hw _ hcf
    refine E_verifySumcheckPow
      (SumcheckKept 2 (gSum (nv cfg (cfg.nRounds + 1)) (nv cfg (cfg.nRounds + 1))
        (fun y => wsum cfg.factorAt 0 (fc ++ sc ++ y)
          (rcs ++ [((combineWhirConstraints tg cons γ (decide (cfg.nRounds > 0))).2, cons)]))
        (evalsOf (nv cfg (cfg.nRounds + 1)) (embedEF values))) (nv cfg (cfg.nRounds + 1)))
      2 0 value le_rfl (by rw [powFrac_zero, one_mul, zero_add]; exact_mod_cast p.hfinal)
      (fun pre coeffs hA hlen => ⟨sumcheckBad 2 _ (nv cfg (cfg.nRounds + 1) - pre.length - 1)
        (sumcheckPoint pre) coeffs, card_sumcheckBad_le _ _ _ hlen.le,
        fun c hc => sumcheckKept_snoc hA hc⟩)
      (fun _ _ _ => E_le_one _ (fun _ _ _ => ite_zero_le (hK1 _ _ _) zero_le_one) _ _)
      _ h3 v3 (sumcheckKept_nil _ _ _)
      fun rounds value' h4 v4 hp4 hA hclaim hlr _ => ?_
    obtain ⟨ch', hwl⟩ := weights_forIn cfg.factorAt
      (rcs ++ [((combineWhirConstraints tg cons γ (decide (cfg.nRounds > 0))).2, cons)])
      (fc ++ sc ++ rounds.map (·.2)) 0 0
    have hfc' := final_claim hAff' hne hA hlr hclaim
    dsimp only at hfc' ⊢
    rw [hwl, E_pure]
    dsimp only
    rw [zero_add, ite_eq_right fun e => hfc' (beq_iff_eq.mp e)]
  · -- it is not: a query falls where the folded tree differs from it
    exfalso
    obtain ⟨j, hj, hjG⟩ := hex
    apply hjG
    rw [missSet_eq (C := fun x => x = evalsOf (nv cfg (cfg.nRounds + 1)) (embedEF values))
      (fun _ _ h₁ h₂ => h₁.trans h₂.symm) rfl hcf]
    exact (final_check_iff (hlt j hj) (by rw [length_tableOf, hsc]) hF).mp
      (List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨j, hj, rfl⟩))

/-! ## The opening -/

theorem bd_zero (p : Params cfg ε) (M : ℕ) : bd p M 0
    = ((p.ℓ 0 * (cfg.commitmentOodSamples + M - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ) := by
  simp [bd, cnt]

/-- **The opening is sound round by round.** For a configuration with parameters, a word
committed under the root, and statements of the configuration's number of variables with at most
`M` values: if no polynomial close to the word satisfies the statements, the opening's first
group of challenges escapes with at most the list's size times the number of values, over the
field, whatever follows the opening. -/
theorem opening_sound (p : Params cfg ε) {root : List F} {oodPoints oodAnswers : List EF}
    {w : Word} {statements : List SparseStatement} {M : ℕ} (K : Unit → List Ev → View → ℚ)
    (h : List Ev) (v : View) (hpts : oodPoints.length = cfg.commitmentOodSamples)
    (hw : wordOf h root = some w) (hK1 : ∀ a h v, K a h v ≤ 1)
    (hst : ∀ st ∈ statements, st.totalNumVariables = cfg.numVariables)
    (hM : (rhsVals statements).length ≤ M)
    (hno : ∀ P, Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
        (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P → ¬ ∀ st ∈ statements, st.HoldsW P) :
    E ε (verifyWhirP cfg ⟨cfg.numVariables, root, oodPoints, oodAnswers⟩ statements) K h v
      ≤ ((p.ℓ 0 * (cfg.commitmentOodSamples + M - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ) := by
  rw [← bd_zero, verifyWhirP_eq]
  have hb0 := bd_nonneg p M 0
  simp only [E_seq, E_requireP]
  split_ifs
  on_goal 1 =>
    refine E_forIn_range_le (whirRoundP cfg) (Inv cfg p.a M) (bd p M) cfg.nRounds
      (K := fun s h v => E ε (whirFinalP cfg s) K h v) (fun _ _ _ => E_le_one _ hK1 _ _)
      (fun i hi s h v K' hI hK1' hK' => E_round p hi hI v hK1' hK')
      (fun s h v hI => E_final p hI v hK1) cfg.nRounds 0 (by omega) _ h v
      ⟨(nv_zero cfg).symm, by simp [logDom], by simp [cum], rfl, ?_, ?_, ?_,
        fun _ => ⟨rfl, rfl⟩, w, hw, fun P hP hc => hno P hP fun st hst =>
          hc.2 st (List.mem_append_right _ hst)⟩
    · intro st hst'
      rw [nv_zero]
      rcases List.mem_append.mp hst' with h1 | h1
      · exact ood_numVars _ st h1
      · exact hst st h1
    · rw [rhsVals_append, List.length_append]
      exact Nat.add_le_add ((length_rhsVals_ood _).trans hpts.le) hM
    · simpa [wsum] using Aff.const (nv cfg 0) 0
  all_goals exact hb0

end LeanVM.Whir
