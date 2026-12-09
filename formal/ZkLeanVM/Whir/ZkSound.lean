module

public import ZkLeanVM.Whir.ZkSteps
public import ZkLeanVM.Whir.Sound

@[expose] public section

/-!
# The hiding opening is sound round by round

`zk_opening_sound`: if no columns close to the committed tree satisfy the statement and the
pads' claim, the hiding opening's first challenge escapes with at most the list's size times the
number of values, over the field, whatever follows the opening.

The hypotheses are a configuration's parameters (`ZkParams`): for each oracle, the agreement
that makes columns close to its tree, with the code's list size and its exceptions to mutual
correlated agreement (`ColCode`); the same of the mask codes; and each group's bad challenges
being few against `ε`.

The proof carries, between code switches (`ZInv`): no polynomial close to the oracle's tree
folded at the batch's challenges, with polynomials close to the mask trees, satisfies the
verifier's relation.
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Air Polynomial

variable {ε : ℚ}

/-! ## A batch of masked sumcheck rounds -/

/-- **A batch.** If no columns close to the tree, with polynomials close to the mask trees,
satisfy the relation, the batch escapes nothing, what follows it escaping nothing whenever no
polynomial close to the folded tree, with polynomials close to the mask trees, satisfies the
batch's relation. -/
theorem E_batch {N D k m n a ℓ e : ℕ} {xs : ℕ → EF} (code : ColCode N D xs a ℓ e)
    {Nm Dm am ℓm : ℕ} {xm : ℕ → EF}
    (mlist : ∀ W u, ∃ cs : List (List EF[X]), cs.length ≤ ℓm ∧
      ∀ P, CClose Nm Dm W xm am u P → P ∈ cs)
    {u : ℕ → List EF} (hu : ∀ j < N, (u j).length = 2 ^ k) (hn : n = k + m)
    {trees : List MTree} {rel : Relation} (hξ : widths trees = rel.masks.length + k)
    (hW : Aff n fun y => tW rel.terms (rel.challenges ++ y))
    (hpre : ∀ P ξ, CClose N D (2 ^ k) xs a u P → MC Nm Dm xm am trees ξ →
      ¬ RelAt n rel (colTable m P) ξ)
    {bits : ℕ} (heps : ((ℓ * ℓm ^ trees.length : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hfold : powFrac bits
      * (((ℓ * ℓm ^ trees.length * 2 + e : ℕ) : ℚ) / (Fintype.card EF : ℚ)) ≤ ε)
    {K : Relation → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1) (h : List Ev) (v : View)
    (hrest : ∀ eps gammas value h' v', h <+: h' → gammas.length = k →
      (∀ Q ξ, CClose N D 1 xs a (fun j => bindAll gammas (u j)) Q → MC Nm Dm xm am trees ξ →
        ¬ RelAt m (batchRel rel eps k gammas value) (colTable m Q) ξ) →
      K (batchRel rel eps k gammas value) h' v' ≤ 0) :
    E ε (replayBatchP rel k bits) K h v = 0 := by
  classical
  obtain ⟨cl, hcl, hmemc⟩ := code.list (2 ^ k) u
  obtain ⟨ml, hml, hmemm⟩ := mc_list mlist trees
  have hT : (cl ×ˢ ml).length ≤ ℓ * ℓm ^ trees.length := by
    rw [List.length_product]
    exact Nat.mul_le_mul hcl hml
  unfold replayBatchP
  simp only [E_seq]
  refine E_nextEFP fun maskSum h1 hp1 => ?_
  obtain ⟨S, hS, hbad⟩ := exists_bad_all (cl ×ˢ ml) 1
    (fun c eps => CClose N D (2 ^ k) xs a u c.1 → MC Nm Dm xm am trees c.2 →
      eps * rel.target + maskSum ≠ cubeSum k (fun z =>
        gZ n k (fun y => tW rel.terms (rel.challenges ++ y)) (colTable m c.1) eps
          (c0 rel c.2 eps k) (padOf (c.2.drop rel.masks.length)) (z ++ [])))
    (fun c _ => by
      by_cases hc : CClose N D (2 ^ k) xs a u c.1 ∧ MC Nm Dm xm am trees c.2
      · obtain ⟨S, hS, hb⟩ := eps_bad (k := k) (by omega) (hpre c.1 c.2 hc.1 hc.2) maskSum
          (padOf (c.2.drop rel.masks.length))
        exact ⟨S, hS, fun eps he _ _ => hb eps he⟩
      · exact ⟨∅, by simp, fun _ _ h1 h2 => absurd ⟨h1, h2⟩ hc⟩)
  refine le_trans (Eavg_sampleEFP_le S le_rfl h1
    (fun _ _ _ => E_le_one _ (fun _ _ _ => E_le_one _ hK1 _ _) _ _)
    fun eps h2 v2 hp2 heps' => ?_) ?_
  · refine E_verifySumcheckPow
      (fun pre => (∀ P ξ, CClose N D (2 ^ k) xs a u P → MC Nm Dm xm am trees ξ →
          SumcheckKept 2 (gZ n k (fun y => tW rel.terms (rel.challenges ++ y)) (colTable m P) eps
            (c0 rel ξ eps k) (padOf (ξ.drop rel.masks.length))) k pre)
        ∧ CLifts N D k xs a u (pre.map (·.2)))
      (ℓ * ℓm ^ trees.length * 2 + e) bits _ le_rfl (by rw [zero_add]; exact hfold)
      (fun pre coeffs hA hlen => ?_) (fun _ _ _ => E_le_one _ hK1 _ _) k h2 v2
      ⟨fun _ _ _ _ => sumcheckKept_nil _ _ _, clifts_nil _ _ _ _ _ _⟩
      fun rounds value h3 v3 hp3 hA hclaim hl _ => ?_
    · obtain ⟨S1, hS1, hb1⟩ := exists_bad_all (cl ×ˢ ml) 2
        (fun c r => CClose N D (2 ^ k) xs a u c.1 → MC Nm Dm xm am trees c.2 →
          SumcheckKept 2 (gZ n k (fun y => tW rel.terms (rel.challenges ++ y)) (colTable m c.1)
            eps (c0 rel c.2 eps k) (padOf (c.2.drop rel.masks.length))) k
            (pre ++ [(coeffs, r)]))
        (fun c _ => by
          by_cases hc : CClose N D (2 ^ k) xs a u c.1 ∧ MC Nm Dm xm am trees c.2
          · exact ⟨sumcheckBad 2 _ (k - pre.length - 1) (sumcheckPoint pre) coeffs,
              card_sumcheckBad_le _ _ _ hlen.le,
              fun r hr _ _ => sumcheckKept_snoc (hA.1 _ _ hc.1 hc.2) hr⟩
          · exact ⟨∅, by simp, fun _ _ h1 h2 => absurd ⟨h1, h2⟩ hc⟩)
      obtain ⟨S2, hS2, hb2⟩ := clifts_snoc code hu hA.2
      refine ⟨S1 ∪ S2, (Finset.card_union_le _ _).trans
        (Nat.add_le_add (hS1.trans (Nat.mul_le_mul_right 2 hT)) hS2), fun r hr => ⟨?_, ?_⟩⟩
      · exact fun P ξ hP hξ' => hb1 r (fun hm => hr (Finset.mem_union_left _ hm)) (P, ξ)
          (List.mem_product.mpr ⟨hmemc P hP, hmemm ξ hξ'⟩) hP hξ'
      · have := hb2 r fun hm => hr (Finset.mem_union_right _ hm)
        simpa using this
    · have hgl : (rounds.map (·.2)).length = k := by rw [List.length_map, hl]
      show E ε (pure (batchRel rel eps k (rounds.map (·.2)) value)) _ h3 v3 ≤ 0
      rw [E_pure]
      refine hrest eps _ value h3 v3 (hp1.trans (hp2.trans hp3)) hgl fun Q ξ hQ hξ' => ?_
      obtain ⟨P, hP, hfoldP⟩ := hA.2 hgl.le Q (by rw [hgl, Nat.sub_self, pow_zero]; exact hQ)
      have hne := hbad eps heps' (P, ξ) (List.mem_product.mpr ⟨hmemc P hP, hmemm ξ hξ'⟩) hP hξ'
      have hTl : (colTable m P).length = 2 ^ n := by
        rw [length_colTable, hP.1, hn, pow_add]
      have hcl := batch_clause (show k ≤ n by omega) hW hTl
        (by rw [MC.length hξ', hξ]) hl hne (hA.1 P ξ hP hξ') hclaim
      rw [← hfoldP, (colTable_foldAll m _ 0 P (by rw [hP.1, hgl, Nat.add_zero])).1]
      rwa [show n - k = m by omega] at hcl
  · rw [zero_add]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hS.trans (by simpa using hT))
      (Nat.cast_nonneg _)).trans heps

/-! ## A configuration's parameters -/

/-- The columns' degrees are below this, at an oracle: its message's size once folded, and its
blinding. -/
def zD (cfg : WhirConfig) (i : ℕ) : ℕ := 2 ^ (cfg.oracle (i + 1)).vars + (cfg.oracle i).randomness

/-- The longest mask's covector. -/
def maskLen (cfg : WhirConfig) : ℕ :=
  ((cfg.rounds.take cfg.nRounds).map fun r => r.numQueries + r.oodSamples).foldl max zkWhirEll

/-- The mask polynomials' degrees are below this. -/
def maskDim (cfg : WhirConfig) : ℕ := maskLen cfg + cfg.maskQueries

/-- The masks committed by the end of a batch. -/
def maskCount (cfg : WhirConfig) : ℕ → ℕ
  | 0 => (cfg.oracle 0).fold
  | i + 1 => maskCount cfg i + (1 + (cfg.oracle (i + 1)).fold)

/-- **A configuration's parameters**: each oracle's agreement, list size and exceptions, the
mask codes', for which the codes are as `ColCode` says, and each group's bad challenges are
few. -/
structure ZkParams (cfg : WhirConfig) (ε : ℚ) where
  a : ℕ → ℕ
  ℓ : ℕ → ℕ
  e : ℕ → ℕ
  am : ℕ
  ℓm : ℕ
  em : ℕ
  fold_le : ∀ i ≤ cfg.nRounds, (cfg.oracle i).fold ≤ (cfg.oracle i).vars
  code : ∀ i ≤ cfg.nRounds, ColCode (2 ^ (cfg.oracle i).logHeight) (zD cfg i)
    (domPt (cfg.oracle i).logHeight) (a i) (ℓ i) (e i)
  mcode : ColCode (2 ^ cfg.maskLogDomain) (maskDim cfg) (domPt cfg.maskLogDomain) am ℓm em
  ood_pos : ∀ i < cfg.nRounds, 0 < (cfg.rounds.getD i default).oodSamples
  queries_pos : ∀ i ≤ cfg.nRounds, 0 < (cfg.oracle i).randomness
  maskQueries_pos : 0 < cfg.maskQueries
  heps : ∀ i ≤ cfg.nRounds, ((ℓ i * ℓm ^ (i + 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε
  hfold : ∀ i ≤ cfg.nRounds, powFrac (cfg.rounds.getD i default).foldingPowBits
    * (((ℓ i * ℓm ^ (i + 1) * 2 + e i : ℕ) : ℚ) / (Fintype.card EF : ℚ)) ≤ ε
  hood : ∀ i < cfg.nRounds, (((ℓ (i + 1) * ℓm).choose 2 : ℕ) : ℚ)
    * (((2 ^ (cfg.oracle (i + 1)).vars
          + ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) - 1 : ℕ) : ℚ)
        / (Fintype.card EF : ℚ)) ^ (cfg.rounds.getD i default).oodSamples ≤ ε
  hquery : ∀ i < cfg.nRounds, powFrac (cfg.rounds.getD i default).queryPowBits
    * (((ℓ (i + 1) * ℓm ^ (i + 2)
          * ((cfg.rounds.getD i default).oodSamples + (cfg.oracle i).randomness) : ℕ) : ℚ)
        / (Fintype.card EF : ℚ)
      + idxFrac (cfg.oracle i).logHeight (a i - 1) ^ (cfg.oracle i).randomness) ≤ ε
  hgamma : ((e cfg.nRounds + em + ℓ cfg.nRounds * ℓm : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε
  hbase : powFrac (cfg.rounds.getD cfg.nRounds default).queryPowBits
    * (((2 ^ cfg.maskLogDomain * (maskCount cfg cfg.nRounds - 1) : ℕ) : ℚ)
          / (Fintype.card EF : ℚ)
        + idxFrac cfg.maskLogDomain (am - 1) ^ cfg.maskQueries
      + idxFrac (cfg.oracle cfg.nRounds).logHeight (a cfg.nRounds - 1)
        ^ (cfg.oracle cfg.nRounds).randomness) ≤ ε
  hfinal : (2 : ℚ) / (Fintype.card EF : ℚ) ≤ ε

variable {cfg : WhirConfig}

theorem ZkParams.eps_nonneg (p : ZkParams cfg ε) : 0 ≤ ε := le_trans (by positivity) p.hfinal

theorem oracle_vars_split (p : ZkParams cfg ε) {i : ℕ} (hi : i ≤ cfg.nRounds) :
    (cfg.oracle i).vars = (cfg.oracle i).fold + (cfg.oracle (i + 1)).vars := by
  have := p.fold_le i hi
  rw [oracle_vars_succ]
  show _ = cfg.factorAt i + _
  have : (cfg.oracle i).fold = cfg.factorAt i := rfl
  omega

/-! ## What holds before and after a batch -/

/-- **Before a batch**: no columns close to the oracle's tree, with polynomials close to the
mask trees, satisfy the relation. -/
def ZPre (p : ZkParams cfg ε) (i : ℕ) (roots : List (List F × ℕ)) (rel : Relation)
    (root : List F) (h : List Ev) : Prop :=
  ∃ (w : Word) (trees : List MTree),
    wordOf h root = some w ∧ TreesOf cfg.maskLogDomain h roots trees ∧ trees.length = i + 1 ∧
    rel.masks.length + (cfg.oracle i).fold = maskCount cfg i ∧
    widths trees = maskCount cfg i ∧ (∀ u ∈ rel.masks, u.length ≤ maskLen cfg) ∧
    Aff (cfg.oracle i).vars (fun y => tW rel.terms (rel.challenges ++ y)) ∧
    ∀ P ξ, CClose (2 ^ (cfg.oracle i).logHeight) (zD cfg i) (2 ^ (cfg.oracle i).fold)
        (domPt (cfg.oracle i).logHeight) (p.a i)
        (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0)) P →
      MC (2 ^ cfg.maskLogDomain) (maskDim cfg) (domPt cfg.maskLogDomain) p.am trees ξ →
      ¬ RelAt (cfg.oracle i).vars rel (colTable (cfg.oracle (i + 1)).vars P) ξ

/-- **Between code switches**: no polynomial close to the oracle's tree folded at the batch's
challenges, with polynomials close to the mask trees, satisfies the relation. -/
def ZInv (p : ZkParams cfg ε) (i : ℕ) (s : ZSt) (h : List Ev) : Prop :=
  ∃ (w : Word) (trees : List MTree) (pre gammas : List EF),
    wordOf h s.2.2 = some w ∧ TreesOf cfg.maskLogDomain h s.1 trees ∧ trees.length = i + 1 ∧
    s.2.1.challenges = pre ++ gammas ∧ gammas.length = (cfg.oracle i).fold ∧
    s.2.1.masks.length = maskCount cfg i ∧ widths trees = maskCount cfg i ∧
    (∀ u ∈ s.2.1.masks, u.length ≤ maskLen cfg) ∧
    Aff (cfg.oracle (i + 1)).vars (fun y => tW s.2.1.terms (s.2.1.challenges ++ y)) ∧
    ∀ Q ξ, CClose (2 ^ (cfg.oracle i).logHeight) (zD cfg i) 1 (domPt (cfg.oracle i).logHeight)
        (p.a i) (fun j => bindAll gammas
          (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j)) Q →
      MC (2 ^ cfg.maskLogDomain) (maskDim cfg) (domPt cfg.maskLogDomain) p.am trees ξ →
      ¬ RelAt (cfg.oracle (i + 1)).vars s.2.1 (colTable (cfg.oracle (i + 1)).vars Q) ξ

theorem three_le_maskLen (cfg : WhirConfig) : zkWhirEll ≤ maskLen cfg := (le_foldl_max _ _).1

theorem length_powers (x : EF) (n : ℕ) : (powers x n).length = n := by simp [powers]

/-- **A batch of the opening**: it escapes nothing, what follows it escaping nothing from every
state the invariant holds of. -/
theorem E_zkBatch (p : ZkParams cfg ε) {i : ℕ} (hi : i ≤ cfg.nRounds)
    {roots : List (List F × ℕ)} {rel : Relation} {root : List F} {h : List Ev}
    (hpre : ZPre p i roots rel root h) {K : Relation → List Ev → View → ℚ}
    (hK1 : ∀ a h v, K a h v ≤ 1) (v : View)
    (hrest : ∀ rel' h' v', h <+: h' → ZInv p i (roots, rel', root) h' → K rel' h' v' ≤ 0) :
    E ε (replayBatchP rel (cfg.oracle i).fold (cfg.rounds.getD i default).foldingPowBits) K h v
      = 0 := by
  obtain ⟨w, trees, hw, htr, htl, hml, hwd, hmlen, hAff, hcl⟩ := hpre
  have hn := oracle_vars_split p hi
  refine E_batch (p.code i hi) p.mcode.list (fun j _ => length_zkTable _ _ _ _ _) hn
    (by omega) hAff hcl (by rw [htl]; exact p.heps i hi) (by rw [htl]; exact p.hfold i hi) hK1 h v
    fun eps gammas value h' v' hp hgl hpost => ?_
  refine hrest _ h' v' hp ⟨w, trees, rel.challenges, gammas, wordOf_mono hp hw, htr.mono hp, htl,
    rfl, hgl, ?_, hwd, ?_, ?_, hpost⟩
  · simp only [batchRel, List.length_append, List.length_map]
    omega
  · intro u hu
    simp only [batchRel] at hu
    rcases List.mem_append.mp hu with h1 | h1
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp h1
      rw [List.length_map]
      exact hmlen u' hu'
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp h1
      rw [length_powers]
      exact three_le_maskLen cfg
  · have hsh := (Aff.shift (k := (cfg.oracle i).fold) (n := (cfg.oracle (i + 1)).vars)
      (by rw [← hn]; exact hAff) hgl).mul_const eps
    have e : (fun y => tW (batchRel rel eps (cfg.oracle i).fold gammas value).terms
        ((batchRel rel eps (cfg.oracle i).fold gammas value).challenges ++ y))
        = fun y => tW rel.terms (rel.challenges ++ (gammas ++ y)) * eps := by
      funext y
      simp only [batchRel]
      rw [tW_scale, List.append_assoc, mul_comm]
    rw [e]
    exact hsh

/-! ## A code switch -/

/-- What a candidate for the new oracle and its mask stand for at the old oracle: the message's
polynomial, and the mask's first coefficients above it. -/
noncomputable def swCand (m m' k : ℕ) (c : List EF[X] × List EF[X]) : EF[X] :=
  swPoly m (colTable m' c.1) (c.2.getD 0 0) k

theorem slots_le_maskLen (hrl : cfg.rounds.length = cfg.nRounds + 1) {i : ℕ}
    (hi : i < cfg.nRounds) :
    (cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples ≤ maskLen cfg := by
  refine (le_foldl_max _ _).2 _ (List.mem_map.mpr ⟨cfg.rounds.getD i default, ?_, rfl⟩)
  rw [List.mem_take_iff_getElem]
  exact ⟨i, by omega, by simp [List.getD_eq_getElem?_getD, show i < cfg.rounds.length by omega]⟩

theorem length_sw_fold (m M skip : ℕ) (nu : EF) : ∀ (answers : List (EF × EF × ℕ))
    (st : List EF × List Term × EF × EF), (∀ x ∈ answers, x.2.2 ≤ M) → st.1.length = M →
    (answers.foldl (swStep m M skip nu) st).1.length = M
  | [], _, _, h => h
  | x :: answers, st, hs, h => by
    rw [List.foldl_cons]
    refine length_sw_fold m M skip nu answers _ (fun y hy => hs y (List.mem_cons_of_mem _ hy)) ?_
    have := hs x List.mem_cons_self
    simp only [swStep, List.length_zipWith, List.length_append, length_geometric,
      List.length_replicate, h]
    omega

theorem terms_sw_fold (m M skip : ℕ) (nu : EF) (Pt : Term → Prop)
    (hP : ∀ pt coeff, Pt ⟨0, 0, pt, false, coeff, skip⟩) : ∀ (answers : List (EF × EF × ℕ))
    (st : List EF × List Term × EF × EF), (∀ t ∈ st.2.1, Pt t) →
    ∀ t ∈ (answers.foldl (swStep m M skip nu) st).2.1, Pt t
  | [], _, h => h
  | x :: answers, st, h => by
    rw [List.foldl_cons]
    refine terms_sw_fold m M skip nu Pt hP answers _ fun t ht => ?_
    rcases List.mem_append.mp ht with h1 | h1
    · exact h t h1
    · rw [List.mem_singleton.mp h1]
      exact hP _ _

/-- Terms of points, after the challenges so far: affine in each coordinate. -/
theorem aff_terms {m : ℕ} {ch : List EF} : ∀ terms : List Term,
    (∀ t ∈ terms, t.skip = ch.length ∧ t.selectorVars = 0 ∧ t.isNext = false) →
    Aff m fun y => tW terms (ch ++ y)
  | [], _ => by simpa [tW] using Aff.const m 0
  | t :: terms, h => by
    have ih := aff_terms (m := m) terms fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨h1, h2, h3⟩ := h t List.mem_cons_self
    have e : (fun y => tW (t :: terms) (ch ++ y))
        = fun y => t.coeff * eqPoly t.point y + tW terms (ch ++ y) := by
      funext y
      rw [tW_cons, h1, List.drop_left]
      simp [Term.evaluate, h2, h3, eqAtIndex, prod_eq]
    rw [e]
    exact Aff.add (fun pre suf _ => by
      obtain ⟨u, v, huv⟩ := eqPoly_affine t.point pre suf
      exact ⟨t.coeff * u, t.coeff * v, fun c => by rw [huv]; ring⟩) ih

theorem getD_take_drop (ξ : List EF[X]) (W k : ℕ) :
    ((ξ.drop W).take (1 + k)).getD 0 0 = ξ.getD W 0 := by
  simp [List.getD_eq_getElem?_getD]

set_option maxHeartbeats 3200000 in
/-- **A code switch and its batch**: they escape nothing, if the rest does from every state the
invariant holds of. -/
theorem E_switch (p : ZkParams cfg ε) {i : ℕ} (hi : i < cfg.nRounds)
    (hrl : cfg.rounds.length = cfg.nRounds + 1) {s : ZSt} {h : List Ev} (hI : ZInv p i s h)
    (v : View) {K' : ForInStep ZSt → List Ev → View → ℚ} (hK1 : ∀ r h v, K' r h v ≤ 1)
    (hK' : ∀ s' h' v', h <+: h' → ZInv p (i + 1) s' h' → K' (.yield s') h' v' ≤ 0) :
    E ε (zkSwitchP cfg i s) K' h v ≤ 0 := by
  classical
  obtain ⟨roots, rel, root⟩ := s
  obtain ⟨w, trees, pre, gammas, hw, htr, htl, hch, hgl, hml, hwd, hmlen, hAff, hpost⟩ := hI
  dsimp only at hw htr hch hml hmlen hAff hpost
  have hε0 := p.eps_nonneg
  have hm := oracle_vars_split p (Nat.succ_le_of_lt hi)
  have hslots := slots_le_maskLen hrl hi
  have hlast : lastN rel.challenges (cfg.oracle i).fold = gammas := by
    rw [hch, ← hgl]
    exact lastN_append _ _
  unfold zkSwitchP
  dsimp only
  rw [E_seq, hlast]
  refine (E_rootP fun newRoot word _ => ?_).le
  refine le_trans (avg_le fun r => le_of_eq ?_) hε0
  rw [E_seq]
  refine E_rootP fun mroot mword _ => ?_
  obtain ⟨w', hw'⟩ : ∃ w', wordOf (h ++ [Ev.commit newRoot word]) newRoot = some w' :=
    ⟨_, wordOf_commit h newRoot word⟩
  obtain ⟨wm', hwm'⟩ : ∃ wm', wordOf (h ++ [Ev.commit newRoot word] ++ [Ev.commit mroot mword])
      mroot = some wm' := ⟨_, wordOf_commit _ mroot mword⟩
  obtain ⟨h2, hh2⟩ : ∃ h2, h2 = h ++ [Ev.commit newRoot word] ++ [Ev.commit mroot mword] :=
    ⟨_, rfl⟩
  rw [← hh2] at hwm' ⊢
  have hp2 : h <+: h2 := by
    rw [hh2, List.append_assoc]
    exact List.prefix_append _ _
  have hw'2 : wordOf h2 newRoot = some w' :=
    wordOf_mono (by rw [hh2]; exact List.prefix_append _ _) hw'
  obtain ⟨cl, hcl, hmemc⟩ := (p.code (i + 1) hi).list (2 ^ (cfg.oracle (i + 1)).fold)
    (zkTable w' (cfg.oracle (i + 1)).logHeight (2 ^ (cfg.oracle (i + 1)).fold) (i + 1 == 0))
  obtain ⟨ml1, hml1, hmemm1⟩ := p.mcode.list (1 + (cfg.oracle (i + 1)).fold) (zkTable wm' cfg.maskLogDomain (1 + (cfg.oracle (i + 1)).fold) false)
  simp only [Eavg_seq]
  -- the out-of-domain points separate the candidates
  refine le_trans (Eavg_sampleEFsP_le (p.ood_pos i hi)
    (fun pts => if (cl ×ˢ ml1).Pairwise (fun c c' => ∃ x ∈ pts,
        x ∉ psep (swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) c) (swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) c')) then (0 : ℚ) else 1)
    h2 fun rhos h3 v3 hp3 hlr => ?_) ?_
  swap
  · refine le_trans (le_of_eq ?_) ((avgList_pairwise_le
      (fun c c' => psep (swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) c) (swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) c'))
      (D := 2 ^ (cfg.oracle (i + 1)).vars + ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) - 1)
      (fun c c' => card_psep_le (degree_swPoly_lt _ _ _ _) (degree_swPoly_lt _ _ _ _))
      (cfg.rounds.getD i default).oodSamples (cl ×ˢ ml1)).trans
      (le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.choose_le_choose 2 (by
          rw [List.length_product]
          exact Nat.mul_le_mul hcl hml1)))
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) (p.hood i hi)))
    exact congrArg _ (funext fun pts => by congr)
  split
  swap
  · exact E_le_one _ hK1 _ _
  next hgood =>
  rw [E_seq]
  refine (E_nextEFsP (p.ood_pos i hi) fun values hlv => ?_).le
  have hla : (embedEF values).length = (cfg.rounds.getD i default).oodSamples := by
    rw [length_embedEF, hlv]
    omega
  simp only [Eavg_seq]
  refine Eavg_checkPow_le hε0 _ (p.hquery i hi) _ fun h5 hp5 => ?_
  have hκ0 : (0 : ℚ) ≤ ((p.ℓ (i + 1) * p.ℓm ^ (i + 2) * ((cfg.rounds.getD i default).oodSamples + (cfg.oracle i).randomness) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine Eavg_require_le (add_nonneg hκ0 (pow_nonneg (idxFrac_nonneg _ _) _)) fun _ => ?_
  have hp05 : h <+: h5 := hp2.trans (hp3.trans ((List.prefix_append _ _).trans hp5))
  have hp25 : h2 <+: h5 := hp3.trans ((List.prefix_append _ _).trans hp5)
  have huniq : ∀ Q Q', (fun Q => ∃ c ∈ cl ×ˢ ml1, (∀ x ∈ rhos.zip (embedEF values), (swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) c).eval x.1 = x.2) ∧ Q = swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars (cfg.oracle i).randomness c) Q → (fun Q => ∃ c ∈ cl ×ˢ ml1, (∀ x ∈ rhos.zip (embedEF values), (swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) c).eval x.1 = x.2) ∧ Q = swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars (cfg.oracle i).randomness c) Q' → Q = Q' := by
    rintro _ _ ⟨c, hc, hag, rfl⟩ ⟨c', hc', hag', rfl⟩
    refine swPoly_mono (Nat.le_add_right _ _) (eq_of_psep (swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples)) hgood hc hc'
      fun x hx => ?_)
    obtain ⟨y, hy⟩ := exists_zip_of_mem (hlr.trans hla.symm) hx
    rw [hag _ hy, hag' _ hy]
  simp only [Eavg_seq]
  refine Eavg_sampleInRangeP_le (p.queries_pos i hi.le) _
    (cmiss (2 ^ (cfg.oracle i).logHeight) (zD cfg i) (domPt (cfg.oracle i).logHeight) (p.a i) (fun j => bindAll gammas (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j)) (fun Q => ∃ c ∈ cl ×ˢ ml1, (∀ x ∈ rhos.zip (embedEF values), (swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) c).eval x.1 = x.2) ∧ Q = swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars (cfg.oracle i).randomness c))
    (card_cmiss_le fun Q hQ => by
      obtain ⟨c, _, _, rfl⟩ := hQ
      exact degree_swPoly_lt _ _ _ _)
    hκ0 h5 (fun _ _ _ => E_le_one _ hK1 _ _) fun idx h6 v6 hp6 hl hlt hex => ?_
  have hp06 : h <+: h6 := hp05.trans hp6
  rw [E_seq, E_readFoldedRowsP (wordOf_mono hp06 hw)]
  refine ite_zero_le ?_ hκ0
  rw [E_seq, E_duplexP]
  simp only [Eavg_seq]
  -- the candidates for the new oracle and all the masks
  obtain ⟨ml, hmll, hmemm⟩ := mc_list p.mcode.list (trees ++ [(zkTable wm' cfg.maskLogDomain (1 + (cfg.oracle (i + 1)).fold) false, 1 + (cfg.oracle (i + 1)).fold)])
  have hsl : ∀ x ∈ (swAnswers (cfg.oracle i).logHeight ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) (cfg.oracle i).randomness rhos (embedEF values) idx (idx.map fun j => evalMultilinearByEvals (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j) gammas)), x.2.2 ≤ ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) := slots_swAnswers (Nat.le_add_right _ _)
  have hal : (swAnswers (cfg.oracle i).logHeight ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) (cfg.oracle i).randomness rhos (embedEF values) idx (idx.map fun j => evalMultilinearByEvals (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j) gammas)).length = (cfg.rounds.getD i default).oodSamples + (cfg.oracle i).randomness := by
    rw [length_swAnswers, hlr, hla, hl, List.length_map, hl, Nat.min_self, Nat.min_self]
  obtain ⟨S, hS, hbad⟩ := exists_bad_all (cl ×ˢ ml) ((cfg.rounds.getD i default).oodSamples + (cfg.oracle i).randomness)
    (fun c nu => CClose (2 ^ (cfg.oracle (i + 1)).logHeight) (zD cfg (i + 1)) (2 ^ (cfg.oracle (i + 1)).fold) (domPt (cfg.oracle (i + 1)).logHeight) (p.a (i + 1)) (zkTable w' (cfg.oracle (i + 1)).logHeight (2 ^ (cfg.oracle (i + 1)).fold) (i + 1 == 0)) c.1 → MC (2 ^ cfg.maskLogDomain) (maskDim cfg) (domPt cfg.maskLogDomain) p.am (trees ++ [(zkTable wm' cfg.maskLogDomain (1 + (cfg.oracle (i + 1)).fold) false, 1 + (cfg.oracle (i + 1)).fold)]) c.2 →
      ¬ RelAt (cfg.oracle (i + 1)).vars (swRel rel ((swAnswers (cfg.oracle i).logHeight ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) (cfg.oracle i).randomness rhos (embedEF values) idx (idx.map fun j => evalMultilinearByEvals (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j) gammas)).foldl (swStep (cfg.oracle (i + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) rel.challenges.length nu)
        (List.replicate ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) 0, [], rel.target, nu))) (colTable (cfg.oracle (i + 1 + 1)).vars c.1) c.2)
    (fun c _ => by
      by_cases hc : CClose (2 ^ (cfg.oracle (i + 1)).logHeight) (zD cfg (i + 1)) (2 ^ (cfg.oracle (i + 1)).fold) (domPt (cfg.oracle (i + 1)).logHeight) (p.a (i + 1)) (zkTable w' (cfg.oracle (i + 1)).logHeight (2 ^ (cfg.oracle (i + 1)).fold) (i + 1 == 0)) c.1 ∧ MC (2 ^ cfg.maskLogDomain) (maskDim cfg) (domPt cfg.maskLogDomain) p.am (trees ++ [(zkTable wm' cfg.maskLogDomain (1 + (cfg.oracle (i + 1)).fold) false, 1 + (cfg.oracle (i + 1)).fold)]) c.2
      swap
      · exact ⟨∅, by simp, fun _ _ h1 h2 => absurd ⟨h1, h2⟩ hc⟩
      obtain ⟨hξa, hξb⟩ := MC.append hc.2
      have hT : (colTable (cfg.oracle (i + 1 + 1)).vars c.1).length = 2 ^ (cfg.oracle (i + 1)).vars := by
        rw [length_colTable, hc.1.1, ← pow_add, ← hm]
      have hξl : rel.masks.length ≤ c.2.length := by
        rw [MC.length hc.2, widths_append, hwd, hml]
        omega
      refine (switch_bad hT rel hξl (swAnswers (cfg.oracle i).logHeight ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) (cfg.oracle i).randomness rhos (embedEF values) idx (idx.map fun j => evalMultilinearByEvals (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j) gammas)) hsl fun ⟨hrel, hans⟩ => ?_).imp fun S hS =>
        ⟨hS.1.trans hal.le, fun nu hnu _ _ => hS.2 nu hnu⟩
      have hs0 : ((c.2.drop (widths trees)).take (1 + (cfg.oracle (i + 1)).fold)).getD 0 0
          = c.2.getD rel.masks.length 0 := by
        rw [getD_take_drop, hwd, ← hml]
      have hcm : (c.1, (c.2.drop (widths trees)).take (1 + (cfg.oracle (i + 1)).fold)) ∈ cl ×ˢ ml1 :=
        List.mem_product.mpr ⟨hmemc _ hc.1, hmemm1 _ hξb.1⟩
      have hCQ : (fun Q => ∃ c ∈ cl ×ˢ ml1, (∀ x ∈ rhos.zip (embedEF values), (swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) c).eval x.1 = x.2) ∧ Q = swCand (cfg.oracle (i + 1)).vars (cfg.oracle (i + 1 + 1)).vars (cfg.oracle i).randomness c) (swPoly (cfg.oracle (i + 1)).vars (colTable (cfg.oracle (i + 1 + 1)).vars c.1) (c.2.getD rel.masks.length 0) (cfg.oracle i).randomness) :=
        ⟨_, hcm, fun x hx => by
          have := hans (x.1, x.2, ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples)) (mem_swAnswers_ood hx)
          rw [swCand, hs0]
          exact this, by rw [swCand, hs0]⟩
      by_cases hcf : CClose (2 ^ (cfg.oracle i).logHeight) (zD cfg i) 1 (domPt (cfg.oracle i).logHeight) (p.a i) (fun j => bindAll gammas (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j))
          [swPoly (cfg.oracle (i + 1)).vars (colTable (cfg.oracle (i + 1 + 1)).vars c.1) (c.2.getD rel.masks.length 0) (cfg.oracle i).randomness]
      · refine hpost _ _ hcf hξa ?_
        rw [colTable_singleton, unInv_swPoly hT]
        unfold RelAt at hrel ⊢
        rw [hwd, ← hml, mdot_take]
        exact hrel
      · obtain ⟨j, hj, hjG⟩ := hex
        apply hjG
        rw [cmiss_eq huniq hCQ hcf]
        refine (mem_CAgr_single (hlt j hj) (bindAll_eq_singleton _ _
          (by rw [length_zkTable, hgl]))).mpr ?_
        exact (hans (domPt (cfg.oracle i).logHeight j, _, (cfg.oracle i).randomness) (mem_swAnswers_query _ hj)).symm)
  refine le_trans (Eavg_sampleEFP_le S le_rfl h6 (fun _ _ _ => E_le_one _ hK1 _ _)
    fun nu h7 v7 hp7 hnu => ?_) ?_
  swap
  · rw [zero_add]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (hS.trans (Nat.mul_le_mul_right _ ?_))
    rw [List.length_product]
    refine Nat.mul_le_mul hcl (hmll.trans (le_of_eq ?_))
    rw [List.length_append, htl]
    rfl
  have hp07 : h <+: h7 := hp06.trans hp7
  have hp27 : h2 <+: h7 := hp25.trans (hp6.trans hp7)
  have hfi := forIn_pure_foldl (swStep (cfg.oracle (i + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) rel.challenges.length nu)
    (fun x st => (pure (ForInStep.yield (swStep (cfg.oracle (i + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) rel.challenges.length nu st x)) :
      VP (ForInStep (List EF × List Term × EF × EF)))) (fun _ _ => rfl)
  rw [hfi, pure_bind, E_seq]
  refine (E_zkBatch p (Nat.succ_le_of_lt hi) (roots := roots ++ [(mroot, 1 + (cfg.oracle (i + 1)).fold)])
    (root := newRoot) ⟨w', trees ++ [(zkTable wm' cfg.maskLogDomain (1 + (cfg.oracle (i + 1)).fold) false, 1 + (cfg.oracle (i + 1)).fold)], wordOf_mono hp27 hw'2,
      ((htr.mono hp07).snoc (wordOf_mono hp27 hwm') _), by rw [List.length_append, htl]; rfl,
      ?_, ?_, ?_, ?_, fun P ξ hP hξ => hbad nu hnu (P, ξ)
        (List.mem_product.mpr ⟨hmemc P hP, hmemm ξ hξ⟩) hP hξ⟩
    (fun _ _ _ => E_le_one _ hK1 _ _) v7 fun rel' h8 v8 hp8 hinv => ?_).le
  · show (rel.masks ++ [_]).length + _ = maskCount cfg i + (1 + _)
    rw [List.length_append, hml]
    simp only [List.length_cons, List.length_nil, Nat.succ_eq_add_one]
    omega
  · show _ = maskCount cfg i + (1 + _)
    rw [widths_append, hwd]
    simp [widths]
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h1
    · exact hmlen u h1
    · rw [List.mem_singleton.mp h1, length_sw_fold _ _ _ _ _ _ hsl (List.length_replicate ..)]
      exact hslots
  · have e : (fun y => tW (swRel rel ((swAnswers (cfg.oracle i).logHeight ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) (cfg.oracle i).randomness rhos (embedEF values) idx (idx.map fun j => evalMultilinearByEvals (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j) gammas)).foldl (swStep (cfg.oracle (i + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) rel.challenges.length nu)
          (List.replicate ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) 0, [], rel.target, nu))).terms
          ((swRel rel ((swAnswers (cfg.oracle i).logHeight ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) (cfg.oracle i).randomness rhos (embedEF values) idx (idx.map fun j => evalMultilinearByEvals (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j) gammas)).foldl (swStep (cfg.oracle (i + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) rel.challenges.length nu)
          (List.replicate ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) 0, [], rel.target, nu))).challenges ++ y))
        = fun y => tW rel.terms (rel.challenges ++ y)
          + tW ((swAnswers (cfg.oracle i).logHeight ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) (cfg.oracle i).randomness rhos (embedEF values) idx (idx.map fun j => evalMultilinearByEvals (zkTable w (cfg.oracle i).logHeight (2 ^ (cfg.oracle i).fold) (i == 0) j) gammas)).foldl (swStep (cfg.oracle (i + 1)).vars ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) rel.challenges.length nu)
            (List.replicate ((cfg.oracle i).randomness + (cfg.rounds.getD i default).oodSamples) 0, [], rel.target, nu)).2.1 (rel.challenges ++ y) := by
      funext y
      simp only [swRel]
      rw [tW_append]
    rw [e]
    exact hAff.add (aff_terms _ (terms_sw_fold _ _ _ _ _ (fun _ _ => ⟨rfl, rfl, rfl⟩) _ _
      (fun t ht => absurd ht List.not_mem_nil)))
  · rw [E_pure]
    exact hK' _ h8 v8 (hp07.trans hp8) hinv

/-! ## The base case -/

theorem degree_ofCoeffs_lt {l : List EF} {D : ℕ} (h : l.length ≤ D) :
    (ofCoeffs l).degree < D := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_ofCoeffs, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

open Classical in
/-- Where a tree holds the rows of columns it is far from: fewer than the agreement. -/
theorem card_far_le {N D W a : ℕ} {xs : ℕ → EF} {u : ℕ → List EF} {cols : List EF[X]}
    (hl : cols.length = W) (hd : ∀ q ∈ cols, q.degree < D) :
    (if CClose N D W xs a u cols then (∅ : Finset ℕ) else CAgr N xs u cols).card ≤ a - 1 := by
  split
  · simp
  · next hc =>
    by_contra hlt
    exact hc ⟨hl, hd, by omega⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | _, _, .cons h t, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_mem_left t a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem two_pow_le_card {m : ℕ} (h : m ≤ 24) : 2 ^ m ≤ Fintype.card EF := by
  rw [card_EF]
  exact (Nat.pow_le_pow_right (by norm_num) h).trans (by unfold ZkStatement.P; norm_num)

/-- The rows of the mask trees, nothing or side by side: at most a bound that holds of both. -/
theorem E_maskRows_le {mld : ℕ} {h : List Ev} {b : ℚ} (hb : 0 ≤ b) (positions : List ℕ)
    (v : View) {K : List (List EF) → List Ev → View → ℚ} {roots : List (List F × ℕ)}
    {trees : List MTree} (ht : TreesOf mld h roots trees) (acc : ℕ → List EF)
    (hK : K (positions.map fun j => acc j ++ stackRow trees j) h v ≤ b) :
    E ε (forIn roots (positions.map acc) fun x carried => (do
        let rows ← readOpeningsP x.1 positions mld x.2 false
        pure (ForInStep.yield (List.zipWith (· ++ ·) carried rows)) :
          VP (ForInStep (List (List EF))))) K h v ≤ b := by
  rcases E_maskRows positions v K ht acc with h0 | h1
  · rw [h0]
    exact hb
  · rw [h1]
    exact hK

set_option maxHeartbeats 3200000 in
/-- **The base case**: it escapes nothing. -/
theorem E_base (p : ZkParams cfg ε) {s : ZSt} {h : List Ev} (hI : ZInv p cfg.nRounds s h)
    (v : View) {K : List EF → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1) :
    E ε (zkBaseP cfg s) K h v ≤ 0 := by
  classical
  obtain ⟨roots, rel, root⟩ := s
  obtain ⟨w, trees, pre, gammas, hw, htr, htl, hch, hgl, hml, hwd, hmlen, hAff, hpost⟩ := hI
  dsimp only at hw htr hch hml hmlen hAff hpost
  have hε0 := p.eps_nonneg
  have hfv : (cfg.oracle cfg.nRounds).vars - (cfg.oracle cfg.nRounds).fold = (cfg.oracle (cfg.nRounds + 1)).vars := (oracle_vars_succ cfg cfg.nRounds).symm
  have hlast : lastN rel.challenges (cfg.oracle cfg.nRounds).fold = gammas := by
    rw [hch, ← hgl]
    exact lastN_append _ _
  have hrow : ∀ t ∈ trees, ∀ j, (t.1 j).length = t.2 := htr.row_length
  have hum : ∀ j, (stackRow trees j).length = rel.masks.length := fun j => by
    rw [length_stackRow trees hrow, hwd, hml]
  have hu1 : ∀ j, bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j) = [evalMultilinearByEvals (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j) gammas] := fun j =>
    bindAll_eq_singleton _ _ (by rw [length_zkTable, hgl])
  unfold zkBaseP
  dsimp only
  rw [hfv, E_seq]
  refine (E_rootP fun freshRoot fword _ => ?_).le
  refine le_trans (avg_le fun r => le_of_eq ?_) hε0
  rw [E_seq]
  refine E_rootP fun blindRoot bword _ => ?_
  obtain ⟨wf, hwf⟩ : ∃ wf, wordOf (h ++ [Ev.commit freshRoot fword]) freshRoot = some wf :=
    ⟨_, wordOf_commit h freshRoot fword⟩
  obtain ⟨wb, hwb⟩ : ∃ wb, wordOf (h ++ [Ev.commit freshRoot fword]
      ++ [Ev.commit blindRoot bword]) blindRoot = some wb := ⟨_, wordOf_commit _ blindRoot bword⟩
  obtain ⟨h2, hh2⟩ : ∃ h2, h2 = h ++ [Ev.commit freshRoot fword] ++ [Ev.commit blindRoot bword] :=
    ⟨_, rfl⟩
  rw [← hh2] at hwb ⊢
  have hp2 : h <+: h2 := by
    rw [hh2, List.append_assoc]
    exact List.prefix_append _ _
  have hwf2 : wordOf h2 freshRoot = some wf :=
    wordOf_mono (by rw [hh2]; exact List.prefix_append _ _) hwf
  refine le_trans (avg_le fun r => le_of_eq ?_) hε0
  rw [E_seq]
  refine E_nextEFP fun blindClaim h3 hp3 => ?_
  simp only [Eavg_seq]
  -- the challenges that are bad for the lines, or for a candidate
  obtain ⟨badS, hbS, hlineS⟩ := (p.code cfg.nRounds le_rfl).line 1 (zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) (fun j => bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j))
    (fun j _ => length_zkTable _ _ _ _ _) (fun j _ => by rw [hu1]; rfl)
  obtain ⟨badM, hbM, hlineM⟩ := p.mcode.line rel.masks.length (zkTable wb cfg.maskLogDomain rel.masks.length false) (stackRow trees)
    (fun j _ => length_zkTable _ _ _ _ _) (fun j _ => hum j)
  obtain ⟨clS, hclS, hmemS⟩ := (p.code cfg.nRounds le_rfl).list (1 + 1) (fun j => (zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) j ++ (fun j => bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j)) j)
  obtain ⟨clM, hclM, hmemM⟩ := p.mcode.list (rel.masks.length + rel.masks.length) (fun j => (zkTable wb cfg.maskLogDomain rel.masks.length false) j ++ (stackRow trees) j)
  obtain ⟨S3, hS3, hbad3⟩ := exists_bad_all (clS ×ˢ clM) 1
    (fun c γ => CClose (2 ^ (cfg.oracle cfg.nRounds).logHeight) (zD cfg cfg.nRounds) (1 + 1) (domPt (cfg.oracle cfg.nRounds).logHeight) (p.a cfg.nRounds) (fun j => (zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) j ++ (fun j => bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j)) j) c.1 → CClose (2 ^ cfg.maskLogDomain) (maskDim cfg) (rel.masks.length + rel.masks.length) (domPt cfg.maskLogDomain) p.am (fun j => (zkTable wb cfg.maskLogDomain rel.masks.length false) j ++ (stackRow trees) j) c.2 → ∀ F q, c.1 = [F, q] →
      blindClaim + γ * rel.target
          - (mdot (c.2.take rel.masks.length) rel.masks + γ * mdot (c.2.drop rel.masks.length) rel.masks)
        ≠ cubeSum (cfg.oracle (cfg.nRounds + 1)).vars fun y => tW rel.terms (rel.challenges ++ y)
          * evalMultilinearByEvals (unInv (cfg.oracle (cfg.nRounds + 1)).vars (F + C γ * q)) y)
    (fun c _ => by
      by_cases hc : CClose (2 ^ (cfg.oracle cfg.nRounds).logHeight) (zD cfg cfg.nRounds) (1 + 1) (domPt (cfg.oracle cfg.nRounds).logHeight) (p.a cfg.nRounds) (fun j => (zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) j ++ (fun j => bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j)) j) c.1 ∧ CClose (2 ^ cfg.maskLogDomain) (maskDim cfg) (rel.masks.length + rel.masks.length) (domPt cfg.maskLogDomain) p.am (fun j => (zkTable wb cfg.maskLogDomain rel.masks.length false) j ++ (stackRow trees) j) c.2
      swap
      · exact ⟨∅, by simp, fun _ _ h1 h2 => absurd ⟨h1, h2⟩ hc⟩
      obtain ⟨F, q, hFq⟩ := List.length_eq_two.mp hc.1.1
      have hs := CClose.split (P₁ := [F]) (P₂ := [q]) (W₁ := 1) (W₂ := 1) (u₁ := (zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false))
        (u₂ := (fun j => bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j))) rfl (fun j _ => length_zkTable _ _ _ _ _) (by
          have := hc.1
          rw [hFq] at this
          exact this)
      have hsm := CClose.split (P₁ := c.2.take rel.masks.length) (P₂ := c.2.drop rel.masks.length) (W₁ := rel.masks.length)
        (W₂ := rel.masks.length) (u₁ := (zkTable wb cfg.maskLogDomain rel.masks.length false)) (u₂ := (stackRow trees)) (by rw [List.length_take, hc.2.1]; omega)
        (fun j _ => length_zkTable _ _ _ _ _) (by rw [List.take_append_drop]; exact hc.2)
      have hξ := mc_of_stack trees (c.2.drop rel.masks.length) (fun t ht j _ => hrow t ht j) (by
        rw [hwd, ← hml]
        exact hsm.2)
      obtain ⟨S, hS, hb⟩ := base_gamma F (c.2.take rel.masks.length) blindClaim (hpost [q] _ hs.2 hξ)
      refine ⟨S, hS, fun γ hγ _ _ F' q' e => ?_⟩
      obtain ⟨rfl, rfl⟩ : F = F' ∧ q = q' := by simpa [hFq] using e
      exact hb γ hγ)
  refine le_trans (Eavg_sampleEFP_le (badS ∪ badM ∪ S3) le_rfl h3
    (fun _ _ _ => E_le_one _ hK1 _ _) fun γ h4 v4 hp4 hγ => ?_) ?_
  swap
  · rw [zero_add]
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)) p.hgamma
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hbS hbM)) (hS3.trans ?_))
    rw [Nat.mul_one, List.length_product]
    exact Nat.mul_le_mul hclS hclM
  have hγS : γ ∉ badS := fun hm =>
    hγ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
  have hγM : γ ∉ badM := fun hm =>
    hγ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
  have hγ3 : γ ∉ S3 := fun hm => hγ (Finset.mem_union_right _ hm)
  rw [E_seq]
  refine (E_nextEFsP (Nat.add_pos_left (Nat.two_pow_pos _) _) fun fmv hfmv => ?_).le
  have hFMl : (embedEF fmv).length = 2 ^ (cfg.oracle (cfg.nRounds + 1)).vars + (cfg.oracle cfg.nRounds).randomness := by
    rw [length_embedEF, hfmv]
    omega
  simp only [Eavg_seq]
  unfold Eavg
  refine Eavg_reads hε0 (fun cov : List EF => cov.length + cfg.maskQueries)
    (fun _ => Nat.add_pos_right _ p.maskQueries_pos) rel.masks _ fun reveals h6 hp6 hrev => ?_
  have hrvl : reveals.length = rel.masks.length := hrev.length_eq
  have hlenF : List.Forall₂ (fun (rv u : List EF) => u.length ≤ rv.length) reveals rel.masks :=
    hrev.imp fun _ _ e => by omega
  have hrdeg : ∀ q ∈ reveals.map ofCoeffs, q.degree < maskDim cfg := by
    intro q hq
    obtain ⟨rv, hrv, rfl⟩ := List.mem_map.mp hq
    obtain ⟨u, hu, e⟩ := forall₂_mem_left hrev rv hrv
    exact degree_ofCoeffs_lt (by rw [e]; exact Nat.add_le_add_right (hmlen u hu) _)
  have hp06 : h <+: h6 :=
    hp2.trans (hp3.trans (hp4.trans ((List.prefix_append _ _).trans hp6)))
  have hp26 : h2 <+: h6 := hp3.trans (hp4.trans ((List.prefix_append _ _).trans hp6))
  have hκm : (0 : ℚ) ≤ idxFrac cfg.maskLogDomain (p.am - 1) ^ cfg.maskQueries := pow_nonneg (idxFrac_nonneg _ _) _
  have hκ1 : (0 : ℚ) ≤ (((2 ^ cfg.maskLogDomain * (maskCount cfg cfg.nRounds - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ) + idxFrac cfg.maskLogDomain (p.am - 1) ^ cfg.maskQueries) := add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hκm
  unfold zkBaseTailP
  dsimp only
  rw [hfv, hlast]
  simp only [Eavg_seq]
  refine Eavg_checkPow_le hε0 _ p.hbase _ fun h7 hp7 => ?_
  refine Eavg_require_le (add_nonneg hκ1 (pow_nonneg (idxFrac_nonneg _ _) _)) fun hLR => ?_
  have hm24 : 2 ^ (cfg.oracle (cfg.nRounds + 1)).vars ≤ Fintype.card EF := two_pow_le_card (by
    have hLR' : (cfg.oracle cfg.nRounds).logHeight ≤ 24 := of_decide_eq_true hLR
    unfold Oracle.logHeight at hLR'
    omega)
  simp only [Eavg_seq]
  refine Eavg_sampleInRangeP_le (p.queries_pos cfg.nRounds le_rfl) _
    (if CClose (2 ^ (cfg.oracle cfg.nRounds).logHeight) (zD cfg cfg.nRounds) 1 (domPt (cfg.oracle cfg.nRounds).logHeight) (p.a cfg.nRounds) (fun j => List.zipWith (fun x y => x + γ * y) ((zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) j) ((fun j => bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j)) j)) [ofCoeffs (embedEF fmv)] then ∅
      else CAgr (2 ^ (cfg.oracle cfg.nRounds).logHeight) (domPt (cfg.oracle cfg.nRounds).logHeight) (fun j => List.zipWith (fun x y => x + γ * y) ((zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) j) ((fun j => bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j)) j)) [ofCoeffs (embedEF fmv)])
    (card_far_le rfl fun q hq => by
      rw [List.mem_singleton.mp hq]
      exact degree_ofCoeffs_lt hFMl.le)
    hκ1 h7 (fun _ _ _ => E_le_one _ hK1 _ _) fun pos h8 v8 hp8 hl hlt hex => ?_
  have hp68 : h6 <+: h8 := hp7.trans hp8
  rw [E_seq, E_readFoldedRowsP (wordOf_mono (hp06.trans hp68) hw)]
  refine ite_zero_le ?_ hκ1
  rw [E_seq, E_readOpeningsP (wordOf_mono (hp26.trans hp68) hwf2)]
  refine ite_zero_le ?_ hκ1
  rw [E_seq, E_forIn_require, all_zip_map]
  split
  swap
  · exact hκ1
  next hall =>
  have hline1 : ∀ j, (fun j => List.zipWith (fun x y => x + γ * y) ((zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) j) ((fun j => bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j)) j)) j
      = [((zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) j).headD 0 + γ * evalMultilinearByEvals (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j) gammas] := fun j => by
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (length_zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false j)
    show List.zipWith _ ((zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) j) (bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j)) = _
    rw [hu1, hx]
    rfl
  by_cases hcS : CClose (2 ^ (cfg.oracle cfg.nRounds).logHeight) (zD cfg cfg.nRounds) 1 (domPt (cfg.oracle cfg.nRounds).logHeight) (p.a cfg.nRounds) (fun j => List.zipWith (fun x y => x + γ * y) ((zkTable wf (cfg.oracle cfg.nRounds).logHeight 1 false) j) ((fun j => bindAll gammas (zkTable w (cfg.oracle cfg.nRounds).logHeight (2 ^ (cfg.oracle cfg.nRounds).fold) (cfg.nRounds == 0) j)) j)) [ofCoeffs (embedEF fmv)]
  swap
  · exfalso
    obtain ⟨j, hj, hjG⟩ := hex
    simp only [hcS, ↓reduceIte] at hjG
    refine hjG ((mem_CAgr_single (hlt j hj) (hline1 j)).mpr ?_)
    rw [eval_ofCoeffs]
    exact (beq_iff_eq.mp (List.all_eq_true.mp hall j hj)).symm
  obtain ⟨P₀, P₁, hP₀, hP₁, hPP, hQ⟩ := hlineS γ hγS [ofCoeffs (embedEF fmv)] hcS
  obtain ⟨F, rfl⟩ := List.length_eq_one_iff.mp hP₀
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hP₁
  have hFM : ofCoeffs (embedEF fmv) = F + C γ * q := by simpa using hQ
  rw [E_seq, E_duplexP]
  simp only [Eavg_seq]
  -- the combination of the reveals
  obtain ⟨Sc, hSc, hcomb⟩ := comb_bad (2 ^ cfg.maskLogDomain) (domPt cfg.maskLogDomain) (fun j => List.zipWith (fun x y => x + γ * y) ((zkTable wb cfg.maskLogDomain rel.masks.length false) j) ((stackRow trees) j))
    (reveals.map ofCoeffs) (fun j _ => by
      simp only [List.length_zipWith, length_zkTable, hum, List.length_map, hrvl, Nat.min_self])
  simp only [List.length_map] at hSc hcomb
  refine le_trans (Eavg_sampleEFP_le Sc hκm h8 (fun _ _ _ => E_le_one _ hK1 _ _)
    fun c h9 v9 hp9 hc => ?_) ?_
  swap
  · have hc' : (Sc.card : ℚ)
        ≤ ((2 ^ cfg.maskLogDomain * (maskCount cfg cfg.nRounds - 1) : ℕ) : ℚ) := by
      rw [← hml, ← hrvl]
      exact_mod_cast hSc
    have := div_le_div_of_nonneg_right hc' (Nat.cast_nonneg (Fintype.card EF))
    linarith
  rw [E_seq, E_duplexP]
  refine Eavg_require_le hκm fun _ => ?_
  simp only [Eavg_seq]
  refine le_trans (Eavg_sampleInRangeP_le p.maskQueries_pos _
    (if CClose (2 ^ cfg.maskLogDomain) (maskDim cfg) rel.masks.length (domPt cfg.maskLogDomain) p.am (fun j => List.zipWith (fun x y => x + γ * y) ((zkTable wb cfg.maskLogDomain rel.masks.length false) j) ((stackRow trees) j)) (reveals.map ofCoeffs) then ∅
      else CAgr (2 ^ cfg.maskLogDomain) (domPt cfg.maskLogDomain) (fun j => List.zipWith (fun x y => x + γ * y) ((zkTable wb cfg.maskLogDomain rel.masks.length false) j) ((stackRow trees) j)) (reveals.map ofCoeffs))
    (card_far_le (by rw [List.length_map, hrvl]) hrdeg) le_rfl h9
    (fun _ _ _ => E_le_one _ hK1 _ _) fun mpos h10 v10 hp10 hmpl hmlt hmex => ?_)
    (by rw [zero_add])
  have hp610 : h6 <+: h10 := hp68.trans (hp9.trans hp10)
  rw [E_seq]
  refine E_maskRows_le le_rfl mpos v10 (htr.mono (hp06.trans hp610)) (fun _ => []) ?_
  simp only [List.nil_append]
  rw [E_seq, E_readOpeningsP (wordOf_mono (hp26.trans hp610) hwb)]
  refine ite_zero_le ?_ le_rfl
  rw [E_seq, E_forIn_require, all_zip_map]
  split
  swap
  · exact le_rfl
  next hallm =>
  by_cases hcM : CClose (2 ^ cfg.maskLogDomain) (maskDim cfg) rel.masks.length (domPt cfg.maskLogDomain) p.am (fun j => List.zipWith (fun x y => x + γ * y) ((zkTable wb cfg.maskLogDomain rel.masks.length false) j) ((stackRow trees) j)) (reveals.map ofCoeffs)
  swap
  · exfalso
    obtain ⟨j, hj, hjG⟩ := hmex
    simp only [hcM, ↓reduceIte] at hjG
    refine hjG (hcomb c hc j (hmlt j hj) ?_)
    rw [← ofCoeffs_combined, eval_ofCoeffs]
    exact beq_iff_eq.mp (List.all_eq_true.mp hallm j hj)
  obtain ⟨B, ξ, hB, hξl, hBξ, hrv⟩ := hlineM γ hγM (reveals.map ofCoeffs) hcM
  have hne := hbad3 γ hγ3 ([F] ++ [q], B ++ ξ)
    (List.mem_product.mpr ⟨hmemS _ hPP, hmemM _ hBξ⟩) hPP hBξ F q rfl
  dsimp only at hne
  rw [List.take_left' hB, List.drop_left' hB] at hne
  have hmc := base_claim hm24 (by rw [hFMl]; omega) hFM (hB.trans hξl.symm) hrv hlenF
    blindClaim hne
  -- the last sumcheck
  rw [E_seq]
  refine E_verifySumcheckPow
    (SumcheckKept 2 (gSum (cfg.oracle (cfg.nRounds + 1)).vars (cfg.oracle (cfg.nRounds + 1)).vars (fun y => tW rel.terms (rel.challenges ++ y))
      (evalsOf (cfg.oracle (cfg.nRounds + 1)).vars ((embedEF fmv).take (2 ^ (cfg.oracle (cfg.nRounds + 1)).vars)))) (cfg.oracle (cfg.nRounds + 1)).vars)
    2 0 _ le_rfl (by rw [powFrac_zero, one_mul, zero_add]; exact_mod_cast p.hfinal)
    (fun pre coeffs hA hlen => ⟨sumcheckBad 2 _ ((cfg.oracle (cfg.nRounds + 1)).vars - pre.length - 1) (sumcheckPoint pre)
      coeffs, card_sumcheckBad_le _ _ _ hlen.le, fun c hc => sumcheckKept_snoc hA hc⟩)
    (fun _ _ _ => E_le_one _ hK1 _ _) _ h10 v10 (sumcheckKept_nil _ _ _)
    fun rounds value' h11 v11 hp11 hA hclaim hlr _ => ?_
  have hfc := final_claim hAff hmc hA hlr hclaim
  dsimp only
  rw [E_seq, E_requireP]
  split
  · next e =>
    exact absurd (beq_iff_eq.mp e) fun e' => hfc (by rw [e', sum_terms]; exact mul_comm _ _)
  · exact le_rfl

/-! ## The opening -/

theorem stmtTerm_evaluate (x : SparseStatement × ℕ × EF) (c : EF) (y : List EF)
    (hy : y.length = x.1.totalNumVariables) :
    (stmtTerm x c).evaluate y = c * weightAt x.1 x.2.1 y := by
  simp only [stmtTerm, Term.evaluate, weightAt, hy]
  by_cases hb : x.1.isNext = true <;> simp only [hb, ↓reduceIte] <;> ring

/-- Terms of statements' values: affine in each coordinate. -/
theorem aff_stmtTerms {n : ℕ} : ∀ terms : List Term,
    (∀ t ∈ terms, ∃ x c, t = stmtTerm x c ∧ x.1.totalNumVariables = n) →
    Aff n fun y => tW terms ([] ++ y)
  | [], _ => by simpa [tW] using Aff.const n 0
  | t :: terms, h => by
    obtain ⟨x, c, rfl, hx⟩ := h _ List.mem_cons_self
    have ih := aff_stmtTerms terms fun t ht => h t (List.mem_cons_of_mem _ ht)
    intro pre suf hl
    obtain ⟨a, b, hab⟩ := ih pre suf hl
    obtain ⟨a', b', hab'⟩ := weightAt_aff x.1 x.2.1 pre suf (by rw [hx]; exact hl)
    refine ⟨c * a' + a, c * b' + b, fun z => ?_⟩
    have := hab z
    simp only [List.nil_append] at this ⊢
    rw [tW_cons, this]
    show (stmtTerm x c).evaluate ((pre ++ z :: suf).drop 0) + _ = _
    rw [List.drop_zero, stmtTerm_evaluate _ _ _ (by
      rw [List.length_append, List.length_cons, hx]
      omega), hab']
    ring

theorem mem_zipWith' {α β γ : Type} (f : α → β → γ) : ∀ {l : List α} {l' : List β} {c : γ},
    c ∈ List.zipWith f l l' → ∃ a ∈ l, ∃ b, c = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', c, h => by
    rw [List.zipWith_cons_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, List.mem_cons_self, b, rfl⟩
    · obtain ⟨a', ha', b', e⟩ := mem_zipWith' f h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', e⟩

theorem aff_startRel {n : ℕ} {statement : List SparseStatement}
    (hn : ∀ st ∈ statement, st.totalNumVariables = n) (pads : Option PadClaim) (alpha : EF) :
    Aff n fun y => tW (startRel statement pads n alpha).terms
      ((startRel statement pads n alpha).challenges ++ y) := by
  have h1 : ∀ t ∈ List.zipWith stmtTerm (valuesOf statement)
      (powers alpha (valuesOf statement).length),
      ∃ x c, t = stmtTerm x c ∧ x.1.totalNumVariables = n := fun t ht => by
    obtain ⟨x, hx, c, rfl⟩ := mem_zipWith' _ ht
    obtain ⟨st, hst, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx'
    exact ⟨_, c, rfl, hn st hst⟩
  cases pads with
  | none => exact aff_stmtTerms _ h1
  | some pc =>
    refine aff_stmtTerms _ fun t ht => ?_
    rcases List.mem_append.mp ht with h2 | h2
    · exact h1 t h2
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h2
      exact ⟨(⟨n, pc.zeta, [], false⟩, (pc.firstCell / 2 ^ pc.zeta.length + x.2, 0)), x.1, rfl,
        rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The hiding opening is sound round by round.** For a configuration with parameters and a
word committed under the root: if no columns close to the word's tree satisfy the statement, and
the pads' claim if there is one, the opening's first challenge escapes with at most the list's
size times the number of values, over the field, whatever follows the opening. -/
theorem zk_opening_sound (p : ZkParams cfg ε) {root : List F} {w : Word}
    {statement : List SparseStatement} {pads : Option PadClaim} {M : ℕ}
    (K : List EF → List Ev → View → ℚ) (h : List Ev) (v : View)
    (hw : wordOf h root = some w) (hK1 : ∀ a h v, K a h v ≤ 1)
    (hM : (valuesOf statement).length ≤ M)
    (hno : ∀ P, CClose (2 ^ (cfg.oracle 0).logHeight) (zD cfg 0) (2 ^ (cfg.oracle 0).fold) (domPt (cfg.oracle 0).logHeight) (p.a 0) (zkTable w (cfg.oracle 0).logHeight (2 ^ (cfg.oracle 0).fold) true) P →
      match pads with
      | none => ¬ ∀ st ∈ statement, st.HoldsW (colTable (cfg.oracle (0 + 1)).vars P)
      | some pc => ¬ ZkHoldsW (colTable (cfg.oracle (0 + 1)).vars P) cfg.numVariables statement pc) :
    E ε (verifyZkWhirP cfg root statement pads) K h v
      ≤ ((p.ℓ 0 * M : ℕ) : ℚ) / (Fintype.card EF : ℚ) := by
  classical
  have hε0 := p.eps_nonneg
  have hb0 : (0 : ℚ) ≤ ((p.ℓ 0 * M : ℕ) : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [verifyZkWhirP_eq]
  refine E_require_le hb0 fun _ => ?_
  refine E_require_le hb0 fun hr2 => ?_
  refine E_require_le hb0 fun hvalid => ?_
  refine E_require_le hb0 fun hfit => ?_
  have hrl : cfg.rounds.length = cfg.nRounds + 1 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hr2
    exact hr2.2
  have hn : ∀ st ∈ statement, st.totalNumVariables = cfg.numVariables := fun st hst => by
    simp only [validInitialStatement, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hvalid
    exact (hvalid.2 st hst).1.1.1
  rw [E_seq, E_duplexP]
  simp only [Eavg_seq]
  obtain ⟨cl, hcl, hmemc⟩ := (p.code 0 (Nat.zero_le _)).list (2 ^ (cfg.oracle 0).fold)
    (zkTable w (cfg.oracle 0).logHeight (2 ^ (cfg.oracle 0).fold) true)
  obtain ⟨S, hS, hbad⟩ := exists_bad_all cl (valuesOf statement).length
    (fun P α => CClose (2 ^ (cfg.oracle 0).logHeight) (zD cfg 0) (2 ^ (cfg.oracle 0).fold) (domPt (cfg.oracle 0).logHeight) (p.a 0) (zkTable w (cfg.oracle 0).logHeight (2 ^ (cfg.oracle 0).fold) true) P → ∀ ξ, ¬ RelAt cfg.numVariables
      (startRel statement pads cfg.numVariables α) (colTable (cfg.oracle (0 + 1)).vars P) ξ)
    (fun P _ => by
      by_cases hP : CClose (2 ^ (cfg.oracle 0).logHeight) (zD cfg 0) (2 ^ (cfg.oracle 0).fold) (domPt (cfg.oracle 0).logHeight) (p.a 0) (zkTable w (cfg.oracle 0).logHeight (2 ^ (cfg.oracle 0).fold) true) P
      swap
      · exact ⟨∅, by simp, fun _ _ hc => absurd hc hP⟩
      have hnoP := hno P hP
      cases pads with
      | none => exact (start_bad_plain hn hnoP).imp fun S hS => ⟨hS.1, fun α hα _ => hS.2 α hα⟩
      | some pc =>
        exact (start_bad_pads hn hfit hnoP).imp fun S hS => ⟨hS.1, fun α hα _ => hS.2 α hα⟩)
  refine le_trans (Eavg_sampleEFP_le S le_rfl h (fun _ _ _ => E_le_one _ hK1 _ _)
    fun α h1 v1 hp1 hα => ?_) ?_
  swap
  · rw [zero_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hS.trans (Nat.mul_le_mul hcl hM)))
      (Nat.cast_nonneg _)
  rw [E_seq]
  refine (E_rootP fun mroot mword _ => ?_).le
  obtain ⟨wm, hwm⟩ : ∃ wm, wordOf (h1 ++ [Ev.commit mroot mword]) mroot = some wm :=
    ⟨_, wordOf_commit h1 mroot mword⟩
  refine le_trans (avg_le fun r => le_of_eq ?_) hε0
  rw [E_seq]
  refine E_zkBatch p (Nat.zero_le _) (roots := [(mroot, (cfg.oracle 0).fold)]) (root := root)
    ⟨w, [(zkTable wm cfg.maskLogDomain (cfg.oracle 0).fold false, (cfg.oracle 0).fold)],
      wordOf_mono (hp1.trans (List.prefix_append _ _)) hw,
      List.Forall₂.cons ⟨wm, hwm, rfl⟩ .nil, rfl, ?_, ?_, ?_, ?_,
      fun P ξ hP _ => by
        rw [oracle_vars_zero]
        exact hbad α hα P (hmemc P hP) hP ξ⟩
    (fun _ _ _ => E_le_one _ hK1 _ _) _ fun rel' h3 v3 hp3 hinv => ?_
  · cases pads <;> simp [startRel, maskCount]
  · simp [widths, maskCount]
  · cases pads <;> simp [startRel]
  · rw [oracle_vars_zero]
    exact aff_startRel hn pads α
  · rw [E_seq]
    exact E_forIn_range_le (zkSwitchP cfg) (ZInv p) (fun _ => 0) cfg.nRounds
      (K := fun s h v => E ε (zkBaseP cfg s) K h v) (fun _ _ _ => E_le_one _ hK1 _ _)
      (fun i hi s h v K' hI hK1' hK' => E_switch p hi hrl hI v hK1' hK')
      (fun s h v hI => E_base p hI v hK1) cfg.nRounds 0 (by omega) _ h3 v3 hinv

end ZkLeanVM.Whir
