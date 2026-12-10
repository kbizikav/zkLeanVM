module

public import ZkLeanVM.Terminal.Steps
public import ZkLeanVM.Terminal.Batch
public import ZkLeanVM.Whir.Sound

@[expose] public section

/-!
# The terminal opening is sound round by round

As `Whir/Sound.lean`, for the opening of several trees by one WHIR (`verifyWhirManyP`), in means
over uniform bytes.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier
open ZkLeanVM.Fs (Word avg avgList avgList_mono avgList_const bindAll SumcheckKept
  sumcheckKept_nil sumcheckKept_snoc exists_bad_all)
open ZkLeanVM.Whir

variable {ε : ℚ}

/-! ## The verifier's rounds -/

/-- The verifier's state between rounds: the rounds' weights, the last folding point, the claim,
the folding challenges, the variables left, the logarithm of the domain, and the root. -/
abbrev MSt : Type :=
  List (List EF × List SparseStatement) × List EF × EF × List EF × ℕ × ℕ × List F

/-- A round after its queries: the combination of its statements and the next folding. -/
def mFrontP (cfg : WhirConfig) (round : ℕ) (s : MSt) (root : List F)
    (constraints : List SparseStatement) : KP (ForInStep MSt) := do
  needP (decide ((if round = 0 then cfg.rsDomainInitialReductionFactor else 1) ≤ s.2.2.2.2.2.1))
  absorbZerosP
  let gamma ← drawEFP
  let x ← sumcheckP (combineWhirConstraints s.2.2.1 constraints gamma true).1
    (cfg.factorAt (round + 1)) 2 cfg.rounds[round + 1]!.foldingPowBits
  needP (decide (cfg.factorAt (round + 1) ≤ s.2.2.2.2.1))
  pure (ForInStep.yield
    (s.1 ++ [((combineWhirConstraints s.2.2.1 constraints gamma true).2, constraints)],
      x.1, x.2, s.2.2.2.1 ++ x.1, s.2.2.2.2.1 - cfg.factorAt (round + 1),
      s.2.2.2.2.2.1 - (if round = 0 then cfg.rsDomainInitialReductionFactor else 1), root))

/-- A round of the verifier: the next commitment, the queries of the current one, the next
folding. -/
def mRoundP (cfg : WhirConfig) (roots : List (List F)) (scalars : List EF) (round : ℕ)
    (s : MSt) : KP (ForInStep MSt) := do
  needP (decide (cfg.factorAt round ≤ s.2.2.2.2.2.1))
  let newCommitment ← parseCommitmentP s.2.2.2.2.1 cfg.rounds[round]!.oodSamples
  let indices ← queryIndicesP (s.2.2.2.2.2.1 - cfg.factorAt round) cfg.rounds[round]!
  let folds ←
    if round = 0 then do
      let perTree ← roots.mapM fun r =>
        openLeavesP r (s.2.2.2.2.2.1 - cfg.factorAt round) indices true (cfg.factorAt round) s.2.1
      pure ((List.range indices.length).map fun q =>
        dotProduct scalars (perTree.map fun folds => folds.getD q 0))
    else
      openLeavesP s.2.2.2.2.2.2 (s.2.2.2.2.2.1 - cfg.factorAt round) indices false
        (cfg.factorAt round) s.2.1
  mFrontP cfg round s newCommitment.root (newCommitment.oodsConstraints ++
    stirStatements (s.2.2.2.2.2.1 - cfg.factorAt round) s.2.2.2.2.1 indices folds)

/-- The last round of the verifier. -/
def mFinalP (cfg : WhirConfig) (s : MSt) : KP Unit := do
  needP (decide (cfg.factorAt cfg.nRounds ≤ s.2.2.2.2.2.1))
  let finalCoeffs ← readEFsP (2 ^ s.2.2.2.2.1)
  let indices ← queryIndicesP (s.2.2.2.2.2.1 - cfg.factorAt cfg.nRounds) cfg.rounds[cfg.nRounds]!
  let folds ← openLeavesP s.2.2.2.2.2.2 (s.2.2.2.2.2.1 - cfg.factorAt cfg.nRounds) indices false
    (cfg.factorAt cfg.nRounds) s.2.1
  needP ((List.zip indices folds).all fun x =>
    evalUnivariate finalCoeffs (domainPoint (s.2.2.2.2.2.1 - cfg.factorAt cfg.nRounds) x.1) == x.2)
  let x1 ← sumcheckP s.2.2.1 s.2.2.2.2.1 2 0
  let s' ← forIn s.1 (s.2.2.2.1 ++ x1.1, (0 : EF), 0) fun x s =>
      if s.2.2 > 0 then
        pure (ForInStep.yield (List.drop (cfg.factorAt (s.2.2 - 1)) s.1,
          s.2.1 + roundWeights (List.drop (cfg.factorAt (s.2.2 - 1)) s.1) x.1 x.2, s.2.2 + 1))
      else pure (ForInStep.yield (s.1, s.2.1 + roundWeights s.1 x.1 x.2, s.2.2 + 1))
  needP (x1.2 == s'.2.1 * evalMultilinearByCoeffs finalCoeffs x1.1.reverse)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem verifyWhirManyP_eq (cfg : WhirConfig) (bpb : ℕ) (roots : List (List F))
    (groups : List (List SparseStatement)) :
    verifyWhirManyP cfg bpb roots groups = (do
      needP (decide (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs
        ≤ cfg.numVariables))
      needP (decide (cfg.subsequentFoldingFactor > 0) && decide (cfg.nRounds ≥ 1)
        && cfg.rounds.length == cfg.nRounds + 1)
      needP (decide (cfg.commitmentOodSamples > 0) && decide (2 ≤ roots.length)
        && decide (roots.length ≤ 3) && groups.length == roots.length)
      needP (groups.all (validGroup cfg.numVariables))
      absorbZerosP
      let groupGamma ← drawEFP
      let crossValues ← readEFsP (roots.length * (roots.length - 1))
      checkPowP bpb
      absorbZerosP
      let lambda ← drawEFP
      absorbZerosP
      let oodPoints ← drawEFsP cfg.commitmentOodSamples
      let oodAnswers ← readEFsP cfg.commitmentOodSamples
      absorbZerosP
      let theta ← drawEFP
      let x ← sumcheckP (batchClaim cfg.commitmentOodSamples roots.length oodAnswers
          (crossAt roots.length (groups.map rhsVals)
            ((groups.map rhsVals).map fun vs => powers groupGamma vs.length) crossValues)
          lambda theta)
        (cfg.factorAt 0) 2 cfg.rounds[0]!.foldingPowBits
      let s ← forIn (List.range' 0 cfg.nRounds)
        (([(batchCoefficients cfg.commitmentOodSamples roots.length
              ((groups.map rhsVals).map fun vs => powers groupGamma vs.length) theta,
            (⟨cfg.numVariables, [], oodPoints, oodAnswers⟩ : WhirCommitment).oodsConstraints
              ++ groups.flatten)],
          x.1, x.2, x.1, cfg.numVariables - cfg.factorAt 0, cfg.numVariables + cfg.logInvRate,
          []) : MSt)
        (mRoundP cfg roots (powers lambda roots.length))
      mFinalP cfg s) := by
  unfold verifyWhirManyP
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rfl

/-! ## The parameters -/

/-- **A configuration's parameters for the opening of `n` trees**: as `Whir.Params`, each round's
agreement, list size and exceptions, with the exceptions `eB` to the trees' combination, and
each group's bad challenges being few against `ε`:

* the trees' challenge `λ`, after its proof of work: the tuples of polynomials close to the
  trees times `n - 1`, plus the combination's exceptions;
* the first claim's challenge `θ`: the list times the out-of-domain answers and the groups;
* the folding sumchecks' rounds, the out-of-domain points, the queries with the next
  combination, and the last sumcheck's rounds, as in `Whir.Params`. -/
structure MParams (cfg : WhirConfig) (ε : ℚ) (n bpb : ℕ) where
  a : ℕ → ℕ
  ℓ : ℕ → ℕ
  e : ℕ → ℕ
  eB : ℕ
  fold_le : ∀ i ≤ cfg.nRounds, cfg.factorAt i ≤ nv cfg i
  code : ∀ i ≤ cfg.nRounds, RoundCode (2 ^ lh cfg i) (nv cfg (i + 1)) (domPt (lh cfg i)) (a i)
    (ℓ i) (e i)
  batch : ∀ us : List (ℕ → List EF), us.length = n →
    (∀ u ∈ us, ∀ j, (u j).length = 2 ^ cfg.factorAt 0) →
    ∃ bad : Finset EF, bad.card ≤ eB ∧ ∀ lam ∉ bad, ∀ Q,
      Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (a 0)
        (fun j => comb lam (us.map (· j))) Q →
      ∃ Ps : List (List EF), List.Forall₂ (fun u P =>
        Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (a 0) u P) us Ps
        ∧ comb lam Ps = Q
  ood_pos : ∀ i < cfg.nRounds, 0 < cfg.rounds[i]!.oodSamples
  queries_pos : ∀ i ≤ cfg.nRounds, 0 < cfg.rounds[i]!.numQueries
  fold_bits : ∀ i ≤ cfg.nRounds, cfg.rounds[i]!.foldingPowBits ≤ 32
  query_bits : ∀ i ≤ cfg.nRounds, cfg.rounds[i]!.queryPowBits ≤ 32
  batch_bits : bpb ≤ 32
  hlambda : (((ℓ 0 ^ n * (n - 1) + eB : ℕ) : ℚ) / (Fintype.card EF : ℚ)) / 2 ^ bpb ≤ ε
  htheta : ((ℓ 0 * (cfg.commitmentOodSamples + n - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε
  hfold : ∀ i ≤ cfg.nRounds, (((ℓ i * 2 + e i : ℕ) : ℚ) / (Fintype.card EF : ℚ))
    / 2 ^ cfg.rounds[i]!.foldingPowBits ≤ ε
  hood : ∀ i < cfg.nRounds, ((ℓ (i + 1)).choose 2 : ℚ)
    * (((2 ^ nv cfg (i + 1) - 1 : ℕ) : ℚ) / (Fintype.card EF : ℚ)) ^ cfg.rounds[i]!.oodSamples ≤ ε
  hquery : ∀ i < cfg.nRounds,
    (((ℓ (i + 1) * (cfg.rounds[i]!.oodSamples + cfg.rounds[i]!.numQueries) : ℕ) : ℚ)
        / (Fintype.card EF : ℚ)
      + (((a i - 1 : ℕ) : ℚ) / 2 ^ lh cfg i) ^ cfg.rounds[i]!.numQueries)
      / 2 ^ cfg.rounds[i]!.queryPowBits ≤ ε
  hlast : ((((a cfg.nRounds - 1 : ℕ) : ℚ) / 2 ^ lh cfg cfg.nRounds)
      ^ cfg.rounds[cfg.nRounds]!.numQueries) / 2 ^ cfg.rounds[cfg.nRounds]!.queryPowBits ≤ ε
  hfinal : (2 : ℚ) / (Fintype.card EF : ℚ) ≤ ε

variable {cfg : WhirConfig} {n bpb : ℕ}

theorem MParams.eps_nonneg (p : MParams cfg ε n bpb) : 0 ≤ ε := le_trans (by positivity) p.hfinal

/-- What a round's combination escapes with: the next list times the round's values. -/
noncomputable def mbd (p : MParams cfg ε n bpb) (i : ℕ) : ℚ :=
  ((p.ℓ (i + 1) * (cfg.rounds[i]!.oodSamples + cfg.rounds[i]!.numQueries) : ℕ) : ℚ)
    / (Fintype.card EF : ℚ)

theorem mbd_nonneg (p : MParams cfg ε n bpb) (i : ℕ) : 0 ≤ mbd p i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-! ## Loops and small steps -/

theorem ite_nonneg' {c : Prop} [Decidable c] {x : ℚ} (hx : 0 ≤ x) : 0 ≤ if c then x else 0 := by
  split
  · exact hx
  · exact le_rfl

theorem mE_absorbZerosP {h : List KEv} {K : Unit → List KEv → ℚ} :
    mE ε absorbZerosP K h = K () h := mE_absorbP _

/-- **A proof of work before a group**: the group's escape probability is divided by the work,
whether there is work or not. What precedes is a message. -/
theorem mE_checkPowP_bind_le {β : Type} (hε0 : 0 ≤ ε) {bits : ℕ} (hb32 : bits ≤ 32) {f : KP β}
    {K : β → List KEv → ℚ} {c : ℚ} (hcε : c / 2 ^ bits ≤ ε) {h : List KEv}
    (hK : ∀ h', h <+: h' → mE ε f K h' ≤ c) :
    mE ε (checkPowP bits >>= fun _ => f) K h ≤ ε := by
  rw [mE_seq]
  by_cases hb : bits = 0
  · subst hb
    rw [show checkPowP 0 = pure () from rfl, mE_pure]
    refine (hK _ (List.prefix_refl _)).trans (le_trans (le_of_eq ?_) hcε)
    rw [pow_zero, div_one]
  · exact le_trans (le_of_eq (mE_checkPowP hb hb32 hcε hK)) hε0

/-- **A loop with an invariant on its state and history**: if each step, from a state the
invariant holds of, escapes with at most its bound when the rest does from every state the
invariant holds of next, the loop does. -/
theorem mE_forIn_range_le {β : Type} (g : ℕ → β → KP (ForInStep β))
    (I : ℕ → β → List KEv → Prop) (b : ℕ → ℚ) (n : ℕ) {K : β → List KEv → ℚ}
    (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1)
    (hstep : ∀ i < n, ∀ s h (K' : ForInStep β → List KEv → ℚ), I i s h →
      (∀ r h, 0 ≤ K' r h) → (∀ r h, K' r h ≤ 1) →
      (∀ s' h', h <+: h' → I (i + 1) s' h' → K' (.yield s') h' ≤ b (i + 1)) →
      mE ε (g i s) K' h ≤ b i)
    (hfin : ∀ s h, I n s h → K s h ≤ b n) :
    ∀ (j i : ℕ), i + j = n → ∀ s h, I i s h → mE ε (forIn (List.range' i j) s g) K h ≤ b i
  | 0, i, hij, s, h, hI => by
    obtain rfl : i = n := by omega
    rw [List.range'_zero, mE_forIn_nil]
    exact hfin s h hI
  | j + 1, i, hij, s, h, hI => by
    rw [List.range'_succ, mE_forIn_cons]
    exact hstep i (by omega) s h _ hI (mloopK_nonneg hK0) (mloopK_le_one hK1) fun s' h' _ hI' =>
      mE_forIn_range_le g I b n hK0 hK1 hstep hfin j (i + 1) (by omega) s' h' hI'

/-- The verifier's last loop: the weights of all rounds. -/
theorem kweights_forIn (fa : ℕ → ℕ) : ∀ (l : List (List EF × List SparseStatement))
    (ch : List EF) (w : EF) (r : ℕ),
    ∃ ch' : List EF, (forIn l (ch, w, r) fun x s =>
      if s.2.2 > 0 then
        (pure (ForInStep.yield (List.drop (fa (s.2.2 - 1)) s.1,
          s.2.1 + roundWeights (List.drop (fa (s.2.2 - 1)) s.1) x.1 x.2, s.2.2 + 1)) : KP _)
      else pure (ForInStep.yield (s.1, s.2.1 + roundWeights s.1 x.1 x.2, s.2.2 + 1)))
      = pure (ch', w + wsum fa r ch l, r + l.length)
  | [], ch, w, r => ⟨ch, by simp [wsum]⟩
  | x :: l, ch, w, r => by
    by_cases hr : r > 0
    · obtain ⟨ch', h⟩ := kweights_forIn fa l (List.drop (fa (r - 1)) ch)
        (w + roundWeights (List.drop (fa (r - 1)) ch) x.1 x.2) (r + 1)
      refine ⟨ch', ?_⟩
      rw [List.forIn_cons]
      simp only [hr, ↓reduceIte, pure_bind]
      rw [h]
      simp only [wsum, hr, ↓reduceIte, List.length_cons]
      exact congrArg pure (Prod.ext rfl (Prod.ext (add_assoc _ _ _)
        (by show r + 1 + l.length = r + (l.length + 1); omega)))
    · obtain ⟨ch', h⟩ := kweights_forIn fa l ch (w + roundWeights ch x.1 x.2) (r + 1)
      refine ⟨ch', ?_⟩
      rw [List.forIn_cons]
      simp only [hr, ↓reduceIte, pure_bind]
      rw [h]
      simp only [wsum, hr, ↓reduceIte, List.length_cons]
      exact congrArg pure (Prod.ext rfl (Prod.ext (add_assoc _ _ _)
        (by show r + 1 + l.length = r + (l.length + 1); omega)))

/-! ## The trees' leaves -/

/-- A folding of the combination: the combination of the foldings. -/
theorem evalML_comb (lam : EF) (pt : List EF) {L : ℕ} {Ps : List (List EF)} (hne : Ps ≠ [])
    (hL : ∀ P ∈ Ps, P.length = L) :
    evalMultilinearByEvals (comb lam Ps) pt
      = evalUnivariate (Ps.map (evalMultilinearByEvals · pt)) lam :=
  comb_lin lam (evalMultilinearByEvals · pt) (fun A B h => by
    have e : List.zipWith (fun a b => a + lam * b) A B
        = List.zipWith (fun a b => 1 * a + lam * b) A B := by simp only [one_mul]
    rw [e, evalML_zipWith 1 lam pt A B h, one_mul]) hne hL

/-- **The first round's foldings**: the verifier's combination of the trees' folded leaves is the
folding of the combined leaves. -/
theorem folds_comb (lam : EF) {L : ℕ} (T : Word → ℕ → List EF) (hT : ∀ w j, (T w j).length = L)
    (ws : List Word) (hws : ws ≠ []) (idx : List ℕ) (cs : List EF) :
    ((List.range idx.length).map fun q => dotProduct (powers lam ws.length)
      ((ws.map fun w => idx.map fun j => evalMultilinearByEvals (T w j) cs).map
        fun folds => folds.getD q 0))
      = idx.map fun j => evalMultilinearByEvals (comb lam (ws.map fun w => T w j)) cs := by
  apply List.ext_getElem (by simp)
  intro q h1 h2
  have hq : q < idx.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.map_map]
  rw [dotProduct_powers lam _ _ (by simp), evalML_comb lam cs (by simpa using hws)
    (fun P hP => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hP
      exact hT w _), List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  simp [List.getD_eq_getElem?_getD, hq]

/-- The trees' leaves opened: the committed words', each folded. -/
theorem mE_openTrees {h : List KEv} (lh : ℕ) (idx : List ℕ) (base : Bool) (k : ℕ) (cs : List EF) :
    ∀ {roots : List (List F)} {ws : List Word},
      List.Forall₂ (fun r w => kwordOf h r = some w) roots ws → ∀ K : List (List EF) → List KEv → ℚ,
      mE ε (roots.mapM fun r => openLeavesP r lh idx base k cs) K h
        = if ∀ w ∈ ws, ∀ j ∈ idx, (leafOf w lh base k j).isSome = true then
            K (ws.map fun w => idx.map fun j => evalMultilinearByEvals (tableOf w lh base k j) cs) h
          else 0
  | [], [], _, K => by rw [List.mapM_nil, mE_pure]; simp
  | r :: roots, w :: ws, hf, K => by
    obtain ⟨hw, hrest⟩ := List.forall₂_cons.mp hf
    rw [List.mapM_cons, mE_seq, mE_openLeavesP hw]
    by_cases ha : ∀ j ∈ idx, (leafOf w lh base k j).isSome = true
    · rw [ite_eq_left ha]
      simp only [mE_seq, mE_pure]
      rw [mE_openTrees lh idx base k cs hrest]
      by_cases hl : ∀ w ∈ ws, ∀ j ∈ idx, (leafOf w lh base k j).isSome = true
      · rw [ite_eq_left hl, ite_eq_left (List.forall_mem_cons.mpr ⟨ha, hl⟩)]
        rfl
      · rw [ite_eq_right hl, ite_eq_right fun hall =>
          hl fun w' hw' => hall w' (List.mem_cons_of_mem _ hw')]
    · rw [ite_eq_right ha, ite_eq_right fun hall => ha (hall w List.mem_cons_self)]

/-! ## The invariant -/

/-- The first round's table: the trees' leaves combined with the powers of `lam`. -/
def table0 (cfg : WhirConfig) (ws : List Word) (lam : EF) (j : ℕ) : List EF :=
  comb lam (ws.map fun w => tableOf w (lh cfg 0) true (cfg.factorAt 0) j)

/-- **What holds between rounds**, after a round's folding sumcheck: the state's sizes, and the
claim is not the sum of the weights so far times any polynomial close to the round's folded
tree: the trees combined in the first round, the tree of the round's root after. -/
def MInv (cfg : WhirConfig) (a : ℕ → ℕ) (roots : List (List F)) (ws : List Word) (lam : EF)
    (i : ℕ) (s : MSt) (h : List KEv) : Prop :=
  s.2.2.2.2.1 = nv cfg (i + 1) ∧ s.2.2.2.2.2.1 = logDom cfg i ∧
  s.2.2.2.1.length = cum cfg.factorAt 0 (i + 1) ∧ s.2.1.length = cfg.factorAt i ∧
  s.1.length = i + 1 ∧
  Aff (nv cfg (i + 1)) (fun y => wsum cfg.factorAt 0 (s.2.2.2.1 ++ y) s.1) ∧
  ∃ u : ℕ → List EF, (∀ j, (u j).length = 2 ^ cfg.factorAt i) ∧
    (i = 0 → u = table0 cfg ws lam ∧ List.Forall₂ (fun r w => kwordOf h r = some w) roots ws) ∧
    (i ≠ 0 → ∃ w, kwordOf h s.2.2.2.2.2.2 = some w
      ∧ u = tableOf w (lh cfg i) false (cfg.factorAt i)) ∧
    ∀ Q, Close (2 ^ lh cfg i) (nv cfg (i + 1)) 0 (domPt (lh cfg i)) (a i)
        (fun j => bindAll s.2.1 (u j)) Q →
      s.2.2.1 ≠ cubeSum (nv cfg (i + 1)) fun y =>
        wsum cfg.factorAt 0 (s.2.2.2.1 ++ y) s.1 * evalMultilinearByEvals Q y

theorem forall₂_kwordOf_mono {h h' : List KEv} (hp : h <+: h') {roots : List (List F)}
    {ws : List Word} (hf : List.Forall₂ (fun r w => kwordOf h r = some w) roots ws) :
    List.Forall₂ (fun r w => kwordOf h' r = some w) roots ws :=
  hf.imp fun _ _ hw => kwordOf_mono hp hw

/-- **A round's leaves, opened and folded**: the foldings of the round's table. -/
theorem mE_roundFolds {roots : List (List F)} {ws : List Word} {lam : EF} {i : ℕ} {s : MSt}
    {h : List KEv} {u : ℕ → List EF} (hws : ws ≠ [])
    (h0 : i = 0 → u = table0 cfg ws lam
      ∧ List.Forall₂ (fun r w => kwordOf h r = some w) roots ws)
    (h1 : i ≠ 0 → ∃ w, kwordOf h s.2.2.2.2.2.2 = some w
      ∧ u = tableOf w (lh cfg i) false (cfg.factorAt i))
    (hld : s.2.2.2.2.2.1 = logDom cfg i) (idx : List ℕ) {β : Type} (f : List EF → KP β)
    {K : β → List KEv → ℚ} {c : ℚ} (hc : 0 ≤ c)
    (hK : mE ε (f (idx.map fun j => evalMultilinearByEvals (u j) s.2.1)) K h ≤ c) :
    mE ε (if i = 0 then do
        let perTree ← roots.mapM fun r =>
          openLeavesP r (s.2.2.2.2.2.1 - cfg.factorAt i) idx true (cfg.factorAt i) s.2.1
        let folds ← pure ((List.range idx.length).map fun q =>
          dotProduct (powers lam ws.length) (perTree.map fun folds => folds.getD q 0))
        f folds
      else do
        let folds ← openLeavesP s.2.2.2.2.2.2 (s.2.2.2.2.2.1 - cfg.factorAt i) idx false
          (cfg.factorAt i) s.2.1
        f folds) K h ≤ c := by
  have hlh : s.2.2.2.2.2.1 - cfg.factorAt i = lh cfg i := by rw [hld]; rfl
  rw [hlh]
  by_cases hi : i = 0
  · obtain ⟨hu, hf⟩ := h0 hi
    subst hi
    rw [ite_eq_left rfl, mE_seq, mE_openTrees _ _ _ _ _ hf]
    split
    · rw [mE_seq, mE_pure, folds_comb lam
        (fun w j => tableOf w (lh cfg 0) true (cfg.factorAt 0) j)
        (fun w j => length_tableOf _ _ _ _ _) ws hws]
      rw [hu] at hK
      exact hK
    · exact hc
  · obtain ⟨w, hw, hu⟩ := h1 hi
    rw [ite_eq_right hi, mE_seq, mE_openLeavesP hw]
    split
    · rw [hu] at hK
      exact hK
    · exact hc

/-! ## The combination and the next folding -/

set_option maxHeartbeats 1600000 in
/-- **The combination of a round's statements and the next folding sumcheck.** They escape with
at most the next list times the values, if the rest escapes nothing from every state the
invariant holds of. -/
theorem mE_mFrontP (p : MParams cfg ε n bpb) {roots : List (List F)} {ws : List Word} {lam : EF}
    {i : ℕ} (hi : i < cfg.nRounds) {s : MSt} {root : List F} {cons : List SparseStatement}
    {w' : Word} {h : List KEv} (hcv : s.2.2.2.2.1 = nv cfg (i + 1))
    (hld : s.2.2.2.2.2.1 = logDom cfg i)
    (hfc : s.2.2.2.1.length = cum cfg.factorAt 0 (i + 1)) (hrcs : s.1.length = i + 1)
    (hnum : ∀ st ∈ cons, st.totalNumVariables = nv cfg (i + 1))
    (hcnt : (rhsVals cons).length ≤ cfg.rounds[i]!.oodSamples + cfg.rounds[i]!.numQueries)
    (hAff : Aff (nv cfg (i + 1)) (fun y => wsum cfg.factorAt 0 (s.2.2.2.1 ++ y) s.1))
    (hw' : kwordOf h root = some w')
    (hcl : ∀ P, Close (2 ^ lh cfg (i + 1)) (nv cfg (i + 1 + 1)) (cfg.factorAt (i + 1))
        (domPt (lh cfg (i + 1))) (p.a (i + 1))
        (tableOf w' (lh cfg (i + 1)) false (cfg.factorAt (i + 1))) P →
      ¬ ((cubeSum (nv cfg (i + 1)) fun y =>
          wsum cfg.factorAt 0 (s.2.2.2.1 ++ y) s.1 * evalMultilinearByEvals P y) = s.2.2.1
        ∧ ∀ st ∈ cons, st.HoldsW P))
    {K' : ForInStep MSt → List KEv → ℚ} (hK0 : ∀ r h, 0 ≤ K' r h) (hK1 : ∀ r h, K' r h ≤ 1)
    (hK' : ∀ s' h', h <+: h' → MInv cfg p.a roots ws lam (i + 1) s' h' →
      K' (.yield s') h' ≤ 0) :
    mE ε (mFrontP cfg i s root cons) K' h ≤ mbd p i := by
  obtain ⟨rcs, scp, tg, fc, cv, ld, rt⟩ := s
  dsimp only at hcv hld hfc hrcs hAff hcl ⊢
  subst hcv hld
  have hb0 := mbd_nonneg p i
  have hk := p.fold_le (i + 1) hi
  have hnv : nv cfg (i + 1) = cfg.factorAt (i + 1) + nv cfg (i + 1 + 1) := by
    rw [nv_succ cfg (i + 1)]; omega
  obtain ⟨S, hS, hbad⟩ := gamma_all (W0 := fun y => wsum cfg.factorAt 0 (fc ++ y) rcs)
    (b := cfg.rounds[i]!.oodSamples + cfg.rounds[i]!.numQueries) true
    ((p.code (i + 1) hi).list _ _) hnum (by simpa using hcnt)
    (fun hf => absurd hf (by decide)) hcl
  unfold mFrontP
  simp only [mE_seq, mE_needP, mE_absorbZerosP, mE_pure]
  by_cases hd : decide ((if i = 0 then cfg.rsDomainInitialReductionFactor else 1)
      ≤ logDom cfg i) = true
  swap
  · rw [ite_eq_right hd]
    exact hb0
  rw [ite_eq_left hd]
  refine (mE_drawEFP_le_card S le_rfl
    (fun γ h' => mE_nonneg _ (fun _ _ => ite_nonneg' (hK0 _ _)) h')
    (fun γ => mE_le_one _ (fun _ _ => ite_zero_le (hK1 _ _) zero_le_one) _) fun γ hγ => ?_).trans ?_
  · have hAffγ : Aff (nv cfg (i + 1)) (fun y => wsum cfg.factorAt 0 (fc ++ y) rcs
        + roundWeights y (combineWhirConstraints tg cons γ true).2 cons) :=
      hAff.add (roundWeights_aff hnum _)
    refine mE_sumcheckP
      (FoldKept (2 ^ lh cfg (i + 1)) (nv cfg (i + 1 + 1)) (cfg.factorAt (i + 1))
        (domPt (lh cfg (i + 1))) (p.a (i + 1))
        (tableOf w' (lh cfg (i + 1)) false (cfg.factorAt (i + 1))) (nv cfg (i + 1))
        (fun y => wsum cfg.factorAt 0 (fc ++ y) rcs
          + roundWeights y (combineWhirConstraints tg cons γ true).2 cons))
      (p.ℓ (i + 1) * 2 + p.e (i + 1)) (p.fold_bits (i + 1) hi) _ le_rfl
      (by rw [zero_add]; exact p.hfold (i + 1) hi)
      (fun pre coeffs hA hlen => fold_step (p.code (i + 1) hi)
        (fun j _ => length_tableOf _ _ _ _ _) _ _ hlen hA)
      (fun _ _ => ite_nonneg' (hK0 _ _)) (fun _ _ => ite_zero_le (hK1 _ _) zero_le_one) _ h
      (foldKept_nil _ _ _ _ _ _ _ _) fun rounds value h'' hp' hA hclaim hl _ => ?_
    have hW' : ∀ y, wsum cfg.factorAt 0 (fc ++ rounds.map (·.2) ++ y)
          (rcs ++ [((combineWhirConstraints tg cons γ true).2, cons)])
        = wsum cfg.factorAt 0 (fc ++ (rounds.map (·.2) ++ y)) rcs
          + roundWeights (rounds.map (·.2) ++ y) (combineWhirConstraints tg cons γ true).2 cons :=
      fun y => wsum_step _ _ _ _ _ _ _ (by rw [hfc, hrcs])
    refine ite_zero_le ?_ le_rfl
    refine hK' _ h'' hp' ⟨(nv_succ cfg (i + 1)).symm, logDom_succ cfg i, ?_, by simp [hl], ?_, ?_,
      tableOf w' (lh cfg (i + 1)) false (cfg.factorAt (i + 1)),
      fun j => length_tableOf _ _ _ _ _, fun h0 => absurd h0 (Nat.succ_ne_zero i),
      fun _ => ⟨w', kwordOf_mono hp' hw', rfl⟩, ?_⟩
    · show (fc ++ rounds.map (·.2)).length = _
      rw [List.length_append, hfc, List.length_map, hl, cum_zero_succ cfg.factorAt (i + 1)]
    · show (rcs ++ [_]).length = _
      rw [List.length_append, hrcs]
      rfl
    · show Aff _ fun y => wsum cfg.factorAt 0 (fc ++ rounds.map (·.2) ++ y)
        (rcs ++ [((combineWhirConstraints tg cons γ true).2, cons)])
      simp only [hW']
      exact Aff.shift (k := cfg.factorAt (i + 1)) (n := nv cfg (i + 1 + 1))
        (W := fun y => wsum cfg.factorAt 0 (fc ++ y) rcs
          + roundWeights y (combineWhirConstraints tg cons γ true).2 cons)
        (sc := rounds.map (·.2)) (by rw [← hnv]; exact hAffγ) (by rw [List.length_map, hl])
    · intro Q hQ
      show value ≠ cubeSum _ fun y => wsum cfg.factorAt 0 (fc ++ rounds.map (·.2) ++ y)
        (rcs ++ [((combineWhirConstraints tg cons γ true).2, cons)]) * evalMultilinearByEvals Q y
      simp only [hW']
      exact next_clause hnv hAffγ (hbad γ hγ) hA hl hclaim hQ
  · rw [zero_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hS) (Nat.cast_nonneg _)

theorem ite_le_of {c : Prop} [Decidable c] {x b : ℚ} (hx : c → x ≤ b) (hb : 0 ≤ b) :
    (if c then x else 0) ≤ b := by
  split
  · next hc => exact hx hc
  · exact hb

/-- What a part escapes with is at least 0, as what follows it is. -/
macro "mE_nn " h:ident : tactic =>
  `(tactic| repeat (first | intro _ | apply mE_nonneg | apply ite_nonneg' | exact $h _ _))

/-- What a part escapes with is at most 1, as what follows it is. -/
macro "mE_le1 " h:ident : tactic =>
  `(tactic| repeat (first
    | intro _ | apply mE_le_one | (refine ite_zero_le ?_ zero_le_one) | exact $h _ _))

/-! ## The polynomials close to a round's tree -/

/-- **The polynomials close to a round's tree**: a list of the size the round's code gives. -/
noncomputable def mnear (p : MParams cfg ε n bpb) (i : ℕ) (hi : i ≤ cfg.nRounds) (w : Word) :
    List (List EF) :=
  Classical.choose ((p.code i hi).list (cfg.factorAt i)
    (tableOf w (lh cfg i) false (cfg.factorAt i)))

theorem length_mnear (p : MParams cfg ε n bpb) (i : ℕ) (hi : i ≤ cfg.nRounds) (w : Word) :
    (mnear p i hi w).length ≤ p.ℓ i :=
  (Classical.choose_spec ((p.code i hi).list (cfg.factorAt i)
    (tableOf w (lh cfg i) false (cfg.factorAt i)))).1

theorem mem_mnear (p : MParams cfg ε n bpb) (i : ℕ) (hi : i ≤ cfg.nRounds) (w : Word)
    {P : List EF}
    (hP : Close (2 ^ lh cfg i) (nv cfg (i + 1)) (cfg.factorAt i) (domPt (lh cfg i)) (p.a i)
      (tableOf w (lh cfg i) false (cfg.factorAt i)) P) : P ∈ mnear p i hi w :=
  (Classical.choose_spec ((p.code i hi).list (cfg.factorAt i)
    (tableOf w (lh cfg i) false (cfg.factorAt i)))).2 P hP

/-! ## A round -/

set_option maxHeartbeats 1600000 in
/-- **A round of the opening**: it escapes nothing, if the rest does from every state the
invariant holds of. -/
theorem mE_mRoundP (p : MParams cfg ε n bpb) {roots : List (List F)} {ws : List Word} {lam : EF}
    (hws : ws ≠ []) (hwn : ws.length = n) {i : ℕ} (hi : i < cfg.nRounds) {s : MSt}
    {h : List KEv} (hI : MInv cfg p.a roots ws lam i s h)
    {K' : ForInStep MSt → List KEv → ℚ} (hK0 : ∀ r h, 0 ≤ K' r h) (hK1 : ∀ r h, K' r h ≤ 1)
    (hK' : ∀ s' h', h <+: h' → MInv cfg p.a roots ws lam (i + 1) s' h' →
      K' (.yield s') h' ≤ 0) :
    mE ε (mRoundP cfg roots (powers lam n) i s) K' h ≤ 0 := by
  classical
  subst hwn
  obtain ⟨rcs, scp, tg, fc, cv, ld, rt⟩ := s
  obtain ⟨hcv, hld, hfc, hscp, hrcs, hAff, u, hu, h0, h1, hclause⟩ := hI
  dsimp only at hcv hld hfc hscp hrcs hAff h0 h1 hclause
  subst hcv hld
  have hε0 := p.eps_nonneg
  have hlen' : cfg.factorAt (i + 1) + nv cfg (i + 1 + 1) = nv cfg (i + 1) := by
    have := p.fold_le (i + 1) hi
    rw [nv_succ cfg (i + 1)]; omega
  unfold mRoundP
  simp only [mE_seq, mE_needP]
  refine ite_zero_le ?_ le_rfl
  refine (mE_parseCommitmentP_good (nv cfg (i + 1)) (p.ood_pos i hi)
    (fun root word pts => (mnear p (i + 1) hi
      ((kwordOf (h ++ [KEv.commit root word]) root).getD word)).Pairwise
        fun Q Q' => ∃ x ∈ pts, x ∉ sepSet (nv cfg (i + 1)) Q Q')
    ?_ ?_ h ?_ ?_).le
  · mE_nn hK0
  · mE_le1 hK1
  · -- the out-of-domain points separate the next list
    intro root word _
    refine le_trans (le_of_eq ?_) ((avgList_pairwise_le (sepSet (nv cfg (i + 1)))
      (card_sepSet_le _) _ (mnear p (i + 1) hi
        ((kwordOf (h ++ [KEv.commit root word]) root).getD word))).trans
      (le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.choose_le_choose 2 (length_mnear p (i + 1) hi _)))
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) (p.hood i hi)))
    exact congrArg _ (funext fun pts => by congr)
  · -- the queries
    intro root word pts values hr hlp hlv hgood
    have hw' : kwordOf (h ++ [KEv.commit root word] ++ [KEv.read values]) root
        = some ((kwordOf (h ++ [KEv.commit root word]) root).getD word) :=
      kwordOf_mono (List.prefix_append _ _) (kwordOf_commit h root word)
    generalize (kwordOf (h ++ [KEv.commit root word]) root).getD word = w' at hw' hgood ⊢
    refine mE_queryIndicesP_le hε0 _ _ (p.query_bits i hi.le)
      (missSet (2 ^ lh cfg i) (nv cfg (i + 1)) (domPt (lh cfg i)) (p.a i)
        (fun j => bindAll scp (u j))
        (fun Q => Close (2 ^ lh cfg (i + 1)) (nv cfg (i + 1 + 1)) (cfg.factorAt (i + 1))
            (domPt (lh cfg (i + 1))) (p.a (i + 1))
            (tableOf w' (lh cfg (i + 1)) false (cfg.factorAt (i + 1))) Q
          ∧ ∀ st ∈ (⟨nv cfg (i + 1), root, pts, embedEF values⟩ :
            WhirCommitment).oodsConstraints, st.HoldsW Q))
      (card_missSet_le fun Q hQ => by rw [hQ.1.1, hlen'])
      (mbd_nonneg p i) (p.hquery i hi) (by mE_nn hK0) (by mE_le1 hK1)
      fun idx h3 hp3 hl hlt hex => ?_
    have hph : h <+: h3 :=
      ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans hp3
    refine mE_roundFolds (s := (rcs, scp, tg, fc, nv cfg (i + 1), logDom cfg i, rt)) hws
      (fun e => ⟨(h0 e).1, forall₂_kwordOf_mono hph (h0 e).2⟩)
      (fun e => (h1 e).imp fun w hw => ⟨kwordOf_mono hph hw.1, hw.2⟩) rfl idx
      (fun folds => mFrontP cfg i (rcs, scp, tg, fc, nv cfg (i + 1), logDom cfg i, rt) root
        ((⟨nv cfg (i + 1), root, pts, embedEF values⟩ : WhirCommitment).oodsConstraints ++
          stirStatements (logDom cfg i - cfg.factorAt i) (nv cfg (i + 1)) idx folds))
      (mbd_nonneg p i) ?_
    dsimp only
    rw [stirStatements_map]
    refine mE_mFrontP p hi rfl rfl hfc hrcs ?_ ?_ hAff (kwordOf_mono hp3 hw') ?_ hK0 hK1
      fun s' h' hp' hI' => hK' s' h' (hph.trans hp') hI'
    · intro st hst
      rcases List.mem_append.mp hst with h1 | h1
      · exact ood_numVars _ st h1
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
        rfl
    · rw [rhsVals_append, List.length_append]
      exact Nat.add_le_add ((length_rhsVals_ood _).trans hlp.le)
        (le_of_eq ((length_rhsVals_queries (logDom cfg i - cfg.factorAt i) (nv cfg (i + 1)) scp
          u idx).trans hl))
    · intro Q hQ ⟨hsum, hall⟩
      have hQlen : Q.length = 2 ^ nv cfg (i + 1) := by rw [hQ.1, hlen']
      by_cases hcf : Close (2 ^ lh cfg i) (nv cfg (i + 1)) 0 (domPt (lh cfg i)) (p.a i)
          (fun j => bindAll scp (u j)) Q
      · exact hclause Q hcf hsum.symm
      · obtain ⟨j, hj, hjG⟩ := hex
        apply hjG
        rw [missSet_eq (Q := Q) (fun Q₁ Q₂ h₁ h₂ => eq_of_sep hgood
            (mem_mnear p (i + 1) hi _ h₁.1) (mem_mnear p (i + 1) hi _ h₂.1)
            (by rw [h₁.1.1, hlen']) (by rw [h₂.1.1, hlen'])
            (ood_agree (c := ⟨nv cfg (i + 1), root, pts, embedEF values⟩)
              (by simp [length_embedEF, hlv, hlp]) (by rw [h₁.1.1, hlen'])
              (by rw [h₂.1.1, hlen']) h₁.2 h₂.2))
          ⟨hQ, fun st hst => hall st (List.mem_append_left _ hst)⟩ hcf]
        exact (query_holds_iff (hlt j hj) (by rw [hu, hscp]) hQlen).mp
          (hall _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))

/-! ## The last round -/

/-- The verifier's last test of the foldings: each is the polynomial sent's value. -/
theorem zip_map_all {f g : ℕ → EF} : ∀ {idx : List ℕ},
    ((List.zip idx (idx.map f)).all fun x => g x.1 == x.2) = true → ∀ j ∈ idx, g j = f j
  | [], _ => fun _ hj => absurd hj List.not_mem_nil
  | a :: l, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      beq_iff_eq] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact zip_map_all h.2 j hj

/-- The verifier's last test, at an index: the folded tree has the polynomial sent's leaf. -/
theorem final_check_iff' {N m lh : ℕ} {u : ℕ → List EF} {cs F : List EF} {j : ℕ} (hj : j < N)
    (hu : (u j).length = 2 ^ cs.length) (hF : F.length = 2 ^ m) :
    evalUnivariate F (domPt lh j) = evalMultilinearByEvals (u j) cs
      ↔ j ∈ Agr N m 0 (domPt lh) (fun j => bindAll cs (u j)) (evalsOf m F) := by
  rw [mem_Agr, bindAll_eq_singleton cs _ hu, encLeaf_zero (length_evalsOf m F),
    evalML_evalsOf_expand m F _ hF]
  simp [hj, eq_comm]

set_option maxHeartbeats 1600000 in
/-- **The last round of the opening**: it escapes nothing. -/
theorem mE_mFinalP (p : MParams cfg ε n bpb) {roots : List (List F)} {ws : List Word} {lam : EF}
    (hR : 1 ≤ cfg.nRounds) {s : MSt} {h : List KEv}
    (hI : MInv cfg p.a roots ws lam cfg.nRounds s h) {K : Unit → List KEv → ℚ}
    (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1) :
    mE ε (mFinalP cfg s) K h ≤ 0 := by
  classical
  obtain ⟨rcs, scp, tg, fc, cv, ld, rt⟩ := s
  obtain ⟨hcv, hld, hfc, hscp, hrcs, hAff, u, hu, -, h1, hclause⟩ := hI
  dsimp only at hcv hld hfc hscp hrcs hAff h1 hclause
  subst hcv hld
  obtain ⟨w, hw, rfl⟩ := h1 (by omega)
  have hε0 := p.eps_nonneg
  unfold mFinalP
  simp only [mE_seq, mE_needP]
  refine ite_zero_le ?_ le_rfl
  refine (mE_readEFsP (Nat.pow_pos (by norm_num)) fun values hlv => ?_).le
  have hF : (embedEF values).length = 2 ^ nv cfg (cfg.nRounds + 1) := by
    rw [length_embedEF, hlv]; omega
  refine mE_queryIndicesP_le hε0 _ _ (p.query_bits _ le_rfl)
    (missSet (2 ^ lh cfg cfg.nRounds) (nv cfg (cfg.nRounds + 1)) (domPt (lh cfg cfg.nRounds))
      (p.a cfg.nRounds)
      (fun j => bindAll scp (tableOf w (lh cfg cfg.nRounds) false (cfg.factorAt cfg.nRounds) j))
      (· = evalsOf (nv cfg (cfg.nRounds + 1)) (embedEF values)))
    (card_missSet_le fun Q hQ => by rw [hQ, length_evalsOf]) le_rfl
    (by rw [zero_add]; exact p.hlast) (by mE_nn hK0) (by mE_le1 hK1)
    fun idx h3 hp3 hl hlt hex => ?_
  refine le_trans (le_of_eq (mE_openLeavesP
    (kwordOf_mono ((List.prefix_append _ _).trans hp3) hw) _ _ _ _ _ _)) ?_
  refine ite_zero_le ?_ le_rfl
  refine ite_le_of (fun hall => ?_) le_rfl
  by_cases hcf : Close (2 ^ lh cfg cfg.nRounds) (nv cfg (cfg.nRounds + 1)) 0
      (domPt (lh cfg cfg.nRounds)) (p.a cfg.nRounds)
      (fun j => bindAll scp (tableOf w (lh cfg cfg.nRounds) false (cfg.factorAt cfg.nRounds) j))
      (evalsOf (nv cfg (cfg.nRounds + 1)) (embedEF values))
  · -- the polynomial sent is a folding of a close one: the last sumcheck
    have hne := hclause _ hcf
    refine mE_sumcheckP
      (SumcheckKept 2 (gSum (nv cfg (cfg.nRounds + 1)) (nv cfg (cfg.nRounds + 1))
        (fun y => wsum cfg.factorAt 0 (fc ++ y) rcs)
        (evalsOf (nv cfg (cfg.nRounds + 1)) (embedEF values))) (nv cfg (cfg.nRounds + 1)))
      2 (bits := 0) (by norm_num) tg le_rfl
      (by rw [zero_add, pow_zero, div_one]; exact_mod_cast p.hfinal)
      (fun pre coeffs hA hlen => ⟨sumcheckBad 2 _ (nv cfg (cfg.nRounds + 1) - pre.length - 1)
        (sumcheckPoint pre) coeffs, card_sumcheckBad_le _ _ _ hlen.le,
        fun c hc => sumcheckKept_snoc hA hc⟩)
      (by mE_nn hK0) (by mE_le1 hK1)
      _ h3 (sumcheckKept_nil _ _ _)
      fun rounds value' h4 hp4 hA hclaim hlr _ => ?_
    obtain ⟨ch', hwl⟩ := kweights_forIn cfg.factorAt rcs (fc ++ rounds.map (·.2)) 0 0
    have hfc' := final_claim hAff hne hA hlr hclaim
    dsimp only at hfc' ⊢
    rw [hwl, mE_pure]
    dsimp only
    rw [zero_add, ite_eq_right fun e => hfc' (beq_iff_eq.mp e)]
  · -- it is not: a query falls where the folded tree differs from it
    exfalso
    obtain ⟨j, hj, hjG⟩ := hex
    apply hjG
    rw [missSet_eq (C := fun x => x = evalsOf (nv cfg (cfg.nRounds + 1)) (embedEF values))
      (fun _ _ h₁ h₂ => h₁.trans h₂.symm) rfl hcf]
    exact (final_check_iff' (hlt j hj) (by rw [length_tableOf, hscp]) hF).mp
      (zip_map_all
        (f := fun j => evalMultilinearByEvals
          (tableOf w (lh cfg cfg.nRounds) false (cfg.factorAt cfg.nRounds) j) scp)
        (g := fun j => evalUnivariate (embedEF values) (domPt (lh cfg cfg.nRounds) j)) hall j hj)

/-! ## The first batch -/

/-- Bad challenges for none of at most `L` candidates. -/
theorem bad_all_le {ι : Type} (cs : List ι) {L : ℕ} (hcs : cs.length ≤ L) (b : ℕ)
    (P : ι → EF → Prop) (h : ∀ i ∈ cs, ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, P i c) :
    ∃ S : Finset EF, S.card ≤ L * b ∧ ∀ c ∉ S, ∀ i ∈ cs, P i c :=
  (exists_bad_all cs b P h).imp fun _ hS => ⟨hS.1.trans (Nat.mul_le_mul_right _ hcs), hS.2⟩

/-- **The tuples of polynomials close to the trees**: as many as the list's size to the power of
the number of trees. -/
theorem tuples_list {α β : Type} (R : α → β → Prop) (ℓ : ℕ)
    (hR : ∀ a, ∃ cl : List β, cl.length ≤ ℓ ∧ ∀ b, R a b → b ∈ cl) :
    ∀ l : List α, ∃ T : List (List β), T.length ≤ ℓ ^ l.length
      ∧ ∀ bs, List.Forall₂ R l bs → bs ∈ T
  | [] => ⟨[[]], by simp, fun bs h => by simpa using List.forall₂_nil_left_iff.mp h⟩
  | a :: l => by
    obtain ⟨cl, hcl, hmem⟩ := hR a
    obtain ⟨T, hT, hTm⟩ := tuples_list R ℓ hR l
    refine ⟨(List.product cl T).map fun x => x.1 :: x.2, ?_, fun bs h => ?_⟩
    · rw [List.length_map, List.length_cons]
      exact (le_of_eq (List.length_product cl T)).trans
        ((Nat.mul_le_mul hcl hT).trans (le_of_eq (pow_succ' ℓ l.length).symm))
    · obtain ⟨b, bs', hb, hbs, rfl⟩ := List.forall₂_cons_left_iff.mp h
      exact List.mem_map.mpr ⟨(b, bs'), List.pair_mem_product.mpr ⟨hmem b hb, hTm bs' hbs⟩, rfl⟩

/-- Lists not related throughout are not at an index. -/
theorem exists_fail_of_not_forall₂ {α β : Type} {R : α → β → Prop} (da : α) (db : β) :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → ¬ List.Forall₂ R l₁ l₂ →
      ∃ i < l₁.length, ¬ R (l₁.getD i da) (l₂.getD i db)
  | [], [], _, h => absurd List.Forall₂.nil h
  | a :: l₁, b :: l₂, hl, h => by
    by_cases hab : R a b
    · obtain ⟨i, hi, hR⟩ := exists_fail_of_not_forall₂ da db (by simpa using hl)
        (fun hf => h (List.Forall₂.cons hab hf))
      exact ⟨i + 1, by simpa using hi, by simpa using hR⟩
    · exact ⟨0, by simp, by simpa using hab⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem forall₂_right_mem {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β},
    List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil, _, hb => absurd hb List.not_mem_nil
  | _, _, .cons hab hf, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hR⟩ := forall₂_right_mem hf b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

theorem getD_map_of_lt {α β : Type} (f : α → β) {l : List α} {i : ℕ} (hi : i < l.length) (d : α)
    (d' : β) : (l.map f).getD i d' = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_mem_of_lt {α : Type} {l : List α} {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

/-- The out-of-domain statements have as many values as there are points, if as many answers. -/
theorem length_rhsVals_ood_eq (c : WhirCommitment)
    (h : c.oodAnswers.length = c.oodPoints.length) :
    (rhsVals c.oodsConstraints).length = c.oodPoints.length := by
  unfold WhirCommitment.oodsConstraints
  generalize c.oodPoints = pts at h ⊢
  generalize c.oodAnswers = ans at h ⊢
  induction pts generalizing ans with
  | nil => simp [rhsVals]
  | cons p pts ih =>
    cases ans with
    | nil => simp at h
    | cons a ans =>
      have := ih ans (by simpa using h)
      simp only [rhsVals, List.zipWith_cons_cons, List.flatMap_cons, List.length_append,
        List.length_map, List.length_cons, List.length_nil] at this ⊢
      omega

theorem validGroup_numVars {nvars : ℕ} {g : List SparseStatement} (h : validGroup nvars g = true) :
    ∀ st ∈ g, st.totalNumVariables = nvars := by
  intro st hst
  unfold validGroup at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, -⟩, -⟩, -⟩ := h.2 st hst
  exact h1

theorem mE_checkPowP_le (hε0 : 0 ≤ ε) {bits : ℕ} (hb32 : bits ≤ 32) {K : Unit → List KEv → ℚ}
    {c : ℚ} (hcε : c / 2 ^ bits ≤ ε) {h : List KEv} (hK : ∀ h', h <+: h' → K () h' ≤ c) :
    mE ε (checkPowP bits) K h ≤ ε := by
  by_cases hb : bits = 0
  · subst hb
    rw [show checkPowP 0 = pure () from rfl, mE_pure]
    refine (hK _ (List.prefix_refl _)).trans (le_trans (le_of_eq ?_) hcε)
    rw [pow_zero, div_one]
  · exact le_trans (le_of_eq (mE_checkPowP hb hb32 hcε hK)) hε0

theorem length_table0 (ws : List Word) (hws : ws ≠ []) (lam : EF) (j : ℕ) :
    (table0 cfg ws lam j).length = 2 ^ cfg.factorAt 0 :=
  length_comb lam (by simpa using hws) fun P hP => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hP
    exact length_tableOf _ _ _ _ _

set_option maxHeartbeats 6400000 in
/-- **The terminal opening is sound round by round.** For a configuration with parameters, words
committed under the roots, and groups of statements each of at most `M` values: if no
polynomials, each close to its tree's word, satisfy each its group's statements, the opening's
first challenge escapes with at most the tuples of close polynomials times the values, over the
field, whatever follows the opening. -/
theorem opening_many_sound (p : MParams cfg ε n bpb) {roots : List (List F)} {ws : List Word}
    {groups : List (List SparseStatement)} {M : ℕ} (K : Unit → List KEv → ℚ) (h : List KEv)
    (hws : List.Forall₂ (fun r w => kwordOf h r = some w) roots ws) (hn : roots.length = n)
    (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1)
    (hM : ∀ g ∈ groups, (rhsVals g).length ≤ M)
    (hno : ∀ Ps : List (List EF), List.Forall₂ (fun w P =>
        Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
          (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) ws Ps →
      ¬ List.Forall₂ (fun g P => ∀ st ∈ g, st.HoldsW P) groups Ps) :
    mE ε (verifyWhirManyP cfg bpb roots groups) K h
      ≤ ((p.ℓ 0 ^ n * (M - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ) := by
  classical
  have hb0 : (0 : ℚ) ≤ ((p.ℓ 0 ^ n * (M - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hε0 := p.eps_nonneg
  have hwl : ws.length = roots.length := hws.length_eq.symm
  rw [verifyWhirManyP_eq]
  simp only [mE_seq, mE_needP, mE_absorbZerosP]
  refine ite_le_of (fun hc1 => ?_) hb0
  refine ite_le_of (fun hc2 => ?_) hb0
  refine ite_le_of (fun hc3 => ?_) hb0
  refine ite_le_of (fun hc4 => ?_) hb0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2 hc3
  obtain ⟨⟨⟨hood0, hn2⟩, -⟩, hgl⟩ := hc3
  obtain ⟨⟨-, hR⟩, -⟩ := hc2
  obtain rfl : groups.length = n := hgl.trans hn
  rw [hn]
  rw [hn] at hwl hn2
  have hws0 : ws ≠ [] := fun e => by rw [e] at hwl; simp at hwl; omega
  have hnv0 : ∀ g ∈ groups, ∀ st ∈ g, st.totalNumVariables = nv cfg 0 := fun g hg => by
    rw [nv_zero]
    exact validGroup_numVars (List.all_eq_true.mp hc4 g hg)
  have hk := p.fold_le 0 (Nat.zero_le _)
  have hnv : nv cfg 0 = cfg.factorAt 0 + nv cfg 1 := by rw [nv_succ]; omega
  -- the tuples of polynomials close to the trees
  obtain ⟨tuples, htl, htm⟩ := tuples_list (fun (w : Word) (P : List EF) =>
    Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
      (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) (p.ℓ 0)
    (fun w => (p.code 0 (Nat.zero_le _)).list _ _) ws
  rw [hwl] at htl
  have hPlen : ∀ Ps : List (List EF), List.Forall₂ (fun w P =>
      Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
        (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) ws Ps →
      Ps.length = groups.length ∧ ∀ P ∈ Ps, P.length = 2 ^ (cfg.factorAt 0 + nv cfg 1) :=
    fun Ps hPs => ⟨hPs.length_eq.symm.trans hwl, fun P hP => by
      obtain ⟨w, _, hc⟩ := forall₂_right_mem hPs P hP
      exact hc.1⟩
  -- the groups' challenge
  obtain ⟨Sγ, hSγ, hγ⟩ := bad_all_le tuples htl (M - 1)
    (fun Ps γ => List.Forall₂ (fun w P =>
        Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
          (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) ws Ps →
      ∃ i < groups.length,
        dotProduct (rhsVals (groups.getD i [])) (powers γ (rhsVals (groups.getD i [])).length)
          ≠ inner (nv cfg 0) (powers γ (rhsVals (groups.getD i [])).length) (groups.getD i [])
            (Ps.getD i []))
    (fun Ps _ => by
      by_cases hPs : List.Forall₂ (fun w P =>
          Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
            (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) ws Ps
      · obtain ⟨i, hi, hfail⟩ := exists_fail_of_not_forall₂ [] [] (hPlen Ps hPs).1.symm
          (hno Ps hPs)
        obtain ⟨S, hS, hbad⟩ := gamma_step (hnv0 _ (getD_mem_of_lt hi [])) hfail
        exact ⟨S, hS.trans (Nat.sub_le_sub_right (hM _ (getD_mem_of_lt hi [])) 1),
          fun γ hγ _ => ⟨i, hi, hbad γ hγ⟩⟩
      · exact ⟨∅, by simp, fun _ _ hh => absurd hh hPs⟩)
  refine (mE_drawEFP_le_card Sγ le_rfl (by mE_nn hK0) (by mE_le1 hK1)
    fun γ hγg => ?_).trans (by
      rw [zero_add]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hSγ) (Nat.cast_nonneg _))
  -- the sums on the other polynomials
  refine (mE_readEFsP (Nat.mul_pos (by omega) (by omega)) fun values _ => ?_).le
  generalize embedEF values = crossValues
  refine mE_checkPowP_le hε0 p.batch_bits p.hlambda fun h₁ hp₁ => ?_
  -- the trees' challenge
  obtain ⟨Sb, hSb, hbatch⟩ := p.batch
    (ws.map fun w => tableOf w (lh cfg 0) true (cfg.factorAt 0)) (by rw [List.length_map, hwl])
    (fun u hu j => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
      exact length_tableOf _ _ _ _ _)
  obtain ⟨Sl, hSl, hlam⟩ := bad_all_le tuples htl (groups.length - 1)
    (fun Ps lam => List.Forall₂ (fun w P =>
        Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
          (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) ws Ps →
      ∃ i < groups.length,
        evalUnivariate ((List.range groups.length).map
            (crossAt groups.length (groups.map rhsVals)
              ((groups.map rhsVals).map fun vs => powers γ vs.length) crossValues i)) lam
          ≠ inner (nv cfg 0) (powers γ (rhsVals (groups.getD i [])).length) (groups.getD i [])
            (comb lam Ps))
    (fun Ps hPm => by
      by_cases hPs : List.Forall₂ (fun w P =>
          Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
            (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) ws Ps
      · obtain ⟨i, hi, hne⟩ := hγ γ hγg Ps hPm hPs
        obtain ⟨hPl, hPL⟩ := hPlen Ps hPs
        have hcii : crossAt groups.length (groups.map rhsVals)
            ((groups.map rhsVals).map fun vs => powers γ vs.length) crossValues i i
            = dotProduct (rhsVals (groups.getD i []))
              (powers γ (rhsVals (groups.getD i [])).length) := by
          unfold crossAt
          rw [ite_eq_left rfl, List.map_map, getD_map_of_lt rhsVals hi [] [],
            getD_map_of_lt _ hi [] []]
          rfl
        obtain ⟨S, hS, hbad⟩ := lambda_step (nv := nv cfg 0)
          (co := powers γ (rhsVals (groups.getD i [])).length) (stm := groups.getD i [])
          (Ps := Ps) (fun e => by rw [e] at hPl; simp at hPl; omega) hPL
          (row := (List.range groups.length).map
            (crossAt groups.length (groups.map rhsVals)
              ((groups.map rhsVals).map fun vs => powers γ vs.length) crossValues i))
          (by rw [List.length_map, List.length_range, hPl]) (fun e => hne (by
            have := congrArg (fun l : List EF => l.getD i 0) e
            rw [getD_map_range _ _ hi, getD_map_of_lt _ (hPl ▸ hi) [] 0, hcii] at this
            exact this))
        exact ⟨S, hS.trans (by rw [hPl]), fun lam hl _ => ⟨i, hi, hbad lam hl⟩⟩
      · exact ⟨∅, by simp, fun _ _ hh => absurd hh hPs⟩)
  refine (mE_drawEFP_le_card (Sl ∪ Sb) le_rfl (by mE_nn hK0) (by mE_le1 hK1)
    fun lam hlg => ?_).trans (by
      rw [zero_add]
      exact div_le_div_of_nonneg_right (by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add hSl hSb))
        (Nat.cast_nonneg _))
  have hQ : ∀ Q, Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
      (table0 cfg ws lam) Q → ∃ i < groups.length,
        evalUnivariate ((List.range groups.length).map
            (crossAt groups.length (groups.map rhsVals)
              ((groups.map rhsVals).map fun vs => powers γ vs.length) crossValues i)) lam
          ≠ inner (nv cfg 0) (powers γ (rhsVals (groups.getD i [])).length) (groups.getD i [])
            Q := by
    intro Q hQc
    obtain ⟨Ps, hPs, rfl⟩ := hbatch lam (fun hm => hlg (Finset.mem_union_right _ hm)) Q (by
      have e : (fun j => comb lam ((ws.map fun w => tableOf w (lh cfg 0) true
          (cfg.factorAt 0)).map (· j))) = table0 cfg ws lam := by
        funext j
        rw [List.map_map]
        rfl
      rw [e]
      exact hQc)
    have hPs' := List.forall₂_map_left_iff.mp hPs
    exact hlam lam (fun hm => hlg (Finset.mem_union_left _ hm)) Ps (htm Ps hPs') hPs'
  -- the out-of-domain points and answers
  refine (mE_drawEFsP_le _ (by mE_nn hK0)).trans
    ((avgList_mono _ fun pts hlp => ?_).trans (avgList_const _ 0).le)
  refine (mE_readEFsP hood0 fun ans hla => ?_).le
  have hans : (embedEF ans).length = cfg.commitmentOodSamples := by
    rw [length_embedEF, hla]; omega
  generalize embedEF ans = oodAnswers at hans ⊢
  -- the claim's challenge
  obtain ⟨cl0, hcl0, hmem0⟩ := (p.code 0 (Nat.zero_le _)).list (cfg.factorAt 0)
    (table0 cfg ws lam)
  obtain ⟨Sθ, hSθ, hθ⟩ := bad_all_le cl0 hcl0 (cfg.commitmentOodSamples + groups.length - 1)
    (fun Q θ => Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
        (table0 cfg ws lam) Q →
      batchClaim cfg.commitmentOodSamples groups.length oodAnswers
          (crossAt groups.length (groups.map rhsVals)
            ((groups.map rhsVals).map fun vs => powers γ vs.length) crossValues) lam θ
        ≠ cubeSum (nv cfg 0) fun y => roundWeights y
          (batchCoefficients cfg.commitmentOodSamples groups.length
            ((groups.map rhsVals).map fun vs => powers γ vs.length) θ)
          ((⟨cfg.numVariables, [], pts, oodAnswers⟩ : WhirCommitment).oodsConstraints
            ++ groups.flatten) * evalMultilinearByEvals Q y)
    (fun Q _ => by
      by_cases hQc : Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
          (table0 cfg ws lam) Q
      · obtain ⟨i, hi, hrow⟩ := hQ Q hQc
        obtain ⟨S, hS, hbad⟩ := batch_theta (nv := nv cfg 0) groups
          (oods := (⟨cfg.numVariables, [], pts, oodAnswers⟩ : WhirCommitment).oodsConstraints)
          (oodAnswers := oodAnswers) Q γ lam
          (crossAt groups.length (groups.map rhsVals)
            ((groups.map rhsVals).map fun vs => powers γ vs.length) crossValues)
          ((length_rhsVals_ood_eq _ (hans.trans hlp.symm)).trans hlp) hans hi hrow
        exact ⟨S, hS, fun θ hθ' _ => hbad θ hθ'⟩
      · exact ⟨∅, by simp, fun _ _ hh => absurd hh hQc⟩)
  refine (mE_drawEFP_le_card Sθ le_rfl (by mE_nn hK0) (by mE_le1 hK1)
    fun θ hθg => ?_).trans (by
      rw [zero_add]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hSθ) (Nat.cast_nonneg _)).trans
        p.htheta)
  -- the first folding
  have hnum0 : ∀ st ∈ (⟨cfg.numVariables, [], pts, oodAnswers⟩ : WhirCommitment).oodsConstraints
      ++ groups.flatten, st.totalNumVariables = nv cfg 0 := by
    intro st hst
    rcases List.mem_append.mp hst with h1 | h1
    · rw [nv_zero]
      exact ood_numVars _ st h1
    · obtain ⟨g, hg, hstg⟩ := List.mem_flatten.mp h1
      exact hnv0 g hg st hstg
  have hAffW := roundWeights_aff hnum0
    (batchCoefficients cfg.commitmentOodSamples groups.length
      ((groups.map rhsVals).map fun vs => powers γ vs.length) θ)
  have hw1 : ∀ (ch co : List EF) (stm : List SparseStatement),
      wsum cfg.factorAt 0 ch [(co, stm)] = roundWeights ch co stm := fun ch co stm => by
    simp [wsum]
  refine mE_sumcheckP
    (FoldKept (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
      (table0 cfg ws lam) (nv cfg 0)
      (fun y => roundWeights y (batchCoefficients cfg.commitmentOodSamples groups.length
          ((groups.map rhsVals).map fun vs => powers γ vs.length) θ)
        ((⟨cfg.numVariables, [], pts, oodAnswers⟩ : WhirCommitment).oodsConstraints
          ++ groups.flatten)))
    (p.ℓ 0 * 2 + p.e 0) (p.fold_bits 0 (Nat.zero_le _)) _ le_rfl
    (by rw [zero_add]; exact p.hfold 0 (Nat.zero_le _))
    (fun pre coeffs hA hlen => fold_step (p.code 0 (Nat.zero_le _))
      (fun j _ => length_table0 ws hws0 lam j) _ _ hlen hA)
    (by mE_nn hK0) (by mE_le1 hK1) _ _ (foldKept_nil _ _ _ _ _ _ _ _)
    fun rounds value h' hp' hA hclaim hl _ => ?_
  -- the rounds
  have hph : h <+: h' :=
    ((List.prefix_append _ _).trans hp₁).trans ((List.prefix_append _ _).trans hp')
  refine mE_forIn_range_le (mRoundP cfg roots (powers lam groups.length))
    (MInv cfg p.a roots ws lam) (fun _ => 0) cfg.nRounds
    (K := fun s h => mE ε (mFinalP cfg s) K h) (by mE_nn hK0) (by mE_le1 hK1)
    (fun i hi s h K' hI hK0' hK1' hK' => mE_mRoundP p hws0 hwl hi hI hK0' hK1' hK')
    (fun s h hI => mE_mFinalP p hR hI hK0 hK1) cfg.nRounds 0 (by omega) _ h'
    ⟨by rw [nv_succ, nv_zero], by simp [logDom], ?_, by simp [hl], rfl, ?_,
      table0 cfg ws lam, length_table0 ws hws0 lam,
      fun _ => ⟨rfl, forall₂_kwordOf_mono hph hws⟩, fun h0 => absurd rfl h0, ?_⟩
  · show (rounds.map (·.2)).length = _
    rw [List.length_map, hl, cum_zero_succ]
    simp [cum]
  · show Aff _ fun y => wsum cfg.factorAt 0 (rounds.map (·.2) ++ y) [_]
    simp only [hw1]
    exact Aff.shift (k := cfg.factorAt 0) (n := nv cfg 1) (by rw [← hnv]; exact hAffW)
      (sc := rounds.map (·.2)) (by rw [List.length_map, hl])
  · intro Q hQc
    show value ≠ cubeSum _ fun y =>
      wsum cfg.factorAt 0 (rounds.map (·.2) ++ y) [_] * evalMultilinearByEvals Q y
    simp only [hw1]
    exact next_clause hnv hAffW (fun P hP => hθ θ hθg P (hmem0 P hP) hP) hA hl hclaim hQc

end ZkLeanVM.Terminal
