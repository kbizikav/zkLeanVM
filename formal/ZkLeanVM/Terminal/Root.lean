module

public import ZkLeanVM.Terminal.Opening
public import ZkLeanVM.Terminal.Kept
public import ZkLeanVM.Whir.Open
public import ZkLeanVM.Range

@[expose] public section

/-!
# The terminal verifier is sound round by round

Each group of challenges of the terminal verifier's program (`terminalBodyP`), every byte drawn
uniform, escapes with at most `ε`: the conditions of `GoodT` are kept challenge by challenge for
every tuple of polynomials close to the committed words, and at the opening no such tuple
satisfies the statements, or the program the fixed polynomial holds has a valid execution.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup ZkLeanVM.Vm
open ZkLeanVM.Fs (ZkHeader Word avg avgList avgList_le_seq exists_bad_all exists_bad_some SumcheckKept sumcheckKept_nil
  sumcheckKept_snoc GammaOk BetaKept gammaOk_step betaKept_nil betaKept_step)
open ZkLeanVM.Whir

variable {ε : ℚ} {cfg : WhirConfig}

/-! ## Steps -/

/-- **Challenges each of which has few bad values**, given those before it. -/
theorem mE_drawEFsP_seq (A : List EF → Prop) (b n : ℕ) {κ : ℚ} (hκ : 0 ≤ κ)
    (hstep : ∀ pre, pre.length < n → A pre →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A (pre ++ [c]))
    (hA : A []) {K : List EF → List KEv → ℚ} {h : List KEv} (hK0 : ∀ a h, 0 ≤ K a h)
    (hK1 : ∀ a h, K a h ≤ 1) (hK : ∀ cs, cs.length = n → A cs → K cs h ≤ κ) :
    mE ε (drawEFsP n) K h ≤ κ + (n * b : ℚ) / (Fintype.card EF : ℚ) := by
  classical
  exact (mE_drawEFsP_le n hK0).trans
    (avgList_le_seq A b n hκ hstep (fun cs => hK1 cs h) hK hA)

theorem mE_consumedP {K : Unit → List KEv → ℚ} {h : List KEv} :
    mE ε consumedP K h = K () h := rfl

theorem mE_readEFsP_zero {K : List EF → List KEv → ℚ} {h : List KEv} :
    mE ε (readEFsP 0) K h = K [] h := rfl

/-- **Messages read one after another**: nothing escapes if one of them is not empty, each
followed by a group that escapes with at most `ε`. -/
theorem mE_mapM_readEFsP {ι : Type} (hε0 : 0 ≤ ε) (c : ι → ℕ) :
    ∀ (l : List ι) (K : List (List EF) → List KEv → ℚ) (h : List KEv),
    (∀ outs h', h <+: h' → List.Forall₂ (fun s (v : List EF) => v.length = c s) l outs →
      K outs h' ≤ ε) →
    mE ε (l.mapM fun s => readEFsP (c s)) K h ≤ ε
      ∧ ((∃ s ∈ l, 0 < c s) → mE ε (l.mapM fun s => readEFsP (c s)) K h ≤ 0)
  | [], K, h, hK => by
    rw [List.mapM_nil, mE_pure]
    exact ⟨hK [] h (List.prefix_refl _) .nil, fun ⟨s, hs, _⟩ => absurd hs List.not_mem_nil⟩
  | a :: l, K, h, hK => by
    rw [List.mapM_cons, mE_seq]
    by_cases ha : 0 < c a
    · have h0 : mE ε (readEFsP (c a)) (fun x h => mE ε (do
          let ys ← l.mapM fun s => readEFsP (c s)
          pure (x :: ys)) K h) h = 0 := by
        refine mE_readEFsP ha fun values hl => ?_
        rw [mE_seq]
        refine (mE_mapM_readEFsP hε0 c l _ _ fun outs h' hp hf => ?_).1
        rw [mE_pure]
        exact hK _ _ ((List.prefix_append _ _).trans hp)
          (.cons (by rw [length_embedEF, hl]; omega) hf)
      exact ⟨h0.le.trans hε0, fun _ => h0.le⟩
    · have ha0 : c a = 0 := by omega
      rw [ha0, mE_readEFsP_zero, mE_seq]
      obtain ⟨h1, h2⟩ := mE_mapM_readEFsP hε0 c l (fun ys h => mE ε (pure ([] :: ys)) K h) h
        fun outs h' hp hf => by
          rw [mE_pure]
          exact hK _ _ hp (.cons (by rw [ha0]; rfl) hf)
      refine ⟨h1, fun ⟨s, hs, hpos⟩ => h2 ⟨s, ?_, hpos⟩⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · exact hs

/-! ## The opening, of statements as they are meant -/

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β},
    List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, ∀ b ∈ l₂, R a b → S a b) → List.Forall₂ S l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons hab hf, h => .cons (h _ List.mem_cons_self _ List.mem_cons_self hab)
      (forall₂_imp_mem hf fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

/-- The statements of a group the opening accepts select blocks within the polynomial. -/
theorem inRange_of_validGroup {n : ℕ} {g : List SparseStatement} (h : validGroup n g = true) :
    ∀ st ∈ g, InRange n st := by
  intro st hst
  unfold validGroup at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, -⟩, h3⟩, h4⟩ := h.2 st hst
  refine ⟨h1, fun v hv => ?_⟩
  calc (v.1 + 1) * 2 ^ st.point.length
      ≤ 2 ^ (n - st.point.length) * 2 ^ st.point.length := Nat.mul_le_mul_right _ (h4 v hv)
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h3]

/-- **The terminal opening is sound round by round**, the statements as they are meant: the
opening rejects a group that selects past the polynomial. -/
theorem opening_many_holds {n bpb : ℕ} (p : MParams cfg ε n bpb) {roots : List (List F)}
    {ws : List Word} {groups : List (List SparseStatement)} {M : ℕ} (K : Unit → List KEv → ℚ)
    (h : List KEv) (hws : List.Forall₂ (fun r w => kwordOf h r = some w) roots ws)
    (hn : roots.length = n) (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1)
    (hM : ∀ g ∈ groups, (rhsVals g).length ≤ M)
    (hno : ∀ Ps : List (List EF), List.Forall₂ (fun w P =>
        Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
          (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) ws Ps →
      ¬ List.Forall₂ (fun g P => ∀ st ∈ g, st.Holds P) groups Ps) :
    mE ε (verifyWhirManyP cfg bpb roots groups) K h
      ≤ ((p.ℓ 0 ^ n * (M - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ) := by
  have hb0 : (0 : ℚ) ≤ ((p.ℓ 0 ^ n * (M - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases hv : groups.all (validGroup cfg.numVariables) = true
  · refine opening_many_sound p K h hws hn hK0 hK1 hM fun Ps hPs hW => hno Ps hPs ?_
    have hk := p.fold_le 0 (Nat.zero_le _)
    have hsz : ∀ P ∈ Ps, P.length = 2 ^ cfg.numVariables := fun P hP => by
      obtain ⟨w, _, hc⟩ := forall₂_right_mem hPs P hP
      rw [hc.1, nv_succ, nv_zero] at *
      congr 1
      omega
    exact forall₂_imp_mem hW fun g hg P hP hW' st hst =>
      (holdsW_iff_of_inRange (hsz P hP)
        (inRange_of_validGroup (List.all_eq_true.mp hv g hg) st hst)).mp (hW' st hst)
  · rw [verifyWhirManyP_eq]
    simp only [mE_seq, mE_needP]
    refine ite_le_of (fun _ => ?_) hb0
    refine ite_le_of (fun _ => ?_) hb0
    refine ite_le_of (fun _ => ?_) hb0
    rw [ite_eq_right hv]
    exact hb0

/-! ## The last group: the public input's point, the region's, and the opening -/

/-- The verifier from the public input's point on. -/
def tOpenP (cfg : WhirConfig) (roots : List (List F)) (rl : ℕ)
    (groups : List EF → List EF → List (List SparseStatement)) : KP Unit := do
  let publicPoint ← drawEFsP 3
  let regionPoint ← drawEFsP rl
  verifyWhirManyP cfg batchingPowBits roots (groups publicPoint regionPoint)
  consumedP

set_option maxHeartbeats 1600000 in
/-- **The last group escapes with at most `ε`**: each coordinate of the two points has one bad
value for each tuple of polynomials close to the trees, and no tuple satisfies the statements
none of whose points' coordinates was bad. -/
theorem mE_tOpenP (p : MParams cfg ε 3 batchingPowBits) {roots : List (List F)} {ws : List Word}
    {rl M sel : ℕ} {groups : List EF → List EF → List (List SparseStatement)}
    {pubT regT : List EF} (hpubT : pubT.length = 2 ^ 3) (hregT : regT.length = 2 ^ rl)
    {K : Unit → List KEv → ℚ} {h : List KEv}
    (hws : List.Forall₂ (fun r w => kwordOf h r = some w) roots ws) (hn : roots.length = 3)
    (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1)
    (hM : ∀ pp rp, ∀ g ∈ groups pp rp, (rhsVals g).length ≤ M)
    (hno : ∀ Ps : List (List EF), List.Forall₂ (fun w P =>
        Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
          (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) ws Ps →
      ∀ pp rp : List EF, pp.length = 3 → rp.length = rl →
      NeKept (blockAt (Ps.getD 0 []) 3 0) pubT pp →
      NeKept (blockAt (Ps.getD 0 []) rl sel) regT rp →
      ¬ List.Forall₂ (fun g P => ∀ st ∈ g, st.Holds P) (groups pp rp) Ps)
    (hε : ((p.ℓ 0 ^ 3 * (M - 1) + (3 + rl) * p.ℓ 0 ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ)
      ≤ ε) :
    mE ε (tOpenP cfg roots rl groups) K h ≤ ε := by
  classical
  have hq : (0 : ℚ) ≤ (Fintype.card EF : ℚ) := Nat.cast_nonneg _
  obtain ⟨tuples, htl, htm⟩ := tuples_list (fun (w : Word) (P : List EF) =>
    Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
      (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) (p.ℓ 0)
    (fun w => (p.code 0 (Nat.zero_le _)).list _ _) ws
  rw [hws.length_eq.symm.trans hn] at htl
  unfold tOpenP
  simp only [mE_seq]
  refine (mE_drawEFsP_seq
    (fun pre => ∀ Ps ∈ tuples, NeKept (blockAt (Ps.getD 0 []) 3 0) pubT pre) (p.ℓ 0 ^ 3 * 1) 3
    (κ := ((p.ℓ 0 ^ 3 * (M - 1) : ℕ) : ℚ) / (Fintype.card EF : ℚ)
      + (rl * (p.ℓ 0 ^ 3 * 1 : ℕ) : ℚ) / (Fintype.card EF : ℚ))
    (add_nonneg (div_nonneg (Nat.cast_nonneg _) hq)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hq))
    (fun pre hpre hA => bad_all_le tuples htl 1 _ fun Ps hPs =>
      neKept_step (length_blockAt _ _ _) hpubT hpre (hA Ps hPs))
    (fun Ps _ => neKept_nil _ _) (by mE_nn hK0) (by mE_le1 hK1) fun pp hpp hApp => ?_).trans ?_
  · refine mE_drawEFsP_seq
      (fun pre => ∀ Ps ∈ tuples, NeKept (blockAt (Ps.getD 0 []) rl sel) regT pre)
      (p.ℓ 0 ^ 3 * 1) rl (div_nonneg (Nat.cast_nonneg _) hq)
      (fun pre hpre hA => bad_all_le tuples htl 1 _ fun Ps hPs =>
        neKept_step (length_blockAt _ _ _) hregT hpre (hA Ps hPs))
      (fun Ps _ => neKept_nil _ _) (by mE_nn hK0) (by mE_le1 hK1) fun rp hrp hArp => ?_
    exact opening_many_holds p _ h hws hn (by mE_nn hK0) (by mE_le1 hK1) (hM pp rp)
      fun Ps hPs => hno Ps hPs pp rp hpp hrp (hApp Ps (htm Ps hPs)) (hArp Ps (htm Ps hPs))
  · refine le_trans (le_of_eq ?_) hε
    push_cast
    ring

/-! ## The groups after the helpers' commitment -/

/-- The verifier after the helpers' commitment. -/
def tMidP (cfg : WhirConfig) (roots : List (List F)) (rl : ℕ) (gamma : EF) (beta : List EF)
    (sections : List Section)
    (groups : List (List EF) → List EF → List EF → List EF → List (List SparseStatement)) :
    KP Unit := do
  absorbZerosP
  let eqPoint ← drawEFsP ((sections.map (·.logRows)).foldl max 0)
  let alpha ← drawEFP
  let balanceWeight ← drawEFP
  let (scPoint, scValue) ← sumcheckP 0 eqPoint.length 11 0
  let claims ← sections.mapM fun s => readEFsP s.claimCount
  let alphas := powers alpha ((sections.map (·.nConstraints)).foldl (· + ·) 0)
  needP (finalEvaluation gamma (evalEq beta) eqPoint alphas balanceWeight scPoint
    (List.zip sections claims) 0 == scValue)
  tOpenP cfg roots rl (groups claims scPoint)

theorem length_actual_cons (tw : String → TableWitness) (z betaEq : List EF) (gamma : EF)
    (secs : List Section) :
    (actual tw z betaEq (consTables gamma (secs.map fun s => (s, [])))).length
      = (secs.map (·.nConstraints)).sum := by
  rw [length_actual, consTables, List.map_map, List.map_map, List.map_map]
  rfl

set_option maxHeartbeats 3200000 in
/-- **The groups after the helpers' commitment escape with at most `ε`**: the sumcheck's `eq`
point, the constraints' and the balance's weights, each round of the sumcheck, then the last
group. `tw` is the witness a tuple of polynomials holds; no tuple close to the trees satisfies
the statements none of whose challenges was bad (`hno`). -/
theorem mE_tMidP (hε0 : 0 ≤ ε) (p : MParams cfg ε 3 batchingPowBits) {roots : List (List F)}
    {ws : List Word} {rl M sel : ℕ} {gamma : EF} {beta : List EF} {secs : List Section}
    {groups : List (List EF) → List EF → List EF → List EF → List (List SparseStatement)}
    {pubT regT : List EF} (hpubT : pubT.length = 2 ^ 3) (hregT : regT.length = 2 ^ rl)
    (tw : List (List EF) → String → TableWitness) {K : Unit → List KEv → ℚ} {h : List KEv}
    (hws : List.Forall₂ (fun r w => kwordOf h r = some w) roots ws) (hn : roots.length = 3)
    (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1)
    (hpos : ∃ s ∈ secs, 0 < s.claimCount)
    (hM : ∀ claims sc pp rp,
      List.Forall₂ (fun (s : Section) (v : List EF) => v.length = s.claimCount) secs claims →
      ∀ g ∈ groups claims sc pp rp, (rhsVals g).length ≤ M)
    (hno : ∀ Ps : List (List EF), List.Forall₂ (fun w P =>
        Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
          (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) ws Ps →
      ∀ (eqPoint : List EF) (alpha weight : EF) (rounds : List (List EF × EF)) (value : EF)
        (claims : List (List EF)) (pp rp : List EF),
      eqPoint.length = (secs.map (·.logRows)).foldl max 0 →
      (∀ f ∈ consFs (tw Ps) gamma (evalEq beta) secs, EqKept f eqPoint.length eqPoint) →
      alpha ∉ coeffsBad
        (actual (tw Ps) eqPoint (evalEq beta) (consTables gamma (secs.map fun s => (s, []))))
        (List.replicate (actual (tw Ps) eqPoint (evalEq beta)
          (consTables gamma (secs.map fun s => (s, [])))).length 0) →
      weight ∉ weightBad
        (Verifier.dotProduct (powers alpha ((secs.map (·.nConstraints)).foldl (· + ·) 0))
          (actual (tw Ps) eqPoint (evalEq beta) (consTables gamma (secs.map fun s => (s, [])))))
        (balance (tw Ps) gamma (evalEq beta) (secs.map fun s => (s, []))) →
      SumcheckKept 11 (fun pt => groupedSummand (tw Ps) gamma (evalEq beta) eqPoint
        (powers alpha ((secs.map (·.nConstraints)).foldl (· + ·) 0)) weight eqPoint.length
        (secs.map fun s => (s, [])) pt.reverse) eqPoint.length rounds →
      rounds.length = eqPoint.length → sumcheckClaim 0 rounds = some value →
      List.Forall₂ (fun (s : Section) (v : List EF) => v.length = s.claimCount) secs claims →
      finalEvaluation gamma (evalEq beta) eqPoint
        (powers alpha ((secs.map (·.nConstraints)).foldl (· + ·) 0)) weight (rounds.map (·.2))
        (List.zip secs claims) 0 = value →
      pp.length = 3 → rp.length = rl →
      NeKept (blockAt (Ps.getD 0 []) 3 0) pubT pp →
      NeKept (blockAt (Ps.getD 0 []) rl sel) regT rp →
      ¬ List.Forall₂ (fun g P => ∀ st ∈ g, st.Holds P)
        (groups claims (rounds.map (·.2)) pp rp) Ps)
    (hε₂ : (((secs.map (·.logRows)).foldl max 0 * (p.ℓ 0 ^ 3 * (secs.map (·.nConstraints)).sum)
      + p.ℓ 0 ^ 3 * (secs.map (·.nConstraints)).sum + p.ℓ 0 ^ 3 * 1 : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((p.ℓ 0 ^ 3 * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((p.ℓ 0 ^ 3 * (M - 1) + (3 + rl) * p.ℓ 0 ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ)
      ≤ ε) :
    mE ε (tMidP cfg roots rl gamma beta secs groups) K h ≤ ε := by
  classical
  have hq : (0 : ℚ) ≤ (Fintype.card EF : ℚ) := Nat.cast_nonneg _
  obtain ⟨tuples, htl, htm⟩ := tuples_list (fun (w : Word) (P : List EF) =>
    Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (p.a 0)
      (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) (p.ℓ 0)
    (fun w => (p.code 0 (Nat.zero_le _)).list _ _) ws
  rw [hws.length_eq.symm.trans hn] at htl
  unfold tMidP
  simp only [mE_seq, mE_absorbZerosP, mE_needP]
  -- the `eq` point
  refine (mE_drawEFsP_seq
    (fun pre => ∀ Ps ∈ tuples, ∀ f ∈ consFs (tw Ps) gamma (evalEq beta) secs,
      EqKept f ((secs.map (·.logRows)).foldl max 0) pre)
    (p.ℓ 0 ^ 3 * (secs.map (·.nConstraints)).sum) _
    (κ := ((p.ℓ 0 ^ 3 * 1 : ℕ) : ℚ) / (Fintype.card EF : ℚ)
      + ((p.ℓ 0 ^ 3 * (secs.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ))
    (add_nonneg (div_nonneg (Nat.cast_nonneg _) hq) (div_nonneg (Nat.cast_nonneg _) hq))
    (fun pre hpre hA => bad_all_le tuples htl _ _ fun Ps hPs =>
      (exists_bad_all (consFs (tw Ps) gamma (evalEq beta) secs) 1
        (fun f c => EqKept f ((secs.map (·.logRows)).foldl max 0) (pre ++ [c]))
        fun f hf => eqKept_step (consFs_affine _ _ _ _ f hf) hpre (hA Ps hPs f hf)).imp
        fun S hS => ⟨hS.1.trans (by rw [length_consFs, mul_one]), hS.2⟩)
    (fun Ps _ f _ => eqKept_nil f _) (by mE_nn hK0) (by mE_le1 hK1)
    fun eqPoint hel hAeq => ?_).trans ?_
  swap
  · refine le_trans (le_of_eq ?_) hε₂
    push_cast
    ring
  -- the constraints' weight
  obtain ⟨Sα, hSα, hα⟩ := bad_all_le tuples htl (secs.map (·.nConstraints)).sum
    (fun Ps alpha => alpha ∉ coeffsBad
      (actual (tw Ps) eqPoint (evalEq beta) (consTables gamma (secs.map fun s => (s, []))))
      (List.replicate (actual (tw Ps) eqPoint (evalEq beta)
        (consTables gamma (secs.map fun s => (s, [])))).length 0))
    fun Ps _ => ⟨_, card_coeffsBad_le (by rw [length_actual_cons]; exact Nat.le_succ _)
      (by rw [List.length_replicate, length_actual_cons]; exact Nat.le_succ _), fun _ h => h⟩
  refine le_trans (mE_drawEFP_le_card Sα
    (κ := ((p.ℓ 0 ^ 3 * 1 : ℕ) : ℚ) / (Fintype.card EF : ℚ))
    (div_nonneg (Nat.cast_nonneg _) hq) (by mE_nn hK0) (by mE_le1 hK1) fun alpha hαg => ?_)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hSα) hq))
  -- the balance's weight
  obtain ⟨Sw, hSw, hw⟩ := bad_all_le tuples htl 1
    (fun Ps weight => weight ∉ weightBad
      (Verifier.dotProduct (powers alpha ((secs.map (·.nConstraints)).foldl (· + ·) 0))
        (actual (tw Ps) eqPoint (evalEq beta) (consTables gamma (secs.map fun s => (s, [])))))
      (balance (tw Ps) gamma (evalEq beta) (secs.map fun s => (s, []))))
    fun Ps _ => ⟨_, (card_weightBad _ _).le, fun _ h => h⟩
  refine le_trans (mE_drawEFP_le_card Sw (κ := 0) le_rfl (by mE_nn hK0) (by mE_le1 hK1)
    fun weight hwg => ?_) (by
      rw [zero_add]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hSw) hq)
  -- the sumcheck
  refine mE_sumcheckP
    (fun pre => ∀ Ps ∈ tuples, SumcheckKept 11 (fun pt => groupedSummand (tw Ps) gamma
      (evalEq beta) eqPoint (powers alpha ((secs.map (·.nConstraints)).foldl (· + ·) 0)) weight
      eqPoint.length (secs.map fun s => (s, [])) pt.reverse) eqPoint.length pre)
    (p.ℓ 0 ^ 3 * 11) (bits := 0) (by norm_num) 0 le_rfl
    (by rw [zero_add, pow_zero, div_one]; exact hε₃)
    (fun pre coeffs hA hlen => bad_all_le tuples htl 11 _ fun Ps hPs =>
      ⟨sumcheckBad 11 _ (eqPoint.length - pre.length - 1) (sumcheckPoint pre) coeffs,
        card_sumcheckBad_le _ _ _ hlen.le, fun c hc => sumcheckKept_snoc (hA Ps hPs) hc⟩)
    (by mE_nn hK0) (by mE_le1 hK1) _ h (fun Ps _ => sumcheckKept_nil _ _ _)
    fun rounds value h' hp' hA hclaim hl _ => ?_
  -- the sections' evaluations, and the last group
  dsimp only
  refine (mE_mapM_readEFsP hε0 (fun s : Section => s.claimCount) secs _ h'
    fun claims h'' hp'' hcl => ?_).2 hpos
  refine ite_le_of (fun hfin => ?_) hε0
  exact mE_tOpenP p hpubT hregT (forall₂_kwordOf_mono (hp'.trans hp'') hws) hn hK0 hK1
    (fun pp rp => hM claims _ pp rp hcl) (fun Ps hPs pp rp hpp hrp hApp hArp =>
      hno Ps hPs eqPoint alpha weight rounds value claims pp rp hel
        (by rw [hel]; exact hAeq Ps (htm Ps hPs)) (hα alpha hαg Ps (htm Ps hPs))
        (hw weight hwg Ps (htm Ps hPs)) (hA Ps (htm Ps hPs)) hl hclaim hcl (eq_of_beq hfin)
        hpp hrp hApp hArp) hε₄

/-! ## The sections' sizes -/

/-- The constraints of all sections. -/
def tNcons : ℕ := ((baseSections 0 0 (wh3 0 0 0)).map (·.nConstraints)).sum

theorem layout_nConstraints (lm lb he hx hp : ℕ) :
    ((layout lm lb (wh3 he hx hp)).1.map (·.nConstraints)).sum = tNcons := by
  have h1 : (layout lm lb (wh3 he hx hp)).1.map (·.nConstraints)
      = ((layout lm lb (wh3 he hx hp)).1.map Section.core).map (·.nConstraints) := by
    rw [List.map_map]
    rfl
  rw [h1, ((layout_core lm lb (wh3 he hx hp)).map _).sum_eq]
  rfl

theorem layout_logRows_le {lm lb he hx hp B : ℕ} (hlm : lm ≤ B) (hlb : lb ≤ B) (hhe : he ≤ B)
    (hhx : hx ≤ B) (hhp : hp ≤ B) : ∀ s ∈ (layout lm lb (wh3 he hx hp)).1, s.logRows ≤ B := by
  intro s hs
  have hcore : s.core ∈ baseSections lm lb (wh3 he hx hp) :=
    (layout_core lm lb _).subset (List.mem_map_of_mem hs)
  have hl : s.core.logRows = s.logRows := rfl
  rw [← hl]
  simp only [baseSections, wh3, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hcore
  rcases hcore with h | h | h | h | h <;> rw [h] <;> dsimp only <;> omega

theorem foldl_max_le {B : ℕ} : ∀ (l : List ℕ) (init : ℕ), init ≤ B → (∀ x ∈ l, x ≤ B) →
    l.foldl max init ≤ B
  | [], _, hi, _ => hi
  | a :: l, _, hi, h => foldl_max_le l _ (max_le hi (h a List.mem_cons_self))
      fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The memory's section gives evaluations. -/
theorem layout_claim_pos (lm lb : ℕ) (wh : List (Table × ℕ)) :
    ∃ s ∈ (layout lm lb wh).1, 0 < s.claimCount := by
  obtain ⟨s, hs, hc⟩ := List.mem_map.mp ((layout_core lm lb wh).symm.subset
    (List.mem_append_left _ List.mem_cons_self))
  refine ⟨s, hs, ?_⟩
  have ht : s.table = none := congrArg Section.table hc
  simp [Section.claimCount, ht]

/-! ## The bytecode a fixed polynomial holds -/

/-- The instructions a fixed polynomial holds at an offset, read in the base field. -/
noncomputable def bcOf (lb fixedOffset : ℕ) (Q : List EF) : List F :=
  (blockAt Q (lb + 4) (fixedOffset >>> (lb + 4))).map (Function.invFun EF.ofBase)

theorem length_bcOf (lb fixedOffset : ℕ) (Q : List EF) :
    (bcOf lb fixedOffset Q).length = 2 ^ (lb + 4) := by
  rw [bcOf, List.length_map, length_blockAt]

theorem bcOf_eq {lb fixedOffset : ℕ} {Q : List EF} {bc : List F}
    (h : blockAt Q (lb + 4) (fixedOffset >>> (lb + 4)) = bc.map EF.ofBase) :
    bcOf lb fixedOffset Q = bc := by
  have hinj : Function.Injective EF.ofBase := ofBaseHom.injective
  rw [bcOf, h, List.map_map]
  conv_rhs => rw [← List.map_id bc]
  exact List.map_congr_left fun a _ => Function.leftInverse_invFun hinj a

/-! ## The sessions -/

/-- Check the supplied statements and each program in the bytecode block. -/
def FixedConcl (stmts : List SparseStatement) (lb fixedOffset : ℕ) (Q : List EF)
    (runs : Program → Prop) : Prop :=
  (∀ st ∈ stmts, st.Holds Q) ∧
  ∀ program : Program, program.WellFormed → program.code.size = 2 ^ lb →
    blockAt Q (lb + 4) (fixedOffset >>> (lb + 4)) = program.bytecode.map EF.ofBase →
    runs program

def RegionRun (publicInput : List F) (region : Region) (program : Program) (e : Execution) : Prop :=
  e.Valid Poseidon.permute program publicInput ∧
    ∀ i, (hi : i < region.values.length) → e.memory.cell (region.start + i) = region.values[i]

def TConcl (publicInput : List F) (region : Region) (stmts : List SparseStatement)
    (lb fixedOffset : ℕ) (Q : List EF) : Prop :=
  FixedConcl stmts lb fixedOffset Q fun p => ∃ e, RegionRun publicInput region p e

/-- The first commitment determines the same execution for every applicable program. -/
def TraceConcl (publicInput : List F) (region : Region) (stmts : List SparseStatement)
    (lb fixedOffset : ℕ) (Q : List EF) (e : Execution) : Prop :=
  FixedConcl stmts lb fixedOffset Q fun p => RegionRun publicInput region p e

theorem TraceConcl.forget {input region stmts lb fo Q e}
    (h : TraceConcl input region stmts lb fo Q e) : TConcl input region stmts lb fo Q :=
  ⟨h.1, fun p wf size block => ⟨e, h.2 p wf size block⟩⟩

/-- A session of the terminal verifier: the public input, the region, the fixed commitment. -/
abbrev TSession : Type := List F × Region × Fixed

/-- **An acceptance is bad** when the fixed commitment's statements have at most `Mf` values and
no polynomial close to a word committed under the fixed root gives what it should. -/
def terminalB (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits) (Mf : ℕ)
    (s : TSession) (h : List KEv) : Prop :=
  (rhsVals s.2.2.statements).length ≤ Mf
    ∧ ∀ (cfg : WhirConfig) (fixedOffset : ℕ)
      (hc : whirConfig profile.logInvRate s.2.2.numVariables = some cfg),
      fixedProgramOffset s.2.2.numVariables bytecodeLog s.2.2.programPrefix = some fixedOffset →
      ∀ w, KEv.commit s.2.2.root w ∈ h → ∀ Q, Close0 cfg ((p cfg ⟨_, _, hc⟩).a 0) w Q →
      ∀ (d : ZkHeader) r v, d.bounded bytecodeLog = true →
        [KEv.read d.cells, KEv.commit r v] <+: msgs h →
        ∀ P, Close0 cfg ((p cfg ⟨_, _, hc⟩).a 0) v P →
        ¬ TraceConcl s.1 s.2.1 s.2.2.statements bytecodeLog fixedOffset Q (d.recover bytecodeLog P)

theorem mendK_of_not {B : List KEv → Prop} {h : List KEv} (hB : ¬ B h) (b : Bool) :
    mendK B b h ≤ 0 := by
  unfold mendK
  rw [ite_eq_right hB]
  split_ifs <;> exact le_rfl

/-! ## The whole verifier -/

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 10000 in
/-- **The terminal verifier is sound round by round**: its first group of challenges is doomed.
Each configuration of the table has parameters of its rounds' codes; the first round's list is at
most `L`, and its agreement at least the polynomials' size once folded. The statements of each
group have at most `M` values (`hM`), the fixed commitment's at most `Mf`. Each group's bad
challenges, for the tuples of polynomials close to the committed words, are few against `ε`. -/
theorem terminal_root_of (hε0 : 0 ≤ ε)
    (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig) (profile : Profile)
    (bytecodeLog : ℕ)
    (p : ∀ cfg, (∃ a b, whirConfig a b = some cfg) → MParams cfg ε 3 batchingPowBits)
    {L Mf M : ℕ} (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hagr : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    {publicInput : List F} {region : Region} {fixed : Fixed}
    (hpub : publicInput.length = 8) (hregion : region.valid = true)
    (hM : ∀ (logMemory fixedOffset he hx hp : ℕ) (claims : List (List EF))
      (sc beta pp rp : List EF), (rhsVals fixed.statements).length ≤ Mf →
      List.Forall₂ (fun (s : Section) (v : List EF) => v.length = s.claimCount)
        (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims →
      ∀ g ∈ groupedStatements fixed.numVariables logMemory bytecodeLog fixedOffset
        (layout logMemory bytecodeLog (wh3 he hx hp)).1 claims sc beta (wh3 he hx hp)
        (initialStatements fixed.numVariables publicInput region pp rp) fixed.statements,
        (rhsVals g).length ≤ M)
    (hε₁ : ((5 * (L ^ 2 * 2 ^ 30) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : ((26 * (L ^ 3 * tNcons) + L ^ 3 * tNcons + L ^ 3 * 1 : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L ^ 3 * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L ^ 3 * (M - 1) + (3 + 26) * L ^ 3 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    {K : Unit → List KEv → ℚ} (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1)
    (hKb : ∀ a h, ¬ terminalB whirConfig profile bytecodeLog p Mf (publicInput, region, fixed) h
      → K a h ≤ 0) :
    mE ε (terminalBodyP whirConfig profile bytecodeLog publicInput region fixed) K [] ≤ ε := by
  classical
  have hq : (0 : ℚ) ≤ (Fintype.card EF : ℚ) := Nat.cast_nonneg _
  by_cases hMf : (rhsVals fixed.statements).length ≤ Mf
  swap
  · exact (mE_le_const le_rfl hε0 _ _ fun _ h' _ => hKb _ _ fun hB => hMf hB.1).trans hε0
  have hrv : region.values.length = 2 ^ Nat.log2 region.values.length
      ∧ region.start + region.values.length ≤ 2 ^ 26 := by
    have := hregion
    unfold Region.valid at this
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.2⟩
  have hrl : Nat.log2 region.values.length ≤ 26 := by
    by_contra hcon
    have : 2 ^ 27 ≤ 2 ^ Nat.log2 region.values.length :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold terminalBodyP
  rw [mE_seq]
  refine (mE_readBaseP_pos (by decide) fun dims hd => ?_).le.trans hε0
  obtain ⟨d0, d1, a, b, c, rfl⟩ : ∃ d0 d1 a b c, dims = [d0, d1, a, b, c] := by
    match dims, hd with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  generalize hfirst : ([] : List KEv) ++ _ = h₁
  simp only [mE_seq, mE_needP]
  generalize log2Ceil _ = nVars
  refine ite_le_of (fun hc1 => ?_) hε0
  refine ite_le_of (fun hlm => ?_) hε0
  refine ite_le_of (fun hbls => ?_) hε0
  refine ite_le_of (fun hmax => ?_) hε0
  refine ite_le_of (fun hheights => ?_) hε0
  refine ite_le_of (fun hfit => ?_) hε0
  refine ite_le_of (fun _ => ?_) hε0
  split
  swap
  · exact (le_of_eq mE_failure).trans hε0
  next cfg hcfg =>
  simp only [mE_seq, mE_needP, mE_absorbZerosP]
  refine ite_le_of (fun hvars => ?_) hε0
  refine ite_le_of (fun _ => ?_) hε0
  refine ite_le_of (fun hlh => ?_) hε0
  refine (mE_readRootP fun primary wP _ _ => ?_).le.trans hε0
  refine ite_le_of (fun hnvf => ?_) hε0
  refine (mE_readRootP fun fixedRoot wQ₀ _ _ => ?_).le.trans hε0
  refine ite_le_of (fun hroot => ?_) hε0
  obtain rfl : nVars = fixed.numVariables := beq_iff_eq.mp hnvf
  obtain rfl : fixedRoot = fixed.root := eq_of_beq hroot
  -- the words under the two roots
  let d : ZkHeader := ⟨d0, d1, a, b, c⟩
  have hstart : h₁ = [KEv.read d.cells] := hfirst.symm
  have hwP : kwordOf (h₁ ++ [KEv.commit primary wP]) primary = some wP := by
    rw [hstart]
    simp [kwordOf]
  generalize hsecond : h₁ ++ [KEv.commit primary wP] = h₂ at hwP ⊢
  have hwQ := kwordOf_commit h₂ fixed.root wQ₀
  generalize (kwordOf (h₂ ++ [KEv.commit fixed.root wQ₀]) fixed.root).getD wQ₀ = wQ at hwQ
  have hwP₃ : kwordOf (h₂ ++ [KEv.commit fixed.root wQ₀]) primary = some wP :=
    kwordOf_mono (List.prefix_append _ _) hwP
  generalize hthird : h₂ ++ [KEv.commit fixed.root wQ₀] = h₃ at hwQ hwP₃ ⊢
  have head : [KEv.read d.cells, KEv.commit primary wP] <+: msgs h₃ := by
    rw [← hthird, ← hsecond, hstart, msgs_commit, msgs_commit]
    exact List.prefix_append _ _
  -- the configuration
  have hex : ∃ a b, whirConfig a b = some cfg := ⟨_, _, hcfg⟩
  have hc' : whirConfig profile.logInvRate fixed.numVariables = some cfg := by
    rw [beq_iff_eq.mp hc1]
    exact hcfg
  obtain ⟨pc, hpc⟩ : ∃ pc, pc = p cfg hex := ⟨_, rfl⟩
  have hℓ : pc.ℓ 0 ≤ L := hpc ▸ hL cfg hex
  have hvars' : cfg.logInvRate = d0.val ∧ cfg.numVariables = fixed.numVariables := by
    have : (cfg.logInvRate == d0.val && cfg.numVariables == fixed.numVariables) = true := hvars
    simpa only [Bool.and_eq_true, beq_iff_eq] using this
  have hlh24 : lh cfg 0 ≤ 24 := by
    have : fixed.numVariables + d0.val ≤ 24 + cfg.firstFoldingFactor := of_decide_eq_true hlh
    simp only [lh, logDom, WhirConfig.factorAt, ↓reduceIte, hvars'.1, hvars'.2]
    omega
  -- the sizes
  have e1 : executionTable.maxLogHeight = 26 := rfl
  have e2 : extensionTable.maxLogHeight = 22 := rfl
  have e3 : poseidonTable.maxLogHeight = 22 := rfl
  have hh : ((decide (8 ≤ a.val) && decide (a.val ≤ executionTable.maxLogHeight))
      && ((decide (8 ≤ b.val) && decide (b.val ≤ extensionTable.maxLogHeight))
        && ((decide (8 ≤ c.val) && decide (c.val ≤ poseidonTable.maxLogHeight)) && true)))
      = true := hheights
  simp only [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq, and_true] at hh
  have hlm' : 16 ≤ d1.val ∧ d1.val ≤ 26 := by
    have : (decide (16 ≤ d1.val) && decide (d1.val ≤ 26)) = true := hlm
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have hlb' : 8 ≤ bytecodeLog ∧ bytecodeLog ≤ 22 := by
    have : (decide (8 ≤ bytecodeLog) && decide (bytecodeLog ≤ 22)) = true := hbls
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have hmax' : max (((wh3 a.val b.val c.val).map (·.2)).foldl max 0) bytecodeLog ≤ d1.val :=
    of_decide_eq_true hmax
  have hpad : ∀ y ∈ wh3 a.val b.val c.val, y.2 ≤ d1.val := fun y hy =>
    le_trans (le_trans (wh3_le_max _ _ _ y hy) (le_max_left _ _)) hmax'
  have hNc2 : (2 ^ 30) ^ 2 < Fintype.card EF := by rw [card_EF]; decide
  have hreal : ∀ (P : List EF) (bc : List F),
      (tReal P bc d1.val bytecodeLog (wh3 a.val b.val c.val)).length ≤ 2 ^ 30 := fun P bc =>
    length_tReal_le_pow P bc hlm'.2 hlb'.2 hh.1.2 hh.2.1.2 hh.2.2.2
  -- the pairs of polynomials close to the two words
  obtain ⟨pairs, hpl, hpm⟩ := tuples_list (fun (w : Word) (P : List EF) =>
    Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) (pc.a 0)
      (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P) (pc.ℓ 0)
    (fun w => (pc.code 0 (Nat.zero_le _)).list _ _) [wP, wQ]
  have hpl : pairs.length ≤ pc.ℓ 0 ^ 2 := hpl
  -- `gamma`
  obtain ⟨Sγ, hSγ, hγ⟩ := exists_bad_some
    (fixedProgramOffset fixed.numVariables bytecodeLog fixed.programPrefix)
    (P := fun fo gamma => ∀ Ps ∈ pairs, GammaOk (tReal (Ps.getD 0 [])
      (bcOf bytecodeLog fo (Ps.getD 1 [])) d1.val bytecodeLog (wh3 a.val b.val c.val)) gamma)
    (b := pc.ℓ 0 ^ 2 * 2 ^ 30)
    fun fo _ => bad_all_le pairs hpl (2 ^ 30) _ fun Ps _ =>
      (gammaOk_step (tReal_tuple _ _ _ _ _ (length_bcOf _ _ _))
        (lt_of_le_of_lt (Nat.pow_le_pow_left (hreal _ _) 2) hNc2)).imp
        fun S hS => ⟨hS.1.trans (hreal _ _), hS.2⟩
  refine le_trans (mE_drawEFP_le_card Sγ ?_ (by mE_nn hK0) (by mE_le1 hK1) fun gamma hγg =>
    mE_drawEFsP_seq
      (fun pre => ∀ fo, fixedProgramOffset fixed.numVariables bytecodeLog fixed.programPrefix
          = some fo → ∀ Ps ∈ pairs, BetaKept (tReal (Ps.getD 0 [])
        (bcOf bytecodeLog fo (Ps.getD 1 [])) d1.val bytecodeLog (wh3 a.val b.val c.val)) gamma
          pre)
      (pc.ℓ 0 ^ 2 * 2 ^ 30) 4 (κ := 0) le_rfl
      (fun pre hpre hA => exists_bad_some _ fun fo hfo =>
        bad_all_le pairs hpl (2 ^ 30) _ fun Ps hPs =>
          (betaKept_step hpre (hA fo hfo Ps hPs)).imp
            fun S hS => ⟨hS.1.trans (hreal _ _), hS.2⟩)
      (fun fo hfo Ps hPs => betaKept_nil (hγ gamma hγg fo hfo Ps hPs))
      (by mE_nn hK0) (by mE_le1 hK1) fun beta hbl hβ => ?_) ?_
  · exact add_nonneg le_rfl (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hq)
  swap
  · refine le_trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hSγ) hq)) (le_trans (le_of_eq ?_)
        (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (show
          5 * (pc.ℓ 0 ^ 2 * 2 ^ 30) ≤ 5 * (L ^ 2 * 2 ^ 30) by gcongr)) hq) hε₁))
    push_cast
    ring
  -- the fixed polynomial's offset, and the layout
  split
  swap
  · exact le_of_eq mE_failure
  next fo hfo =>
  generalize hlay : layout _ _ _ = lay
  obtain ⟨secs, helperLength⟩ := lay
  have hsecs : secs = (layout d1.val bytecodeLog (wh3 a.val b.val c.val)).1 :=
    (congrArg Prod.fst hlay).symm
  subst hsecs
  dsimp only
  rw [mE_seq, mE_needP]
  refine ite_le_of (fun _ => ?_) le_rfl
  rw [mE_seq]
  refine (mE_readRootP fun helper wH₀ _ _ => ?_).le
  have hwH := kwordOf_commit h₃ helper wH₀
  generalize (kwordOf (h₃ ++ [KEv.commit helper wH₀]) helper).getD wH₀ = wH at hwH
  by_cases hgood : ∃ Q, Close0 cfg (pc.a 0) wQ Q ∧ ∃ P, Close0 cfg (pc.a 0) wP P ∧
      TraceConcl publicInput region fixed.statements bytecodeLog fo Q (d.recover bytecodeLog P)
  · obtain ⟨Q, hQ, P, hP, result⟩ := hgood
    have bounds : d.bounded bytecodeLog = true := decide_eq_true ⟨hlb'.2, hlm', hh⟩
    refine (mE_le_const le_rfl hε0 _ _ fun _ h' hp' => hKb _ _ fun hB => ?_).trans hε0
    refine hB.2 cfg fo hc' hfo wQ
      (hp'.subset (List.mem_append_left _ (kwordOf_mem hwQ))) Q (hpc ▸ hQ)
      d primary wP bounds ?_ P (hpc ▸ hP) result
    obtain ⟨tail, rfl⟩ := hp'
    rw [msgs_append, msgs_append]
    exact (head.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
  have hoff : 2 ^ (bytecodeLog + 4) ∣ fo := by
    have h' := hfo
    unfold fixedProgramOffset at h'
    split at h'
    · exact (Option.some.inj h') ▸ Dvd.intro_left _ rfl
    · cases h'
  have hn26 : ((layout d1.val bytecodeLog (wh3 a.val b.val c.val)).1.map (·.logRows)).foldl max 0
      ≤ 26 := foldl_max_le _ 0 (Nat.zero_le _) fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact layout_logRows_le hlm'.2 (by omega) hh.1.2 (by omega) (by omega) s hs
  refine mE_tMidP hε0 pc (ws := [wP, wQ, wH]) (M := M)
    (sel := region.start / region.values.length) (pubT := publicInput.map EF.ofBase)
    (regT := region.values.map EF.ofBase)
    (groups := fun claims sc pp rp => groupedStatements fixed.numVariables d1.val bytecodeLog fo
      (layout d1.val bytecodeLog (wh3 a.val b.val c.val)).1 claims sc beta (wh3 a.val b.val c.val)
      (initialStatements fixed.numVariables publicInput region pp rp) fixed.statements)
    (by rw [List.length_map, hpub]; rfl) (by rw [List.length_map]; exact hrv.1)
    (fun Ps => groupedWitness (Ps.getD 0 []) (Ps.getD 1 []) (Ps.getD 2 []) beta d1.val
      bytecodeLog fo (wh3 a.val b.val c.val)
      (layout d1.val bytecodeLog (wh3 a.val b.val c.val)).1)
    (.cons (kwordOf_mono (List.prefix_append _ _) hwP₃)
      (.cons (kwordOf_mono (List.prefix_append _ _) hwQ) (.cons hwH .nil)))
    rfl hK0 hK1 (layout_claim_pos _ _ _)
    (fun claims sc pp rp hcl => hM d1.val fo a.val b.val c.val claims sc beta pp rp hMf hcl)
    (fun Ps hPs eqPoint alpha weight rounds value claims pp rp hel hAeq hα hw hsc hrl' hclaim
        hcl hfin hppl hrpl hpk hrk hst => ?_)
    (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by
      rw [layout_nConstraints]
      gcongr)) hq) hε₂)
    (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by gcongr)) hq) hε₃)
    (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by gcongr)) hq) hε₄)
  -- the tuple
  obtain ⟨P, t1, hPc, ht1, rfl⟩ := List.forall₂_cons_left_iff.mp hPs
  obtain ⟨Q, t2, hQc, ht2, rfl⟩ := List.forall₂_cons_left_iff.mp ht1
  obtain ⟨H, t3, hHc, ht3, rfl⟩ := List.forall₂_cons_left_iff.mp ht2
  obtain rfl := List.forall₂_nil_left_iff.mp ht3
  -- the statements
  obtain ⟨g0, r0, hg0, hr0, e0⟩ := List.forall₂_cons_right_iff.mp hst
  obtain ⟨g1, r1, hg1, hr1, rfl⟩ := List.forall₂_cons_right_iff.mp hr0
  obtain ⟨g2, r2, hg2, hr2, rfl⟩ := List.forall₂_cons_right_iff.mp hr1
  obtain rfl := List.forall₂_nil_right_iff.mp hr2
  have hfix : ∀ st ∈ fixed.statements, st.Holds Q := fun st hs => hg1 st (by
    have e1 : fixed.statements ++ _ = g1 := congrArg (fun l => l.getD 1 []) e0
    rw [← e1]
    exact List.mem_append_left _ hs)
  -- the program the fixed polynomial holds
  have hnc : ¬ ∀ program : Program, program.WellFormed → program.code.size = 2 ^ bytecodeLog →
      blockAt Q (bytecodeLog + 4) (fo >>> (bytecodeLog + 4)) = program.bytecode.map EF.ofBase →
      RegionRun publicInput region program (d.recover bytecodeLog P) :=
    fun hc => hgood ⟨Q, hQc, P, hPc, hfix, hc⟩
  obtain ⟨program, h1⟩ := Classical.not_forall.mp hnc
  obtain ⟨hwf, h2⟩ := Classical.not_imp.mp h1
  obtain ⟨hsize, h3⟩ := Classical.not_imp.mp h2
  obtain ⟨hprog, hne⟩ := Classical.not_imp.mp h3
  have hbc : bcOf bytecodeLog fo Q = program.bytecode := bcOf_eq hprog
  have hpair := hpm [P, Q] (.cons hPc (.cons hQc .nil))
  have hγ' : GammaOk (tReal P program.bytecode d1.val bytecodeLog (wh3 a.val b.val c.val))
      gamma := hbc ▸ hγ gamma hγg fo hfo [P, Q] hpair
  have hβ' : BetaKept (tReal P program.bytecode d1.val bytecodeLog (wh3 a.val b.val c.val))
      gamma beta := hbc ▸ hβ fo hfo [P, Q] hpair
  have hgoodT := goodT_of_kept (P := P) (Q := Q) (H := H) (publicInput := publicInput)
    (region := region) hbl hγ' hβ' hAeq hα hw hsc hrl' hpk hppl (by rw [hrpl]; exact hrk)
  exact hne (terminal_valid_for hwf hbl hlm'.1 hlm'.2 (by omega)
    (le_trans (le_max_right _ _) hmax') hh.1.2 hh.2.1.2 hh.2.2.2 hpad hsize hoff hprog
    (layout_core _ _ _) hcl.length_eq.symm (fun x hx' => (List.forall₂_iff_zip.mp hcl).2 hx')
    (fun s hs => by
      rw [hel]
      exact (le_foldl_max _ 0).2 _ (List.mem_map_of_mem hs))
    hclaim hrl' hfin hppl hpub hregion hrpl (of_decide_eq_true hfit)
    (base_of_close (domPt_inj hlh24) (hpc ▸ hagr cfg hex) (fun _ _ => frob_ofBase _)
      (fun _ _ => tableOf_base _ _ _ _) hPc)
    (by rw [e0]; exact hg0) (by rw [e0]; exact hg1) (by rw [e0]; exact hg2) hgoodT)

end ZkLeanVM.Terminal
