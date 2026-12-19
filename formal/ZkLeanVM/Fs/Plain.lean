module

public import ZkLeanVM.Fs.Cand
public import ZkLeanVM.Fs.Verify
public import ZkLeanVM.Range

@[expose] public section

/-!
# The verifier of a proof that is not masked, round by round

After the commitment, the verifier draws `gamma` and `beta`, runs LogUp's GKR, draws `alpha`, runs
the AIR's sumcheck, reads the columns' evaluations, draws the public input's point, and opens the
commitment (`plainTailP`). Of a list of polynomials fixed at the commitment, each group of
challenges is bad for one of them with small probability; if none is, then at the opening either
no polynomial of the list satisfies the statements, or one does and no challenge was bad for it
(`E_plainTail`).
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air ZkLeanVM.Vm

variable {α β : Type} {ε : ℚ}

/-! ## Steps of the walk -/

theorem E_require_le {c : Bool} {p : VP α} {K : α → List Ev → View → ℚ} {h : List Ev} {v : View}
    {x : ℚ} (hx : 0 ≤ x) (hp : c = true → E ε p K h v ≤ x) :
    E ε (requireP c >>= fun _ => p) K h v ≤ x := by
  rw [E_seq, E_requireP]
  split
  · exact hp ‹_›
  · exact hx

theorem avg_seq (p : VP α) (f : α → VP β) (K : β → List Ev → View → ℚ) (h : List Ev) :
    avg (fun r : Rate => E ε (p >>= f) K h (View.permuted (List.ofFn r)))
      = Eavg ε p (fun a h v => E ε (f a) K h v) h := by
  unfold Eavg
  simp only [E_seq]

/-- Bad challenges for none of at most `L` candidates. -/
theorem exists_bad_all_le {ι : Type} (cs : List ι) {L : ℕ} (hcs : cs.length ≤ L) (b : ℕ)
    (P : ι → EF → Prop) (h : ∀ i ∈ cs, ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, P i c) :
    ∃ S : Finset EF, S.card ≤ L * b ∧ ∀ c ∉ S, ∀ i ∈ cs, P i c :=
  (exists_bad_all cs b P h).imp fun _ hS => ⟨hS.1.trans (Nat.mul_le_mul_right _ hcs), hS.2⟩

theorem bad_mono {P : EF → Prop} {b b' : ℕ} (hb : b ≤ b')
    (h : ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, P c) :
    ∃ S : Finset EF, S.card ≤ b' ∧ ∀ c ∉ S, P c :=
  h.imp fun _ hS => ⟨hS.1.trans hb, hS.2⟩

/-- **The columns' evaluations**: messages of the prover, which escape nothing if the group after
the last escapes with at most `ε`. -/
theorem E_colEvals (hε0 : 0 ≤ ε) : ∀ (ts : List Table) (acc : List EF)
    {K : List EF → List Ev → View → ℚ} (h : List Ev) (v : View),
    (∀ t ∈ ts, 0 < t.nColumns + t.nShift) → ts ≠ [] →
    (∀ out h', h <+: h' →
      out.length = acc.length + (ts.map fun t => t.nColumns + t.nShift).sum →
      avg (fun r : Rate => K out h' (View.permuted (List.ofFn r))) ≤ ε) →
    E ε (forIn ts acc fun t acc => do
      let x ← nextEFsP (t.nColumns + t.nShift)
      pure (ForInStep.yield (acc ++ x))) K h v = 0
  | [], _, _, _, _, _, hne, _ => absurd rfl hne
  | t :: ts, acc, K, h, v, hpos, _, hK => by
    rw [E_forIn_cons, E_seq]
    refine E_nextEFsP (hpos t List.mem_cons_self) fun values hl => ?_
    simp only [E_pure, loopK]
    have hlen : (acc ++ embedEF values).length = acc.length + (t.nColumns + t.nShift) := by
      rw [List.length_append, length_embedEF, hl]
      simp
    by_cases hts : ts = []
    · subst hts
      simp only [E_forIn_nil]
      exact hK _ _ (List.prefix_append _ _) (by simpa using hlen)
    · refine avg_le fun r => le_trans (le_of_eq ?_) hε0
      exact E_colEvals hε0 ts _ _ _ (fun t' ht' => hpos t' (List.mem_cons_of_mem _ ht')) hts
        fun out h' hp hl' => hK out h' ((List.prefix_append _ _).trans hp) (by
          rw [hl', hlen, List.map_cons, List.sum_cons]
          omega)

/-! ## The verifier after the commitment -/

/-- The verifier after the commitment, of a proof that is not masked: `opening` opens the
commitment, hiding or not. -/
def plainTailP {γ : Type} (bytecode publicInput : List F) (logMemory he hx hp stackedNVars : ℕ)
    (opening : List SparseStatement → VP γ) : VP Unit := do
  let gamma ← sampleEFP
  duplexP
  let beta ← sampleEFsP 4
  let betaEq := evalEq beta
  let nConstraints := (tables.map (·.nConstraints)).foldl (· + ·) 0
  let degree := (tables.map (·.airDegree + 1)).foldl max 0
  let claims ← verifyLogupP gamma beta betaEq logMemory bytecode (wh3 he hx hp)
  let alpha ← sampleEFP
  let alphaPowers := powers alpha nConstraints
  let (scPoint, scValue) ← verifySumcheckP (airInitialSum claims gamma alphaPowers)
    (((wh3 he hx hp).map (·.2)).foldl max 0) degree 0
  let mut colEvals : List EF := []
  for t in tables do
    colEvals := colEvals ++ (← nextEFsP (t.nColumns + t.nShift))
  requireP (airFinalValue (wh3 he hx hp) claims.gkrPoint scPoint betaEq alphaPowers colEvals
    == scValue)
  let publicMemoryPoint ← sampleEFsP 3
  let publicMemoryEval := evalMultilinearByEvals (publicInput.map EF.ofBase) publicMemoryPoint
  let statements := globalStatements stackedNVars logMemory (Nat.log2 bytecode.length - 4)
    (wh3 he hx hp) claims scPoint colEvals publicMemoryPoint publicMemoryEval
  let _ ← opening statements
  fullyConsumedP

set_option maxHeartbeats 1600000 in
/-- **The verifier after the commitment, round by round.** `cs` are polynomials fixed at the
commitment, at most `L`; `Nc` bounds the bus's cells. Each group of challenges is bad for one of
them with probability at most `ε`. At the opening, if no polynomial of `cs` satisfies the
statements at most `κ` escapes (`hopen`), and if one does of which no challenge was bad nothing
escapes after (`hwin`). Then the group after the commitment escapes with at most `ε`. -/
theorem E_plainTail (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L Nc : ℕ}
    {bytecode publicInput : List F} (hpub : publicInput.length = publicInputLen)
    (hbc : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    {logMemory he hx hp : ℕ} (hlog : 16 ≤ logMemory)
    (hpad : max (((wh3 he hx hp).map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4)
      ≤ logMemory)
    (cs : List (List EF)) (hcs : cs.length ≤ L)
    (hNc : 2 ^ candN bytecode logMemory he hx hp ≤ Nc) (hNc2 : Nc ^ 2 < Fintype.card EF)
    (hε₁ : (5 * (L * Nc : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (3 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ) / (Fintype.card EF : ℚ)
      ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + (3 * (L : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (nv : ℕ)
    (hnv : stackedSize logMemory (Nat.log2 bytecode.length - 4) (wh3 he hx hp) ≤ 2 ^ nv)
    {γ : Type} (opening : List SparseStatement → VP γ)
    {K : Unit → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1) (h : List Ev)
    (hopen : ∀ statements h' v', h <+: h' → (∀ st ∈ statements, InRange nv st) →
      valueCount statements ≤ maxValues →
      (∀ Pol ∈ cs, ¬ ∀ st ∈ statements, st.Holds Pol) →
      E ε (opening statements) (fun _ h v => K () h v) h' v' ≤ κ)
    (hwin : ∀ Pol ∈ cs, ∀ (τ : GkrTranscript) (gamma alpha : EF) (beta : List EF)
      (claims : LogupClaims EF) (rounds : List (List EF × EF)) (value : EF)
      (colEvals pm : List EF),
      LogupOk gamma beta (evalEq beta) logMemory bytecode (wh3 he hx hp) claims τ →
      beta.length = 4 →
      sumcheckClaim (airInitialSum claims gamma
        (powers alpha (tables.map (·.nConstraints)).sum)) rounds = some value →
      rounds.length = ((wh3 he hx hp).map (·.2)).foldl max 0 →
      airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
        (powers alpha (tables.map (·.nConstraints)).sum) colEvals = value →
      colEvals.length = ((wh3 he hx hp).map width).sum → pm.length = 3 →
      (∀ st ∈ globalStatements nv logMemory (Nat.log2 bytecode.length - 4) (wh3 he hx hp) claims
        (rounds.map (·.2)) colEvals pm (evalMultilinearByEvals (publicInput.map EF.ofBase) pm),
        st.Holds Pol) →
      Good τ gamma alpha beta logMemory bytecode (wh3 he hx hp) claims rounds pm publicInput Pol →
      ∀ h' v', h <+: h' → K () h' v' ≤ 0) :
    avg (fun r : Rate => E ε (plainTailP bytecode publicInput logMemory he hx hp nv opening)
      K h (View.permuted (List.ofFn r))) ≤ ε := by
  classical
  have hq : (0 : ℚ) < (Fintype.card EF : ℚ) := by exact_mod_cast Fintype.card_pos
  have hn5 : 5 < candN bytecode logMemory he hx hp :=
    lt_of_lt_of_le (by omega) (le_logupNVars _ _ _).1
  have hreal := fun Pol => (length_candReal_le bytecode logMemory he hx hp Pol).trans hNc
  have hF := fun Pol gamma beta => length_candFs bytecode logMemory he hx hp Pol gamma beta
  have hT : ∀ Pol gamma beta,
      (candT bytecode logMemory he hx hp Pol gamma beta).1.length
          = 2 ^ (5 + (candN bytecode logMemory he hx hp - 5))
        ∧ (candT bytecode logMemory he hx hp Pol gamma beta).2.length
          = 2 ^ (5 + (candN bytecode logMemory he hx hp - 5)) := by
    intro Pol gamma beta
    rw [show 5 + (candN bytecode logMemory he hx hp - 5) = candN bytecode logMemory he hx hp by
      omega]
    exact length_candT bytecode logMemory he hx hp Pol hpad gamma beta
  have hdeg : (tables.map (·.airDegree + 1)).foldl max 0 + 1 ≤ 11 + 1 := by decide
  -- `gamma`
  obtain ⟨Sγ, hSγ, hSγA⟩ := exists_bad_all_le cs hcs Nc
    (fun Pol gamma => GammaOk (candReal bytecode logMemory he hx hp Pol) gamma) fun Pol _ =>
      bad_mono (hreal Pol) (gammaOk_step (candReal_tuple bytecode logMemory he hx hp Pol hbc)
        (lt_of_le_of_lt (Nat.pow_le_pow_left (hreal Pol) 2) hNc2))
  refine le_trans (avg_le_of_efOf Sγ (κ := (4 * (L * Nc : ℕ) : ℚ) / (Fintype.card EF : ℚ))
    (by positivity) (fun r => E_le_one _ hK1 _ _) fun r hr => ?_) ?_
  swap
  · have : (Sγ.card : ℚ) ≤ ((L * Nc : ℕ) : ℚ) := by exact_mod_cast hSγ
    rw [← add_div]
    exact le_trans (div_le_div_of_nonneg_right (by linarith) hq.le) hε₁
  unfold plainTailP
  rw [show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl, E_seq, E_sampleEFP,
    E_seq, E_duplexP, avg_seq]
  have hp₁ := prefix_look h ⟨List.ofFn r, false, true⟩
  generalize efOf r = gamma at hr ⊢
  generalize look h ⟨List.ofFn r, false, true⟩ = h₁ at hp₁ ⊢
  -- `beta`
  refine le_trans (Eavg_sampleEFsP_seq (by norm_num)
    (fun pre => ∀ Pol ∈ cs, BetaKept (candReal bytecode logMemory he hx hp Pol) gamma pre)
    (L * Nc) le_rfl _
    (fun pre hpre hA => exists_bad_all_le cs hcs Nc _ fun Pol hP =>
      bad_mono (hreal Pol) (betaKept_step hpre (hA Pol hP)))
    (fun Pol hP => betaKept_nil (hSγA gamma hr Pol hP)) (fun a h v => E_le_one _ hK1 _ _) ?_)
    (by rw [zero_add]; push_cast; exact le_rfl)
  intro beta h₂ v₂ hp₂ hbl hβ
  dsimp only
  rw [E_seq]
  -- LogUp's GKR
  refine E_verifyLogupP
    (fun nums dens pre => ∀ Pol ∈ cs, TopKept (candT bytecode logMemory he hx hp Pol gamma beta)
      (candN bytecode logMemory he hx hp - 5) nums dens pre)
    (fun τ => ∀ Pol ∈ cs, GkrKept (candT bytecode logMemory he hx hp Pol gamma beta)
      (candFs bytecode logMemory he hx hp Pol gamma beta) (candN bytecode logMemory he hx hp - 5) τ)
    (fun τ alpha pre => ∀ Pol ∈ cs, LayerKept (candT bytecode logMemory he hx hp Pol gamma beta)
      (candFs bytecode logMemory he hx hp Pol gamma beta) (candN bytecode logMemory he hx hp - 5)
      τ alpha pre)
    (L * (3 + (tables.map (·.nConstraints)).sum)) hε₂
    (fun nums dens pre hpre hA => bad_mono (Nat.mul_le_mul_left L (by omega))
      (exists_bad_all_le cs hcs 1 _ fun Pol hP =>
        topKept_step (hT Pol gamma beta).1 (hT Pol gamma beta).2 hpre (hA Pol hP)))
    (fun nums dens point hl hA Pol hP => gkrKept_start (by omega) hl (hA Pol hP))
    (fun τ hA => bad_mono (Nat.mul_le_mul_left L (by omega))
      (exists_bad_all_le cs hcs 1 _ fun Pol hP => layerKept_start (hA Pol hP)))
    (fun τ alpha pre coeffs hA hc => exists_bad_all_le cs hcs _ _ fun Pol hP =>
      bad_mono (by have := hF Pol gamma beta; omega)
        (layerKept_round (candFs_affine bytecode logMemory he hx hp Pol gamma beta) (hA Pol hP) hc))
    (fun τ alpha rounds nl nr dl dr hA hr => exists_bad_all_le cs hcs _ _ fun Pol hP =>
      bad_mono (by have := hF Pol gamma beta; omega)
        (gkrKept_layer (candFs_affine bytecode logMemory he hx hp Pol gamma beta) nl nr dl dr
          (hA Pol hP) hr))
    (fun a h v => E_le_one _ hK1 _ _) gamma beta (evalEq beta) logMemory bytecode (wh3 he hx hp)
    (fun x hx' => (tables_shape _ (wh3_mem_tables hx')).1) h₂ v₂
    (fun nums dens hn hd Pol _ => topKept_nil hn hd) ?_
  intro τ claims h₃ hp₃ hgkr hlogup
  -- `alpha`
  obtain ⟨Sα, hSα, hSαA⟩ := exists_bad_all_le cs hcs (tables.map (·.nConstraints)).sum
    (fun Pol alpha => alpha ∉ coeffsBad
      (claimed LinearSem.id gamma claims.precompileNums claims.precompileDens tables 0)
      (actual (candW bytecode logMemory he hx hp Pol gamma beta).table claims.gkrPoint
        (evalEq beta) (wh3 he hx hp))) fun Pol _ =>
      ⟨_, card_coeffsBad_le
        (by rw [length_claimed _ _ _ _ _ _ fun t ht => (tables_shape t ht).2.1]; omega)
        (by rw [length_actual]; exact Nat.le_succ _), fun _ h => h⟩
  refine le_trans (avg_le_of_efOf Sα (κ := 0) le_rfl (fun r => E_le_one _ hK1 _ _)
    fun r' hr' => ?_) (by
      rw [zero_add]
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hSα) hq.le) hε₃)
  rw [show View.permuted (List.ofFn r') = ⟨List.ofFn r', false, true⟩ from rfl, E_seq, E_sampleEFP]
  have hp₄ := hp₃.trans (prefix_look h₃ ⟨List.ofFn r', false, true⟩)
  generalize efOf r' = alpha at hr' ⊢
  generalize look h₃ ⟨List.ofFn r', false, true⟩ = h₄ at hp₄ ⊢
  rw [E_seq]
  -- the AIR's sumcheck
  refine E_verifySumcheckP (fun pre => ∀ Pol ∈ cs, SumcheckKept 11 (fun pt => summand
      (candW bytecode logMemory he hx hp Pol gamma beta).table claims.gkrPoint (evalEq beta)
      (powers alpha (tables.map (·.nConstraints)).sum) (wh3 he hx hp) 0 pt.reverse)
      (((wh3 he hx hp).map (·.2)).foldl max 0) pre) (L * 11) _ le_rfl
    (by rw [zero_add]; exact hε₄)
    (fun pre coeffs hA hc => exists_bad_all_le cs hcs 11 _ fun Pol hP =>
      ⟨_, card_sumcheckBad_le _ _ _ (by rw [hc]; exact hdeg),
        fun c hc' => sumcheckKept_snoc (hA Pol hP) hc'⟩)
    (fun a h v => E_le_one _ hK1 _ _) _ _ _ (fun Pol _ => sumcheckKept_nil _ _ _) ?_
  intro rounds value h₅ v₅ hp₅ hair hclaim hrl _
  dsimp only
  rw [E_seq]
  -- the columns' evaluations
  refine le_of_eq (E_colEvals hε0 tables [] _ _ (by decide) (by decide)
    fun colEvals h₆ hp₆ hcl => ?_)
  by_cases hfin : (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
      (powers alpha ((tables.map (·.nConstraints)).foldl (· + ·) 0)) colEvals == value) = true
  swap
  · refine avg_le fun r'' => ?_
    rw [E_seq, E_requireP, ite_eq_right hfin]
    exact hε0
  simp only [E_seq, E_requireP, hfin, ite_true]
  change Eavg ε (sampleEFsP 3) _ h₆ ≤ ε
  -- the public input's point
  refine le_trans (Eavg_sampleEFsP_seq (by norm_num)
    (fun pre => ∀ Pol ∈ cs, PmKept publicInput Pol pre) L hκ _
    (fun pre hpre hA => bad_mono (by omega) (exists_bad_all_le cs hcs 1 _ fun Pol hP =>
      pmKept_step hpub hpre (hA Pol hP)))
    (fun Pol _ => pmKept_nil publicInput Pol)
    (fun a h v => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) ?_)
    (by push_cast; exact hε₅)
  intro pm h₇ v₇ hp₇ hpml hpm
  simp only [E_fullyConsumedP]
  -- the opening
  by_cases hall : ∀ Pol ∈ cs, ¬ ∀ st ∈ globalStatements nv logMemory
      (Nat.log2 bytecode.length - 4) (wh3 he hx hp) claims (rounds.map (·.2)) colEvals pm
      (evalMultilinearByEvals (publicInput.map EF.ofBase) pm), st.Holds Pol
  · exact hopen _ _ _ (((((hp₁.trans hp₂).trans hp₄).trans hp₅).trans hp₆).trans hp₇)
      (globalStatements_inRange hlogup.2.2.2.1 hnv (by omega))
      (globalStatements_valueCount hlogup.2.2.2.1) hall
  · push Not at hall
    obtain ⟨Pol, hP, hst⟩ := hall
    obtain ⟨hz, _, _, _, hv⟩ := id hlogup
    have hpt := (hgkr Pol hP).1
    have hl : τ.layers.length = candN bytecode logMemory he hx hp - 5 := by
      have := length_gkrVerify hv
      rw [hpt] at this
      have hz' : claims.gkrPoint.length = candN bytecode logMemory he hx hp := hz
      omega
    have hgood := good_of_kept bytecode logMemory he hx hp Pol (publicInput := publicInput) hbl
      hz hn5.le (hSγA gamma hr Pol hP) (hβ Pol hP) (hgkr Pol hP) hl hv (hSαA alpha hr' Pol hP)
      (hair Pol hP) hrl (hpm Pol hP) hpml
    have hw := hwin Pol hP τ gamma alpha beta claims rounds value colEvals pm hlogup hbl hclaim
      hrl (eq_of_beq hfin) (by rw [hcl]; rfl) hpml hst hgood
    exact le_trans (E_le_of_out le_rfl hε0 _ _ _ fun a h' v' ho =>
      hw h' v' ((((((hp₁.trans hp₂).trans hp₄).trans hp₅).trans hp₆).trans hp₇).trans ho.prefix)) hκ

/-! ## The whole verifier -/

theorem endK_le_one (B : List Ev → Prop) (b : Bool) (h : List Ev) (v : View) : endK B b h v ≤ 1 := by
  unfold endK
  split_ifs <;> norm_num

theorem wordOf_of_prefix {h h' : List Ev} {root : List F} {w : Word} (hp : h <+: h')
    (hw : wordOf h root = some w) : wordOf h' root = some w := by
  obtain ⟨t, rfl⟩ := hp
  rw [wordOf] at hw ⊢
  rw [List.findSome?_append, hw]
  rfl

/-- **H1: the opening is sound round by round**, for the configurations of a table. Each
committed word is close to at most `L` polynomials, over the base field (`near`). If none of them
satisfies the statements the opening is run on, in the verifier's weights (`Statement.HoldsW`),
the opening's first group of challenges escapes with at most `κ`, whatever follows the opening. The opening is of a commitment read as the
verifier reads it (`parseP`): a root committed to in the history, with the configuration's number
of variables and of out-of-domain samples. -/
structure WhirSound (whirConfigs : WhirConfigs) (ε κ : ℚ) (L : ℕ) where
  near : WhirConfig → Word → List (List EF)
  near_length : ∀ cfg w, (near cfg w).length ≤ L
  near_base : ∀ cfg w, ∀ P ∈ near cfg w, ∀ i, IsBase (P.getD i 0)
  near_size : ∀ cfg w, ∀ P ∈ near cfg w, P.length = 2 ^ cfg.numVariables
  opening : ∀ (a b : ℕ) (cfg : WhirConfig), whirConfigs a b = some cfg →
    ∀ (root : List F) (oodPoints oodAnswers : List EF) (w : Word)
    (statements : List SparseStatement) (K : Unit → List Ev → View → ℚ) (h : List Ev) (v : View),
    oodPoints.length = cfg.commitmentOodSamples → oodAnswers.length = cfg.commitmentOodSamples →
    wordOf h root = some w → (∀ a h v, K a h v ≤ 1) →
    (∀ st ∈ statements, st.totalNumVariables = cfg.numVariables) →
    valueCount statements ≤ maxValues →
    (∀ P ∈ near cfg w, ¬ ∀ st ∈ statements, st.HoldsW P) →
    E ε (verifyWhirP cfg ⟨cfg.numVariables, root, oodPoints, oodAnswers⟩ statements) K h v ≤ κ

/-- **What the extractor reads off a committed word**: the execution one of the polynomials the
word is close to holds, of some sizes. -/
def plainCand (near : WhirConfig → Word → List (List EF)) :
    Program × List F → Word → Execution → Prop :=
  fun s w x => ∃ (cfg : WhirConfig) (logMemory he hx hp : ℕ), ∃ P ∈ near cfg w,
    x = execOf P logMemory (Nat.log2 s.1.bytecode.length - 4) he hx hp

/-- **A commitment read without out-of-domain samples**: the root alone. -/
theorem E_parseP_zero (n : ℕ) {K : WhirCommitment → List Ev → View → ℚ} (h : List Ev) (v : View)
    (hK : ∀ (root : List F) (word : Word), root.length = 8 →
      avg (fun r : Rate => K ⟨n, root, [], []⟩ (h ++ [Ev.commit root word])
        (View.permuted (List.ofFn r))) ≤ ε) :
    E ε (parseP n 0) K h v = 0 := by
  unfold parseP
  rw [E_seq]
  refine E_rootP fun root word hr => ?_
  have hE : ∀ (h' : List Ev) (v' : View), E ε (do
      let oodPoints ← sampleEFsP 0
      let oodAnswers ← nextEFsP 0
      pure ({ numVariables := n, root, oodPoints, oodAnswers } : WhirCommitment)) K h' v'
        = K ⟨n, root, [], []⟩ h' v' := fun h' v' => rfl
  simp only [hE]
  exact hK root word hr

/-- An acceptance is bad when, for a well-formed program with the session's bytecode, no
execution read off a committed word is valid. -/
def plainB (near : WhirConfig → Word → List (List EF)) (s : List F × List F) (h : List Ev) :
    Prop :=
  ∃ program : Program, program.WellFormed ∧ program.bytecode = s.1 ∧
    ∀ r w, Ev.commit r w ∈ h → ∀ x, plainCand near (program, s.2) w x →
      ¬ x.Valid Poseidon.permute program s.2

def ZkHeader.variables (d : ZkHeader) (lb : ℕ) (padding : ℕ → ℕ → List (Table × ℕ) → ℕ) : ℕ :=
  let heights := [d.execution.val, d.extension.val, d.poseidon.val]
  let withHeights := List.zip tables heights
  let entries := 2 * 2 ^ d.memory.val + 2 ^ max lb (heights.foldl max 0)
    + (withHeights.map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0
  log2Ceil (entries + padding d.memory.val lb withHeights)

def ZkHeader.plainVars (d : ZkHeader) (lb : ℕ) : ℕ := d.variables lb (fun _ _ _ => 0)

/-- Only the opening at the header's exact row and first commitment is needed. -/
def firstCandidate (vars : ZkHeader → ℕ → ℕ) (cfgs : WhirConfigs) (near : WhirConfig → Word → List (List EF))
    (p : Program) (h : List Ev) (e : Execution) : Prop :=
  let lb := Nat.log2 p.bytecode.length - 4
  ∃ (d : ZkHeader), ∃ r w cfg pol,
    [Ev.read d.cells, Ev.commit r w] <+: h ∧ d.bounded lb = true ∧
    cfgs d.invRate.val (vars d lb) = some cfg ∧ pol ∈ near cfg w ∧
    e = d.recover lb pol

def firstMiss (vars : ZkHeader → ℕ → ℕ) (cfgs : WhirConfigs) (near : WhirConfig → Word → List (List EF))
    (s : Session) (h : List Ev) : Prop :=
  ∃ p : Program, p.WellFormed ∧ p.bytecode = s.1 ∧
    ∀ e, firstCandidate vars cfgs near p h e → ¬ e.Valid Poseidon.permute p s.2

theorem firstMiss_of_plainB {vars : ZkHeader → ℕ → ℕ} {cfgs : WhirConfigs}
    {near : WhirConfig → Word → List (List EF)} {s : Session} {h : List Ev}
    (bad : plainB near s h) : firstMiss vars cfgs near s h := by
  obtain ⟨p, wf, eq, miss⟩ := bad
  refine ⟨p, wf, eq, ?_⟩
  rintro e ⟨d, r, w, cfg, pol, pre, _, _, mem, rfl⟩
  exact miss r w (pre.subset (by simp)) _ ⟨cfg, _, _, _, _, pol, mem, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The verifier of a proof that is not masked is sound round by round**: its first group of
challenges is doomed. Each committed word is close to at most `L` polynomials over the base field
(`near`), and the opening the profile has is sound round by round for them: the one that is not
hidden, with at least one out-of-domain sample (`hP`), or the hiding one (`hZ`). The bus has at
most `2^30` cells, of the sizes the verifier allows; each group's bad challenges, for the at most
`L` polynomials, are few against `ε`; and an acceptance is bad only if, for a well-formed program
with this bytecode, no execution read off a committed word (`plainCand`) is valid on the public
input. -/
theorem plain_root (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L : ℕ}
    (whirConfigs : WhirConfigs) (profile : Option Profile)
    (near : WhirConfig → Word → List (List EF))
    (near_length : ∀ cfg w, (near cfg w).length ≤ L)
    (near_base : ∀ cfg w, ∀ P ∈ near cfg w, ∀ i, IsBase (P.getD i 0))
    (near_size : ∀ cfg w, ∀ P ∈ near cfg w, P.length = 2 ^ cfg.numVariables)
    (hP : profile.any (·.zkWhir) = false → ∀ a b cfg, whirConfigs a b = some cfg →
      0 < cfg.commitmentOodSamples ∧
      ∀ (root : List F) (oodPoints oodAnswers : List EF) (w : Word)
        (statements : List SparseStatement) (K : Unit → List Ev → View → ℚ) (h : List Ev)
        (v : View),
        oodPoints.length = cfg.commitmentOodSamples →
        oodAnswers.length = cfg.commitmentOodSamples →
        wordOf h root = some w → (∀ a h v, K a h v ≤ 1) →
        (∀ st ∈ statements, st.totalNumVariables = cfg.numVariables) →
        valueCount statements ≤ maxValues →
        (∀ P ∈ near cfg w, ¬ ∀ st ∈ statements, st.HoldsW P) →
        E ε (verifyWhirP cfg ⟨cfg.numVariables, root, oodPoints, oodAnswers⟩ statements) K h v
          ≤ κ)
    (hZ : profile.any (·.zkWhir) = true → ∀ a b cfg, whirConfigs a b = some cfg →
      ∀ (root : List F) (w : Word) (statements : List SparseStatement)
        (K : List EF → List Ev → View → ℚ) (h : List Ev) (v : View),
        wordOf h root = some w → (∀ a h v, K a h v ≤ 1) →
        valueCount statements ≤ maxValues →
        (∀ P ∈ near cfg w, ¬ ∀ st ∈ statements, st.HoldsW P) →
        E ε (verifyZkWhirP cfg root statements none) K h v ≤ κ)
    {bytecode publicInput : List F} (hpub : publicInput.length = publicInputLen)
    (hbc : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hε₁ : (5 * (L * 2 ^ 30 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (3 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ) / (Fintype.card EF : ℚ)
      ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + (3 * (L : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    {B : List Ev → Prop}
    (miss : ∀ h, B h → firstMiss ZkHeader.plainVars whirConfigs near (bytecode, publicInput) h) :
    Doomed ε B []
      (plainProg whirConfigs profile (bytecode, publicInput)) := by
  rw [doomed_iff]
  refine avg_le fun r => le_trans ?_ hε0
  unfold plainProg
  rw [E_bind]
  show E ε (plainBodyP whirConfigs profile bytecode publicInput) _ _ _ ≤ 0
  unfold plainBodyP
  dsimp only
  rw [E_seq]
  refine le_of_eq (E_readPaddedP (by decide) fun dims hd => ?_)
  obtain ⟨d0, d1, a, b, c, rfl⟩ : ∃ d0 d1 a b c, dims = [d0, d1, a, b, c] := by
    match dims, hd with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  refine avg_le fun r' => ?_
  refine E_require_le hε0 fun _ => ?_
  refine E_require_le hε0 fun hlm => ?_
  refine E_require_le hε0 fun hbls => ?_
  refine E_require_le hε0 fun hmax => ?_
  refine E_require_le hε0 fun hheights => ?_
  refine E_require_le hε0 fun _ => ?_
  split
  swap
  · exact le_trans (le_of_eq E_failure) hε0
  next cfg hcfg =>
  refine E_require_le hε0 fun hvars => ?_
  have hnv' := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hvars).2
  have hsz : stackedSize d1.val (Nat.log2 bytecode.length - 4) (wh3 a.val b.val c.val)
      ≤ 2 ^ cfg.numVariables := by
    rw [hnv']
    refine le_trans (Nat.le_of_eq ?_) (le_two_pow_log2Ceil _)
    simp only [stackedSize, wh3, tables, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, List.sum_cons, List.sum_nil, List.drop_succ_cons, List.drop_zero,
      List.zip_cons_cons, List.zip_nil_right, List.getD_cons_succ, List.getD_cons_zero]
    omega
  rw [hnv'] at hsz
  refine E_require_le hε0 fun _ => ?_
  refine E_require_le hε0 fun _ => ?_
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
  have hpad : max (((wh3 a.val b.val c.val).map (·.2)).foldl max 0)
      (Nat.log2 bytecode.length - 4) ≤ d1.val := of_decide_eq_true hmax
  have hlb : Nat.log2 bytecode.length - 4 ≤ 22 := by
    have : (decide (8 ≤ Nat.log2 bytecode.length - 4)
        && decide (Nat.log2 bytecode.length - 4 ≤ 22)) = true := hbls
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hcn := candN_le bytecode d1.val a.val b.val c.val hlm'.2 hh.1.2 hh.2.1.2 hh.2.2.2 hlb
  -- an execution read off the committed word is valid, no challenge being bad
  have hwin : ∀ (root : List F) (word : Word) (h₂ : List Ev),
      [Ev.read [d0, d1, a, b, c], Ev.commit root word] <+: h₂ →
      ∀ Pol ∈ near cfg word, ∀ (τ : GkrTranscript) (gamma alpha : EF) (beta : List EF)
      (claims : LogupClaims EF) (rounds : List (List EF × EF)) (value : EF)
      (colEvals pm : List EF),
      LogupOk gamma beta (evalEq beta) d1.val bytecode (wh3 a.val b.val c.val) claims τ →
      beta.length = 4 →
      sumcheckClaim (airInitialSum claims gamma
        (powers alpha (tables.map (·.nConstraints)).sum)) rounds = some value →
      rounds.length = ((wh3 a.val b.val c.val).map (·.2)).foldl max 0 →
      airFinalValue (wh3 a.val b.val c.val) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
        (powers alpha (tables.map (·.nConstraints)).sum) colEvals = value →
      colEvals.length = ((wh3 a.val b.val c.val).map width).sum → pm.length = 3 →
      (∀ st ∈ globalStatements (log2Ceil (2 * 2 ^ d1.val
            + 2 ^ max (Nat.log2 bytecode.length - 4)
              (((wh3 a.val b.val c.val).map (·.2)).foldl max 0)
            + ((wh3 a.val b.val c.val).map fun x => x.1.nColumns * 2 ^ x.2).foldl (· + ·) 0))
          d1.val (Nat.log2 bytecode.length - 4) (wh3 a.val b.val c.val) claims
          (rounds.map (·.2)) colEvals pm (evalMultilinearByEvals (publicInput.map EF.ofBase) pm),
        st.Holds Pol) →
      Good τ gamma alpha beta d1.val bytecode (wh3 a.val b.val c.val) claims rounds pm
        publicInput Pol →
      ∀ h' v', h₂ <+: h' → E ε (VP.ret true)
        (endK B) h' v' ≤ 0 := by
    intro root word h₂ hmem Pol hP τ gamma alpha beta claims rounds value colEvals pm hlogup hbl
      hclaim hrl hfinal hlen hpml hst hgood h' v' hp
    simp only [E, endK, ↓reduceIte]
    split_ifs with hb
    · obtain ⟨program, hwf, hbyte, hnv⟩ := miss h' hb
      subst hbyte
      have valid := run_valid_for hwf hlogup hbl hlm'.1 hlm'.2 hh.1.2 hh.2.1.2 hh.2.2.2 hbc hpad
          (wh3_le_max _ _ _) hclaim hrl hfinal hlen hpml hpub (near_base _ _ Pol hP) hst hgood
      rw [execOf_eq] at valid
      exact absurd valid (hnv _ ⟨⟨d0, d1, a, b, c⟩, root, word, cfg, Pol, hmem.trans hp,
        decide_eq_true ⟨hlb, hlm', hh⟩, hcfg, hP, rfl⟩)
    · exact le_rfl
  by_cases hzk : profile.any (·.zkWhir) = true
  · -- the hiding opening: the commitment is the root alone
    simp only [hzk, ↓reduceIte]
    rw [E_seq]
    refine le_trans (le_of_eq (E_parseP_zero _ _ _ fun root word _ => ?_)) hε0
    dsimp only
    refine E_plainTail (logMemory := d1.val) (he := a.val) (hx := b.val) (hp := c.val) hε0 hκ
      hpub hbc hlm'.1 hpad (near cfg word) (near_length _ _) (Nc := 2 ^ 30)
      (Nat.pow_le_pow_right (by norm_num) hcn)
      (by rw [card_EF]; decide) hε₁ hε₂ hε₃ hε₄ hε₅ _ hsz
      (fun st => verifyZkWhirP cfg root st none)
      (fun _ _ _ => E_le_one _ (endK_le_one _) _ _) _
      (fun st h' v' hp hrange hcount hall => by
        rw [← hnv'] at hrange
        exact hZ hzk _ _ cfg hcfg root word st _ h' v'
          (wordOf_of_prefix hp (by simp [wordOf]))
          (fun _ _ _ => E_le_one _ (endK_le_one _) _ _) hcount
          fun P hP hW => hall P hP fun s hs =>
            (holdsW_iff_of_inRange (near_size cfg word P hP) (hrange s hs)).mp (hW s hs))
      (hwin root word _ (by simp))
  · have hzk' : profile.any (·.zkWhir) = false := by simpa using hzk
    obtain ⟨hood, hopenP⟩ := hP hzk' _ _ cfg hcfg
    simp only [hzk', Bool.false_eq_true, ↓reduceIte]
    -- the commitment
    rw [E_seq]
    unfold parseP
    rw [E_seq]
    refine le_trans (le_of_eq (E_rootP fun root word _ => ?_)) hε0
    rw [avg_seq]
    refine le_trans (Eavg_sampleEFsP_le hood (fun _ => 0) _
      fun ood h₂ v₂ hp₂ hood₁ => ?_) (le_trans (le_of_eq (avgList_const _ 0)) hε0)
    rw [E_seq]
    refine le_of_eq (E_nextEFsP hood fun values hvl => ?_)
    simp only [E_pure]
    -- the rest
    refine E_plainTail (logMemory := d1.val) (he := a.val) (hx := b.val) (hp := c.val) hε0 hκ
      hpub hbc hlm'.1 hpad (near cfg word) (near_length _ _) (Nc := 2 ^ 30)
      (Nat.pow_le_pow_right (by norm_num) hcn)
      (by rw [card_EF]; decide) hε₁ hε₂ hε₃ hε₄ hε₅ _ hsz
      (fun st => verifyWhirP cfg ⟨_, root, ood, embedEF values⟩ st)
      (fun _ _ _ => E_le_one _ (endK_le_one _) _ _) _
      (fun st h' v' hp hrange hcount hall => by
        rw [← hnv'] at hrange ⊢
        exact hopenP root ood (embedEF values) word st _ h' v'
          hood₁ (by rw [length_embedEF, hvl]; omega)
          (wordOf_of_prefix ((hp₂.trans (List.prefix_append _ _)).trans hp) (by simp [wordOf]))
          (fun _ _ _ => E_le_one _ (endK_le_one _) _ _) (fun s hs => (hrange s hs).1) hcount
          fun P hP hW => hall P hP fun s hs =>
            (holdsW_iff_of_inRange (near_size cfg word P hP) (hrange s hs)).mp (hW s hs))
      (hwin root word _ (hp₂.trans (List.prefix_append _ _)))

/-! ## The family of sessions, and knowledge soundness -/

/-- The sizes the verifier checks of a session before the sponge starts: the bytecode's length is a
power of two, at least 16, and the public input has 8 elements. -/
def SessionOk (s : Session) : Prop :=
  s.1.length = 2 ^ (Nat.log2 s.1.length - 4 + 4) ∧ s.2.length = publicInputLen

instance (s : Session) : Decidable (SessionOk s) := by unfold SessionOk; infer_instance

/-- A verifier that accepts a proof that is not masked has checked the session's sizes. -/
theorem sessionOk_of_accepts {m : Type → Type} [Monad m] [MonadSupport m]
    {π : List F → m (List F)} {whirConfigs : WhirConfigs} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = false) {program : Program} {publicInput : List F}
    {proof : Proof}
    (h : MonadSupport.mayReturn (verifier π whirConfigs profile program publicInput proof) true) :
    SessionOk (program.bytecode, publicInput) := by
  unfold verifier verifyExecution at h
  rw [MonadSupport.mayReturn_bind] at h
  obtain ⟨r, hr, hpure⟩ := h
  rw [MonadSupport.mayReturn_pure] at hpure
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hpure.symm
  obtain ⟨hbc, hpub, -⟩ := ret_verifyExecution_plain π hzk hr
  exact ⟨hbc, hpub⟩

/-- **The sessions of proofs that are not masked.** A session of the sizes the verifier checks runs
the verification's body, whose first group is doomed (`hroot`); an acceptance is bad when, for a
well-formed program with the session's bytecode, no execution read off a committed word is
valid. -/
abbrev plainFamilyWith (hε0 : 0 ≤ ε) (whirConfigs : WhirConfigs) (profile : Option Profile)
    (bad : Session → List Ev → Prop)
    (hroot : ∀ s : Session, SessionOk s →
      Doomed ε (bad s) [] (plainProg whirConfigs profile s)) : Family Session where
  prog s := if SessionOk s then plainProg whirConfigs profile s else .fail
  ε := ε
  ε_nonneg := hε0
  B s := bad s
  root s := by
    split
    · next hs => exact hroot s hs
    · rw [doomed_iff]
      exact avg_le fun r => le_trans (le_of_eq E_failure) hε0
  opens s := by
    intro h root lh i pre k v hs
    split at hs
    · exact plainProg_opens whirConfigs profile s hs
    · exact opens_of_wp (p := VP.fail) trivial hs
  iv := seedIv
  c₀ := seedC
  steps := seedSteps profile
  iv_form := seedIv_form
  iv_ne := seedIv_ne
  left := seedSteps_left profile
  sep s s' l l' _ hc h := seed_sep profile s s' l l' hc h

def plainFamily (hε0 : 0 ≤ ε) (whirConfigs : WhirConfigs) (profile : Option Profile)
    (near : WhirConfig → Word → List (List EF))
    (hroot : ∀ s : Session, SessionOk s →
      Doomed ε (plainB near s) [] (plainProg whirConfigs profile s)) : Family Session :=
  plainFamilyWith hε0 whirConfigs profile (plainB near) hroot

/-- **Knowledge soundness of a proof that is not masked, from the verifier's soundness round by
round** (`hroot`), in the random-permutation model, for the extractor that reads the adversary's
log. An accepting verifier makes at most `QV` new calls and reads a proof of at most `8 T`
elements. -/
theorem ks_plain_of_root (hε0 : 0 ≤ ε) (whirConfigs : WhirConfigs) (profile : Option Profile)
    (hzkP : profile.any (·.zkPiop) = false) (near : WhirConfig → Word → List (List EF))
    (hroot : ∀ s : Session, SessionOk s →
      Doomed ε (plainB near s) [] (plainProg whirConfigs profile s))
    (QV T : ℕ)
    (hsize : ∀ (program : Program) (publicInput : List F) (proof : Proof) (E₁ E : Rpm.Edges),
      program.WellFormed →
      Runs (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true E →
      E.length ≤ E₁.length + QV ∧ proof.transcript.size ≤ 8 * T) :
    KnowledgeSoundness whirConfigs profile (fsBound ε QV T) (logExtractor (plainCand near)) := by
  refine ks_of_family whirConfigs profile (plainFamily hε0 whirConfigs profile near hroot)
    (plainCand near) QV T ?_ ?_ hsize
  · intro program publicInput h hwf hno
    exact ⟨program, hwf, rfl, hno⟩
  · intro m _ _ _ π E hπ program publicInput proof _ hacc
    obtain ⟨e, σ, σ', hch, hs, hf, hat, _, hret⟩ := verifier_plain hπ hzkP hacc
    refine ⟨e, σ, σ', hch, hs, hf, hat, ?_⟩
    show Ret (VP.run π (if SessionOk (program.bytecode, publicInput) then _ else _)) σ true σ'
    rw [ite_eq_left (sessionOk_of_accepts hzkP hacc)]
    exact hret

/-- **Knowledge soundness of a proof that is not masked, its opening not hidden**, in the
random-permutation model, for the extractor that reads the adversary's log. The opening is sound
round by round (`H`): a committed word is close to at most `L` polynomials, and if none satisfies
the statements the opening escapes with at most `κ`. Each group's bad challenges are few against
`ε`. An accepting verifier makes at most `QV` new calls and reads a proof of at most `8 T`
elements. -/
theorem ks_plain (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L : ℕ}
    (whirConfigs : WhirConfigs) (H : WhirSound whirConfigs ε κ L) (profile : Option Profile)
    (hzkP : profile.any (·.zkPiop) = false) (hzk : profile.any (·.zkWhir) = false)
    (hood : ∀ a b cfg, whirConfigs a b = some cfg → 0 < cfg.commitmentOodSamples)
    (hε₁ : (5 * (L * 2 ^ 30 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (3 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ) / (Fintype.card EF : ℚ)
      ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + (3 * (L : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (QV T : ℕ)
    (hsize : ∀ (program : Program) (publicInput : List F) (proof : Proof) (E₁ E : Rpm.Edges),
      program.WellFormed →
      Runs (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true E →
      E.length ≤ E₁.length + QV ∧ proof.transcript.size ≤ 8 * T) :
    KnowledgeSoundness whirConfigs profile (fsBound ε QV T) (logExtractor (plainCand H.near)) :=
  ks_plain_of_root hε0 whirConfigs profile hzkP H.near (fun s hs =>
    plain_root hε0 hκ whirConfigs profile H.near H.near_length H.near_base H.near_size
      (fun _ a b cfg hcfg => ⟨hood a b cfg hcfg, H.opening a b cfg hcfg⟩)
      (fun h => by rw [hzk] at h; exact absurd h (by decide)) hs.2 hs.1 hε₁ hε₂ hε₃ hε₄ hε₅
      (fun _ => firstMiss_of_plainB))
    QV T hsize

end ZkLeanVM.Fs
