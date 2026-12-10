module

public import ZkLeanVM.Terminal.Cost
public import ZkLeanVM.Terminal.Final
public import ZkLeanVM.Fs.CostPlain

@[expose] public section

/-!
# What an accepting terminal verifier hashes

The bytes the terminal verifier's program counts (`Cost.lean`), part by part: the transcript's
operations, the sumcheck, the opening of several trees (`kwhirCost`), the whole body
(`tbodyCost`). With them, `terminal_size`: an accepting verifier, run on the oracle from a log
whose digests are of 32 bytes, adds to the log's size at most what it absorbs of its input and
the body's count, and reads a proof of a quarter of that count at most.

The count is for the worst case: a field element drawn is counted for all the draws the
rejection sampling allows (`baseCost`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Vm

variable {α β : Type}

/-! ## The transcript -/

/-- Bytes counted for a field element drawn: four bytes by draw, `2^20` draws at most. -/
def baseCost : ℕ := 2 ^ 20 * 132

/-- Bytes counted for `n` elements read. -/
def readCost (n : ℕ) : ℕ := 4 * ((n + 7) / 8 * 8)

theorem readCost_mono {a b : ℕ} (h : a ≤ b) : readCost a ≤ readCost b := by
  unfold readCost
  omega

theorem spends_absorbZerosP : Spends absorbZerosP 32 (fun _ => True) := spends_absorbP _

macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_absorbZerosP)

theorem spends_drawU32P : Spends drawU32P 132 (fun _ => True) := by
  unfold drawU32P
  costed
  omega

macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_drawU32P)

theorem spends_drawBaseFuelP : ∀ fuel : ℕ,
    Spends (drawBaseFuelP fuel) (fuel * 132) (fun _ => True)
  | 0 => spends_failure _ _
  | fuel + 1 => by
    unfold drawBaseFuelP
    refine (spends_bind spends_drawU32P fun _ _ => spends_ite _ (fun _ => spends_pure' _)
      fun _ => spends_drawBaseFuelP fuel).le ?_
    rw [Nat.succ_mul]
    omega

theorem spends_drawBaseP : Spends drawBaseP baseCost (fun _ => True) :=
  spends_drawBaseFuelP (2 ^ 20)

attribute [local irreducible] drawBaseP baseCost

theorem spends_drawEFsP (n : ℕ) :
    Spends (drawEFsP n) (5 * n * baseCost) (fun r => r.length = n) := by
  unfold drawEFsP
  refine (spends_bind (spends_mapM _ baseCost (fun _ => True) _ fun _ _ => spends_drawBaseP)
    fun l hl => spends_pure_post _ ?_).le ?_
  · rw [length_embedEF, hl.1, List.length_range]
    omega
  · rw [List.length_range]
    omega

macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_drawEFsP _)

theorem spends_drawEFP : Spends drawEFP (5 * baseCost) (fun _ => True) := by
  unfold drawEFP
  costed
  omega

macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_drawEFP)

theorem spends_drawIndicesP (bits n : ℕ) :
    Spends (drawIndicesP bits n) (n * 132) (fun r => r.length = n) := by
  unfold drawIndicesP
  refine ((spends_mapM _ 132 (fun _ => True) _ fun _ _ =>
    (spends_bind spends_drawU32P fun _ _ => spends_pure' _).le (Nat.le_refl _)).le ?_).post
      fun r hr => ?_
  · rw [List.length_range]
  · rw [hr.1, List.length_range]

theorem spends_readEFsP (n : ℕ) :
    Spends (readEFsP n) (readCost (5 * n)) (fun r => r.length = n) := by
  unfold readEFsP
  refine (spends_bind (spends_readBaseP _) fun v hv => spends_pure_post _ ?_).le (Nat.le_refl _)
  rw [length_embedEF, hv]
  omega

macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_readEFsP _)

theorem spends_checkPowP (bits : ℕ) : Spends (checkPowP bits) 164 (fun _ => True) := by
  unfold checkPowP
  costed
  omega

macro_rules | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_checkPowP _)

/-! ## The sumcheck -/

/-- Bytes counted for a round of a sumcheck of polynomials of degree `deg`. -/
def scCost (deg : ℕ) : ℕ := readCost (5 * (deg + 1)) + 164 + 5 * baseCost

theorem spends_sumcheckP (target : EF) (nRounds degree powBits : ℕ) :
    Spends (sumcheckP target nRounds degree powBits) (nRounds * scCost degree)
      (fun r => r.1.length ≤ nRounds) := by
  unfold sumcheckP
  dsimp only
  refine (spends_bind (spends_forInRange_idx _ (scCost degree)
    (fun j s => s.2.length ≤ j) _ _ (by simp) fun a _ j s hs => ?_) fun s hs =>
      spends_pure_post _ ?_).le ?_
  · costed
    · simp only [ForInStep.value, List.length_append, List.length_singleton]
      omega
    · unfold scCost
      omega
  · obtain ⟨j, hj, hl⟩ := hs
    rw [range_size] at hj
    exact le_trans hl hj
  · rw [range_size, Nat.sub_zero, Nat.add_zero]

/-! ## The opening -/

/-- Bytes counted for `k` out-of-domain points drawn and their answers read. -/
def oodCost (k : ℕ) : ℕ := 5 * k * baseCost + readCost (5 * k)

theorem oodCost_mono {a b : ℕ} (h : a ≤ b) : oodCost a ≤ oodCost b :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (readCost_mono (by omega))

theorem spends_parseCommitmentP (numVariables nOod : ℕ) :
    Spends (parseCommitmentP numVariables nOod) (32 + oodCost nOod) (fun _ => True) := by
  unfold parseCommitmentP
  costed
  unfold oodCost
  omega

/-- Bytes counted for a round's proof of work and query indices. -/
def queryCost (q : ℕ) : ℕ := 164 + q * 132

theorem spends_queryIndicesP (logHeight : ℕ) (round : WhirRound) :
    Spends (queryIndicesP logHeight round) (queryCost round.numQueries)
      (fun r => logHeight ≤ 24 ∧ r.length = round.numQueries) := by
  unfold queryIndicesP
  refine (spends_bind (spends_needP _) fun _ h24 => spends_bind (spends_checkPowP _) fun _ _ =>
    (spends_drawIndicesP _ _).post fun r hr => ⟨of_decide_eq_true h24, hr⟩).le ?_
  unfold queryCost
  omega

/-- Bytes counted for `q` openings of leaves of `2^fold` elements, in trees of height at most
24. -/
def openCost (q fold : ℕ) : ℕ := q * (20 * 2 ^ fold + 1586)

theorem openCost_mono {q q' f f' : ℕ} (hq : q ≤ q') (hf : f ≤ f') :
    openCost q f ≤ openCost q' f' :=
  Nat.mul_le_mul hq (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hf)) _)

theorem spends_openLeavesP (root : List F) (logHeight : ℕ) (indices : List ℕ)
    (baseLeaves : Bool) (foldingFactor : ℕ) (foldPoint : List EF) (h24 : logHeight ≤ 24) :
    Spends (openLeavesP root logHeight indices baseLeaves foldingFactor foldPoint)
      (openCost indices.length foldingFactor) (fun r => r.length = indices.length) := by
  unfold openLeavesP
  refine ((spends_mapM _ (4 * (5 * 2 ^ foldingFactor) + 2 + logHeight * 66 + 0) (fun _ => True)
    _ fun idx _ => spends_kopeningP (L := 5 * 2 ^ foldingFactor) (fun v _ _ => spends_pure' _)
      fun v hv hl => (hl ?_).elim).le ?_).post fun r hr => hr.1
  · rw [beq_iff_eq.mp hv]
    cases baseLeaves <;> simp
  · exact Nat.mul_le_mul_left _ (by omega)

/-- Bytes counted for a round's combination and the next folding. -/
def frontCost (fold : ℕ) : ℕ := 32 + 5 * baseCost + fold * scCost 2

/-- Bytes counted for a round of the opening, at most. -/
def kroundCost (cfg : WhirConfig) : ℕ :=
  32 + oodCost (maxOod cfg) + queryCost (maxQueries cfg)
    + 3 * openCost (maxQueries cfg) (maxFold cfg) + frontCost (maxFold cfg)

/-- Bytes counted for the opening's last round, at most. -/
def kfinalCost (cfg : WhirConfig) : ℕ :=
  readCost (5 * 2 ^ cfg.numVariables) + queryCost (maxQueries cfg)
    + openCost (maxQueries cfg) (maxFold cfg) + cfg.numVariables * scCost 2

/-- **Bytes counted for the opening of at most three trees**, at most. -/
def kwhirCost (cfg : WhirConfig) : ℕ :=
  164 + 4 * 32 + 3 * (5 * baseCost) + readCost 30 + oodCost cfg.commitmentOodSamples
    + maxFold cfg * scCost 2 + cfg.nRounds * kroundCost cfg + kfinalCost cfg

theorem spends_mFrontP (cfg : WhirConfig) (round : ℕ) (s : MSt) (root : List F)
    (constraints : List SparseStatement) :
    Spends (mFrontP cfg round s root constraints) (frontCost (maxFold cfg))
      (fun r => r.value.2.2.2.2.1 ≤ s.2.2.2.2.1) := by
  unfold mFrontP
  refine (spends_bind (spends_needP _) fun _ _ => spends_bind spends_absorbZerosP fun _ _ =>
    spends_bind spends_drawEFP fun _ _ => spends_bind (spends_sumcheckP _ _ _ _) fun _ _ =>
      spends_bind (spends_needP _) fun _ _ => spends_pure_post
        (P := fun r : ForInStep MSt => r.value.2.2.2.2.1 ≤ s.2.2.2.2.1) _ (Nat.sub_le _ _)).le ?_
  have := Nat.mul_le_mul_right (scCost 2) (factorAt_le cfg (round + 1))
  unfold frontCost
  omega

theorem spends_mRoundP (cfg : WhirConfig) (roots : List (List F)) (scalars : List EF)
    (round : ℕ) (s : MSt) (hn : roots.length ≤ 3) :
    Spends (mRoundP cfg roots scalars round s) (kroundCost cfg)
      (fun r => r.value.2.2.2.2.1 ≤ s.2.2.2.2.1) := by
  unfold mRoundP
  refine (spends_bind (spends_needP _) fun _ _ =>
    spends_bind (spends_parseCommitmentP _ _) fun _ _ =>
      spends_bind (B₂ := 3 * openCost (maxQueries cfg) (maxFold cfg) + frontCost (maxFold cfg))
        (spends_queryIndicesP _ _) fun indices hi => ?_).le ?_
  · have hq : indices.length ≤ maxQueries cfg :=
      (le_of_eq hi.2).trans (numQueries_le cfg round)
    have ho := openCost_mono hq (factorAt_le cfg round)
    dsimp only
    split
    · exact (spends_bind ((spends_mapM _ _ (fun _ => True) _ fun r _ =>
        (spends_openLeavesP r _ indices true _ _ hi.1).post fun _ _ => trivial).le
          (Nat.mul_le_mul hn ho)) fun _ _ => spends_bind (spends_pure' _) fun _ _ =>
            spends_mFrontP cfg round s _ _).le (by omega)
    · exact (spends_bind ((spends_openLeavesP _ _ indices false _ _ hi.1).le ho) fun _ _ =>
        spends_mFrontP cfg round s _ _).le (by omega)
  · have h1 := oodCost_mono (oodSamples_le cfg round)
    have h2 : queryCost cfg.rounds[round]!.numQueries ≤ queryCost (maxQueries cfg) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (numQueries_le cfg round)) _
    unfold kroundCost
    omega

theorem spends_mFinalP (cfg : WhirConfig) (s : MSt) (hv : s.2.2.2.2.1 ≤ cfg.numVariables) :
    Spends (mFinalP cfg s) (kfinalCost cfg) (fun _ => True) := by
  unfold mFinalP
  refine (spends_bind (spends_needP _) fun _ _ =>
    spends_bind (spends_readEFsP _) fun _ _ =>
      spends_bind (spends_queryIndicesP _ _) fun indices hi =>
        spends_bind ((spends_openLeavesP _ _ indices false _ _ hi.1).le
          (openCost_mono ((le_of_eq hi.2).trans (numQueries_le cfg cfg.nRounds))
            (factorAt_le cfg cfg.nRounds))) fun _ _ =>
          spends_bind (spends_needP _) fun _ _ =>
            spends_bind (spends_sumcheckP _ _ _ _) fun _ _ =>
              spends_bind (spends_forIn_free _ _ _ fun _ _ => ?_) fun _ _ =>
                (spends_needP _).post fun _ _ => trivial).le ?_
  · split <;> exact spends_pure' _
  · have h1 : readCost (5 * 2 ^ s.2.2.2.2.1) ≤ readCost (5 * 2 ^ cfg.numVariables) :=
      readCost_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hv))
    have h2 : queryCost cfg.rounds[cfg.nRounds]!.numQueries ≤ queryCost (maxQueries cfg) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (numQueries_le cfg cfg.nRounds)) _
    have h3 := Nat.mul_le_mul_right (scCost 2) hv
    unfold kfinalCost
    omega

theorem spends_verifyWhirManyP (cfg : WhirConfig) (bpb : ℕ) (roots : List (List F))
    (groups : List (List SparseStatement)) :
    Spends (verifyWhirManyP cfg bpb roots groups) (kwhirCost cfg) (fun _ => True) := by
  rw [verifyWhirManyP_eq]
  refine (spends_bind (spends_needP _) fun _ _ => spends_bind (spends_needP _) fun _ _ =>
    spends_bind (spends_needP _) fun _ hn => spends_bind (spends_needP _) fun _ _ =>
    spends_bind spends_absorbZerosP fun _ _ => spends_bind spends_drawEFP fun _ _ =>
    spends_bind (B₁ := readCost 30) (P₁ := fun _ => True) ?_ fun _ _ =>
    spends_bind (spends_checkPowP _) fun _ _ =>
    spends_bind spends_absorbZerosP fun _ _ => spends_bind spends_drawEFP fun _ _ =>
    spends_bind spends_absorbZerosP fun _ _ => spends_bind (spends_drawEFsP _) fun _ _ =>
    spends_bind (spends_readEFsP _) fun _ _ =>
    spends_bind spends_absorbZerosP fun _ _ => spends_bind spends_drawEFP fun _ _ =>
    spends_bind (spends_sumcheckP _ _ _ _) fun _ _ =>
    spends_bind (spends_forIn_le _ (kroundCost cfg)
      (fun s : MSt => s.2.2.2.2.1 ≤ cfg.numVariables) _ _ (Nat.sub_le _ _) fun a _ s hs =>
        (spends_mRoundP cfg roots _ a s ?_).post fun r hr => le_trans hr hs) fun s hs =>
    spends_mFinalP cfg s hs).le ?_
  · have h3 : roots.length ≤ 3 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
      exact hn.1.2
    refine ((spends_readEFsP _).post fun _ _ => trivial).le (readCost_mono ?_)
    have : roots.length * (roots.length - 1) ≤ 3 * 2 :=
      Nat.mul_le_mul h3 (by omega)
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
    exact hn.1.2
  · have h1 := Nat.mul_le_mul_right (scCost 2) (factorAt_le cfg 0)
    rw [List.length_range']
    unfold kwhirCost oodCost
    omega

/-! ## The verification -/

/-- **Bytes counted for the verification from the proof's first element on**, at most: `rl` is
the logarithm of the region's length, `CW` bounds the opening's count. -/
def tbodyCost (rl CW : ℕ) : ℕ :=
  192 + 180 * baseCost + 5 * rl * baseCost + 26 * scCost 11 + 5 * readCost (5 * tClaimMax) + CW

theorem tbodyCost_mono {rl rl' : ℕ} (h : rl ≤ rl') (CW : ℕ) :
    tbodyCost rl CW ≤ tbodyCost rl' CW := by
  have := Nat.mul_le_mul_right baseCost (Nat.mul_le_mul_left 5 h)
  unfold tbodyCost
  omega

/-- One step of the body: what is next counts what the cost rules say. -/
local macro "kstep" : tactic =>
  `(tactic| ((with_reducible apply (newGoals := .nonDependentOnly) kcloses_bind) <;> [spends; skip]))

attribute [local irreducible] KP.bind KP.costs needP

set_option maxRecDepth 8000 in
theorem kcloses_terminalBodyP (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (publicInput : List F) (region : Region)
    (fixed : Fixed) (CW : ℕ) (hW : ∀ a b cfg, whirConfig a b = some cfg → kwhirCost cfg ≤ CW) :
    KCloses (terminalBodyP whirConfig profile bytecodeLog publicInput region fixed)
      (tbodyCost (Nat.log2 region.values.length) CW) := by
  unfold terminalBodyP
  dsimp only
  apply (newGoals := .nonDependentOnly) KCloses.le
  · apply (newGoals := .nonDependentOnly) kcloses_bind (spends_readBaseP 5)
    intro dims hd
    obtain ⟨d0, d1, a, b, c, rfl⟩ : ∃ d0 d1 a b c, dims = [d0, d1, a, b, c] := by
      match dims, hd with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    kstep; intro _ _
    kstep; intro _ hlm
    kstep; intro _ hbls
    kstep; intro _ _
    kstep; intro _ hheights
    kstep; intro _ _
    kstep; intro _ _
    split
    swap
    · apply kcloses_failure
    next cfg hcfg =>
    kstep; intro _ _
    kstep; intro _ _
    kstep; intro _ _
    kstep; intro primary _
    kstep; intro _ _
    kstep; intro fixedRoot _
    kstep; intro _ _
    kstep; intro gamma _
    kstep; intro _ _
    kstep; intro beta _
    split
    swap
    · apply kcloses_failure
    next fo hfo =>
    generalize hlay : layout _ _ _ = lay
    obtain ⟨secs, helperLength⟩ := lay
    have hsecs : secs = (layout d1.val bytecodeLog (wh3 a.val b.val c.val)).1 :=
      (congrArg Prod.fst hlay).symm
    subst hsecs
    dsimp only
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
    have hn26 : ((layout d1.val bytecodeLog (wh3 a.val b.val c.val)).1.map (·.logRows)).foldl
        max 0 ≤ 26 := foldl_max_le _ 0 (Nat.zero_le _) fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact layout_logRows_le hlm'.2 (by omega) hh.1.2 (by omega) (by omega) s hs
    have hlen : (layout d1.val bytecodeLog (wh3 a.val b.val c.val)).1.length = 5 := by
      have := (layout_core d1.val bytecodeLog (wh3 a.val b.val c.val)).length_eq
      rw [List.length_map] at this
      rw [this]
      rfl
    kstep; intro _ _
    kstep; intro helper _
    kstep; intro _ _
    apply (newGoals := .nonDependentOnly) kcloses_bind (B₁ := 5 * 26 * baseCost)
      ((spends_drawEFsP _).le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn26)))
    intro eqPoint heq
    kstep; intro alpha _
    kstep; intro balanceWeight _
    apply (newGoals := .nonDependentOnly) kcloses_bind (B₁ := 26 * scCost 11)
      ((spends_sumcheckP _ _ _ _).le (Nat.mul_le_mul_right _ ((le_of_eq heq).trans hn26)))
    intro sc _
    obtain ⟨scPoint, scValue⟩ := sc
    dsimp only
    apply (newGoals := .nonDependentOnly) kcloses_bind (B₁ := 5 * readCost (5 * tClaimMax))
      (P := fun _ => True) (((spends_mapM _ (readCost (5 * tClaimMax)) (fun _ => True) _
        fun s hs => ((spends_readEFsP _).le (readCost_mono (Nat.mul_le_mul_left _
          (section_sizes hs).1))).post fun _ _ => trivial).le (by rw [hlen])).post
            fun _ _ => trivial)
    intro claims _
    kstep; intro _ _
    kstep; intro publicPoint _
    kstep; intro regionPoint _
    exact kcloses_bind ((spends_verifyWhirManyP _ _ _ _).le (hW _ _ cfg hcfg))
      fun _ _ => kcloses_consumedP
  · unfold tbodyCost
    omega

/-- **The terminal verifier's program**: its checks of the input, what it absorbs of it, then
the verification from the proof's first element on. -/
def tVerifyP (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (publicInput : List F) (region : Region)
    (fixed : Fixed) : KP Unit := do
  needP (profile.valid && !profile.zkWhir && profile.securityBits ≤ 120)
  needP (fixed.valid && region.valid && fixed.bound region.values)
  needP (publicInput.length == 8)
  absorbP modeObservation
  absorbP publicInput
  absorbP region.header
  absorbP region.values
  absorbP (statementObservation fixed.statements)
  terminalBodyP whirConfig profile bytecodeLog publicInput region fixed

theorem verifyTerminalM_eq (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (publicInput : List F) (region : Region)
    (fixed : Fixed) :
    verifyTerminalM queryHash whirConfig profile bytecodeLog publicInput region fixed
      = (tVerifyP whirConfig profile bytecodeLog publicInput region fixed).run queryHash := by
  unfold verifyTerminalM tVerifyP
  exact (KReified.bind (N := []) (KReified.need _) fun _ =>
    KReified.bind (KReified.need _) fun _ => KReified.bind (KReified.need _) fun _ =>
    KReified.bind (KReified.absorb _) fun _ => KReified.bind (KReified.absorb _) fun _ =>
    KReified.bind (KReified.absorb _) fun _ => KReified.bind (KReified.absorb _) fun _ =>
    KReified.bind (KReified.absorb _) fun _ =>
      KReified.terminalBody whirConfig profile bytecodeLog publicInput region fixed).run_eq
    HComp queryHash

/-- Bytes counted for what the verifier absorbs of its input. -/
def tinputCost (region : Region) (fixed : Fixed) : ℕ :=
  4 * (24 + region.values.length + (statementObservation fixed.statements).length)

theorem kcloses_tVerifyP (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (publicInput : List F) (region : Region)
    (fixed : Fixed) (CW : ℕ) (hW : ∀ a b cfg, whirConfig a b = some cfg → kwhirCost cfg ≤ CW) :
    KCloses (tVerifyP whirConfig profile bytecodeLog publicInput region fixed)
      (tinputCost region fixed + tbodyCost 26 CW) := by
  unfold tVerifyP
  refine (kcloses_bind (spends_needP _) fun _ _ => kcloses_bind (spends_needP _) fun _ hv =>
    kcloses_bind (spends_needP _) fun _ hpub => kcloses_bind (spends_absorbP _) fun _ _ =>
    kcloses_bind (B₁ := 32) ((spends_absorbP _).le (by rw [beq_iff_eq.mp hpub])) fun _ _ =>
    kcloses_bind (spends_absorbP _) fun _ _ => kcloses_bind (spends_absorbP _) fun _ _ =>
    kcloses_bind (spends_absorbP _) fun _ _ =>
      (kcloses_terminalBodyP whirConfig profile bytecodeLog publicInput region fixed CW hW).le
        (tbodyCost_mono (rl' := 26) ?_ CW)).le ?_
  · simp only [Bool.and_eq_true] at hv
    have hr := hv.1.2
    unfold Region.valid at hr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
    by_contra hcon
    have : 2 ^ 27 ≤ 2 ^ Nat.log2 region.values.length :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have e1 : modeObservation.length = 8 := rfl
    have e2 : region.header.length = 8 := rfl
    unfold tinputCost
    omega

/-- **What an accepting terminal verifier spends.** Run on the oracle from a log whose digests
are of 32 bytes, it adds to the log's size at most what it was given to absorb and the body's
count, and the proof has at most a quarter of that count of elements; the public input has 8.
`CW` bounds the count of an opening of the parameters' table. -/
theorem terminal_size (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Profile) (bytecodeLog : ℕ) (CW : ℕ)
    (hW : ∀ a b cfg, whirConfig a b = some cfg → kwhirCost cfg ≤ CW)
    (b : {b : TInput // b.Small}) {E₁ E : HLog} (h0 : ∀ e ∈ E₁, e.2.length = 32)
    (h : HRuns (tVerify whirConfig profile bytecodeLog b) E₁ true E) :
    logSize E ≤ logSize E₁ + 51 + (tinputCost b.1.region b.1.fixed + tbodyCost 26 CW)
      ∧ 4 * b.1.proof.transcript.size ≤ tinputCost b.1.region b.1.fixed + tbodyCost 26 CW
      ∧ b.1.publicInput.length = 8 := by
  revert h
  obtain ⟨⟨cap, pub, region, fixed, proof⟩, hcap, -⟩ := b
  intro h
  dsimp only at hcap ⊢
  unfold tVerify verifyTerminal at h
  obtain ⟨r, E', hr, hpure⟩ := (hruns_bind _ _ _ _ _).mp h
  obtain ⟨hsome, rfl⟩ := (hruns_pure _ _ _ _).mp hpure
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hsome.symm
  have hr' : KRuns (verifyTerminalM queryHash whirConfig profile bytecodeLog pub region fixed)
    (KState.start cap proof) E₁ u s' E := hr
  have hpub : pub.length = 8 := by
    let _ := hsupportIn E
    have hret : Ret (verifyTerminalM queryHash whirConfig profile bytecodeLog pub region fixed)
      (KState.start cap proof) u s' := kruns_ret hr'
    unfold verifyTerminalM at hret
    simp only [ret_bind, ret_need] at hret
    obtain ⟨_, _, -, _, _, -, _, _, ⟨hp, -⟩, -⟩ := hret
    exact beq_iff_eq.mp hp
  rw [verifyTerminalM_eq] at hr'
  obtain ⟨hE, hT⟩ := ksize_of_closes
    (kcloses_tVerifyP whirConfig profile bytecodeLog pub region fixed CW hW) h0 hr' rfl
  have hin : (KState.start cap proof).input.length = 51 := by
    have : tName.length = 19 := by decide +kernel
    show (tName ++ cap.flatMap leBytes).length = 51
    rw [List.length_append, length_flatMap_leBytes, this, hcap]
  rw [hin] at hE
  exact ⟨hE, hT, hpub⟩

end ZkLeanVM.Terminal
