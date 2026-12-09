module

public import ZkLeanVM.Fs.Cost
public import ZkLeanVM.Fs.Code

@[expose] public section

/-!
# What the verifier of a proof that is not masked costs

Each part of the verifier's tree makes at most so many calls (`Spends`), counted along its shape:
the transcript's operations, the sumcheck, the opening, LogUp's GKR.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier

/-! ## The transcript -/

theorem spends_sampleRatesP : ∀ n : ℕ, Spends (sampleRatesP n) (n - 1) (fun _ => True)
  | 0 => spends_pure' _
  | 1 => spends_sampleRateP
  | n + 2 => by
    have heq : sampleRatesP (n + 1 + 1) = sampleRatesP (n + 1) >>= fun first =>
        duplexP >>= fun _ => sampleRateP >>= fun last => pure (first ++ last) := rfl
    rw [heq]
    exact (spends_bind (spends_sampleRatesP (n + 1)) fun _ _ =>
      spends_bind spends_duplexP fun _ _ =>
        spends_bind spends_sampleRateP fun _ _ => spends_pure' _).le (by omega)

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_sampleRatesP _)

theorem spends_sampleEFsP (n : ℕ) :
    Spends (sampleEFsP n) ((5 * n + 7) / 8 - 1) (fun _ => True) := by
  unfold sampleEFsP
  apply (newGoals := .nonDependentOnly) Costed.Spends.le
  · spends
  · simp only [rate]
    omega

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_sampleEFsP _)
theorem spends_sampleEFP : Spends sampleEFP 0 (fun _ => True) := by
  unfold sampleEFP
  costed
  simp

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_sampleEFP)

theorem spends_sampleInRangeP (bits n : ℕ) :
    Spends (sampleInRangeP bits n) ((n + 7) / 8 - 1) (fun r => r.length ≤ n) := by
  unfold sampleInRangeP
  costed
  · simp
  · simp only [rate]
    omega

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_sampleInRangeP _ _)

theorem spends_nextEFsP (n : ℕ) :
    Spends (nextEFsP n) ((5 * n + 7) / 8) (fun r => r.length = n) := by
  unfold nextEFsP
  costed
  · rename_i v hv
    rw [length_embedEF, hv]
    omega
  · omega

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_nextEFsP _)

theorem spends_nextEFP : Spends nextEFP 1 (fun _ => True) := by
  unfold nextEFP
  costed
  simp

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_nextEFP)

theorem spends_checkPowGrindingP (bits : ℕ) :
    Spends (checkPowGrindingP bits) 2 (fun _ => True) := by
  unfold checkPowGrindingP
  costed
  simp [rate]

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_checkPowGrindingP _)

/-! ## The sumcheck -/

theorem spends_verifySumcheckP (target : EF) (nRounds degree powBits : ℕ) :
    Spends (verifySumcheckP target nRounds degree powBits)
      (nRounds * ((5 * (degree + 1) + 7) / 8 + 2)) (fun r => r.1.length ≤ nRounds) := by
  unfold verifySumcheckP
  dsimp only
  refine (spends_bind (spends_forInRange_idx _ ((5 * (degree + 1) + 7) / 8 + 2)
    (fun j s => s.2.length ≤ j) _ _ (by simp) fun a _ j s hs => ?_) fun s hs =>
      spends_pure_post _ ?_).le ?_
  · costed
    · simp only [ForInStep.value, List.length_append, List.length_singleton]
      omega
    · omega
  · obtain ⟨j, hj, hl⟩ := hs
    rw [range_size] at hj
    exact le_trans hl hj
  · rw [range_size, Nat.sub_zero, Nat.add_zero]

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_verifySumcheckP _ _ _ _)
/-! ## The opening -/

/-- Calls to draw `k` out-of-domain points and read their answers. -/
def oodCalls (k : ℕ) : ℕ := 2 * ((5 * k + 7) / 8)

theorem spends_parseP (n k : ℕ) : Spends (parseP n k) (1 + oodCalls k) (fun _ => True) := by
  unfold parseP
  costed
  unfold oodCalls
  omega

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_parseP _ _)

/-- Calls of a round's queries: the grinding, the indices, and by query a leaf of at most
`5 · 2^fold` elements and a path of `logHeight` digests. -/
def queryCalls (numQueries fold logHeight : ℕ) : ℕ :=
  2 + (numQueries + 7) / 8 + numQueries * (5 * 2 ^ fold / 8 + 1 + logHeight)

theorem spends_whirQueriesP (root : List F) (logHeight : ℕ) (round : WhirRound)
    (baseLeaves : Bool) (foldingFactor nextVars : ℕ) (foldPoint : List EF) :
    Spends (whirQueriesP root logHeight round baseLeaves foldingFactor nextVars foldPoint)
      (queryCalls round.numQueries foldingFactor logHeight) (fun _ => True) := by
  unfold whirQueriesP
  costed
  · rename_i indices _ hind
    refine ((spends_mapM _ (5 * 2 ^ foldingFactor / 8 + 1 + logHeight + 0) (fun _ => True) _
      fun idx _ => spends_openingP (L := 5 * 2 ^ foldingFactor) (fun v _ hl => ?_)
        fun v _ hl => ?_).le (Nat.mul_le_mul_right _ hind)).post fun _ _ => trivial
    · costed
      omega
    · refine (spends_bind (B₂ := 0) (spends_requireP _) fun _ h => (hl ?_).elim).le
        (Nat.le_refl 0)
      rw [beq_iff_eq.mp h]
      cases baseLeaves <;> simp
  · unfold queryCalls
    simp only [Nat.add_zero]
    omega

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_whirQueriesP _ _ _ _ _ _ _)

/-- The most variables a round folds. -/
def maxFold (cfg : WhirConfig) : ℕ := max cfg.firstFoldingFactor cfg.subsequentFoldingFactor

/-- The most queries a round makes. -/
def maxQueries (cfg : WhirConfig) : ℕ := (cfg.rounds.map (·.numQueries)).foldl max 0

/-- The most out-of-domain samples a round draws. -/
def maxOod (cfg : WhirConfig) : ℕ := (cfg.rounds.map (·.oodSamples)).foldl max 0

/-- The variables the first `j` rounds fold. -/
def foldedVars (cfg : WhirConfig) (j : ℕ) : ℕ := ((List.range j).map cfg.factorAt).sum

/-- The variables of the polynomial sent at the end. -/
def finalVars (cfg : WhirConfig) : ℕ := cfg.numVariables - foldedVars cfg (cfg.nRounds + 1)

/-- Calls of a round, at most: the folding sumcheck, the next commitment, the queries. -/
def roundCalls (cfg : WhirConfig) : ℕ :=
  2 + 4 * maxFold cfg + oodCalls (maxOod cfg)
    + queryCalls (maxQueries cfg) (maxFold cfg) (cfg.numVariables + cfg.logInvRate)

/-- **Calls of an opening that is not hidden**, at most: its rounds, the polynomial sent at the
end and the last sumcheck. -/
def whirCalls (cfg : WhirConfig) : ℕ :=
  (cfg.nRounds + 1) * roundCalls cfg + (5 * 2 ^ finalVars cfg + 7) / 8 + 4 * finalVars cfg

theorem factorAt_le (cfg : WhirConfig) (r : ℕ) : cfg.factorAt r ≤ maxFold cfg := by
  unfold WhirConfig.factorAt maxFold
  split <;> omega

theorem getElem!_le (l : List WhirRound) (g : WhirRound → ℕ) (hg : g default = 0) (i : ℕ) :
    g l[i]! ≤ (l.map g).foldl max 0 := by
  rw [List.getElem!_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp [hg]
  | some x => exact le_foldl_max _ _ _ (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

theorem numQueries_le (cfg : WhirConfig) (i : ℕ) : cfg.rounds[i]!.numQueries ≤ maxQueries cfg :=
  getElem!_le _ (·.numQueries) rfl i

theorem oodSamples_le (cfg : WhirConfig) (i : ℕ) : cfg.rounds[i]!.oodSamples ≤ maxOod cfg :=
  getElem!_le _ (·.oodSamples) rfl i

theorem oodCalls_mono {a b : ℕ} (h : a ≤ b) : oodCalls a ≤ oodCalls b := by
  unfold oodCalls
  omega

theorem queryCalls_mono {q q' f f' h h' : ℕ} (hq : q ≤ q') (hf : f ≤ f') (hh : h ≤ h') :
    queryCalls q f h ≤ queryCalls q' f' h' := by
  unfold queryCalls
  have h1 : 5 * 2 ^ f / 8 ≤ 5 * 2 ^ f' / 8 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hf))
  have h2 : q * (5 * 2 ^ f / 8 + 1 + h) ≤ q' * (5 * 2 ^ f' / 8 + 1 + h') :=
    Nat.mul_le_mul hq (by omega)
  omega

theorem foldedVars_succ (cfg : WhirConfig) (j : ℕ) :
    foldedVars cfg (j + 1) = foldedVars cfg j + cfg.factorAt j := by
  simp [foldedVars, List.range_succ]

theorem spends_verifyWhirP (cfg : WhirConfig) (commitment : WhirCommitment)
    (statements : List SparseStatement) :
    Spends (verifyWhirP cfg commitment statements) (whirCalls cfg) (fun _ => True) := by
  unfold verifyWhirP
  dsimp only
  costed
  · -- the rounds
    refine spends_forInRange_turns _ (roundCalls cfg) (fun j s =>
      s.1 + foldedVars cfg j = cfg.numVariables ∧ s.2.1 ≤ cfg.numVariables + cfg.logInvRate)
      0 cfg.nRounds _ ⟨by simp [foldedVars], le_rfl⟩ fun j hj s hs => ?_
    rw [Nat.zero_add]
    costed
    · rename_i _ hreq _ _ _ _ _ hred
      obtain ⟨h1, h2⟩ := of_decide_eq_true hreq
      refine ⟨_, rfl, ?_, le_trans (Nat.sub_le _ _) hs.2⟩
      dsimp only
      rw [foldedVars_succ]
      omega
    · have := factorAt_le cfg j
      have := oodCalls_mono (oodSamples_le cfg j)
      have := queryCalls_mono (numQueries_le cfg j) (factorAt_le cfg j)
        (show s.2.1 - cfg.factorAt j ≤ cfg.numVariables + cfg.logInvRate by omega)
      unfold roundCalls
      omega
  · -- the polynomial sent at the end
    rename_i s hs _ _ _ _ _ _ _ hreq
    obtain ⟨h1, h2⟩ := of_decide_eq_true hreq
    have hfin : s.1 - cfg.factorAt cfg.nRounds = finalVars cfg := by
      have := hs.1
      simp only [Nat.sub_zero] at this
      unfold finalVars
      rw [foldedVars_succ]
      omega
    rw [hfin]
    exact spends_nextEFsP _
  · rename_i s hs _ _ _ _ _ _ _ hreq _ _
    exact (spends_whirQueriesP _ _ _ _ _ _ _).le (queryCalls_mono (numQueries_le cfg _) (factorAt_le cfg _)
      (show s.2.1 - cfg.factorAt cfg.nRounds ≤ cfg.numVariables + cfg.logInvRate by
        have := hs.2
        omega))
  · exact spends_forIn_free _ _ _ fun _ _ => by costed; omega
  · rename_i s hs _ _ _ _ _ _ _ hreq _ _ _ _ _ _
    obtain ⟨h1, h2⟩ := of_decide_eq_true hreq
    have hfin : s.1 - cfg.factorAt cfg.nRounds = finalVars cfg := by
      have := hs.1
      simp only [Nat.sub_zero] at this
      unfold finalVars
      rw [foldedVars_succ]
      omega
    rw [hfin]
    exact spends_verifySumcheckP _ _ _ _
  · exact spends_forIn_free _ _ _ fun _ _ => by costed; simp
  · have hR : 1 + 4 * cfg.factorAt cfg.nRounds + queryCalls (maxQueries cfg) (maxFold cfg)
        (cfg.numVariables + cfg.logInvRate) ≤ roundCalls cfg := by
      have := factorAt_le cfg cfg.nRounds
      unfold roundCalls
      omega
    unfold whirCalls
    rw [Nat.succ_mul cfg.nRounds]
    simp only [Nat.sub_zero]
    omega

macro_rules
  | `(tactic| spends_atom) => `(tactic| with_reducible exact spends_verifyWhirP _ _ _)
/-! ## The buses -/

/-- Calls of the fraction sum's argument over `nVars` variables, at most. -/
def gkrCalls (nVars : ℕ) : ℕ := 43 + nVars * (4 + 5 * nVars)

theorem spends_verifyGkrQuotientP (nVars : ℕ) :
    Spends (verifyGkrQuotientP nVars) (gkrCalls nVars) (fun _ => True) := by
  unfold verifyGkrQuotientP
  dsimp only
  costed
  · refine spends_forInRange _ (4 + 5 * nVars) (fun _ => True) _ _ trivial fun a ha s _ => ?_
    have ha' : a < nVars := by
      simp only [List.mem_range', range_size] at ha
      omega
    costed
    omega
  · rw [range_size]
    have := Nat.mul_le_mul_right (4 + 5 * nVars) (Nat.sub_le nVars 5)
    unfold gkrCalls
    omega

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_verifyGkrQuotientP _)

/-- Elements a table's buses read, at most. -/
def busReads (t : Table) : ℕ :=
  (t.buses.map fun b => if b.cols.isEmpty then 2 else b.nTerms * b.cols.length).sum

/-- Elements the buses read, at most. -/
def logupReads (tables : List (Table × ℕ)) : ℕ := 3 + (tables.map fun x => busReads x.1).sum

theorem length_columnsAt (bus : Bus) (i : ℕ) : (bus.columnsAt i).length = bus.cols.length := by
  unfold Bus.columnsAt
  split <;> simp [*]

set_option linter.overlappingInstances false

section
variable {n : Type → Type} [Monad n] [Alternative n] [Costed n] [CostedFail n]
  {V : Type} [LinearValue V]

theorem spends_logupClaims (next : ℕ → n (List V)) (c : ℕ)
    (hnext : ∀ k, Spends (next k) (c * k) fun _ => True)
    (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (gkrPoint : List EF) :
    Spends (logupClaims next gamma beta betaEq logMemory bytecode tables gkrPoint)
      (c * logupReads tables) (fun _ => True) := by
  unfold logupClaims
  dsimp only
  simp only [pure_alt]
  costed
  · exact hnext 1
  · exact hnext 1
  · exact hnext 1
  · exact spends_forIn_free _ _ _ fun _ _ => spends_pure' _
  · refine spends_forIn _ (fun x : Table × ℕ => c * busReads x.1) (fun _ => True) _ _ trivial
      fun x _ s _ => ?_
    costed
    · refine spends_forIn _
        (fun b : Bus => c * (if b.cols.isEmpty then 2 else b.nTerms * b.cols.length))
        (fun _ => True) _ _ trivial fun bus _ s' _ => ?_
      split
      · next hb =>
        costed
        · exact hnext 1
        · exact hnext 1
        · omega
      · next hb =>
        costed
        · refine spends_forInRange _ (c * bus.cols.length) (fun _ => True) _ _ trivial
            fun i _ s'' _ => ?_
          costed
          · exact hnext _
          · rw [Nat.add_zero]
            exact Nat.mul_le_mul_left _
              (le_trans (List.length_filter_le _ _) (le_of_eq (length_columnsAt bus i)))
        · rw [range_size, Nat.sub_zero, Nat.add_zero, Nat.mul_left_comm]
    · simp only [busReads, List.sum_map_mul_left, Nat.add_zero]
      exact le_rfl
  · simp only [logupReads, List.sum_map_mul_left, Nat.mul_add]
    omega

end
theorem nextEFsP_le (k : ℕ) : Spends (nextEFsP k) (1 * k) fun _ => True :=
  ((spends_nextEFsP k).le (by omega)).post fun _ _ => trivial

theorem spends_verifyLogupP (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ)
    (bytecode : List F) (tables : List (Table × ℕ)) :
    Spends (verifyLogupP gamma beta betaEq logMemory bytecode tables)
      (gkrCalls (logupNVars logMemory (Nat.log2 bytecode.length - 4) tables) + logupReads tables)
      (fun _ => True) := by
  unfold verifyLogupP
  dsimp only
  costed
  · exact spends_logupClaims nextEFsP 1 nextEFsP_le _ _ _ _ _ _ _
  · omega

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_verifyLogupP _ _ _ _ _ _)

/-! ## The hiding opening -/

/-- Calls to open rows of `w` base elements at `q` positions of a tree of height `h`. -/
def rowCalls (q w h : ℕ) : ℕ := q * ((w + 11) / 8 + 1 + h)

theorem rowCalls_mono {q q' w w' h h' : ℕ} (hq : q ≤ q') (hw : w ≤ w') (hh : h ≤ h') :
    rowCalls q w h ≤ rowCalls q' w' h' :=
  Nat.mul_le_mul hq (by omega)

theorem spends_readOpeningsP (root : List F) (indices : List ℕ) (logHeight width : ℕ)
    (baseField : Bool) :
    Spends (readOpeningsP root indices logHeight width baseField)
      (rowCalls indices.length (5 * width) logHeight) (fun r => r.length = indices.length) := by
  unfold readOpeningsP
  dsimp only
  refine ((spends_mapM _ (leafWidth (if baseField then width else 5 * width) / 8 + 1 + logHeight
    + 0) (fun _ => True) _ fun idx _ => spends_openingP
      (L := leafWidth (if baseField then width else 5 * width))
      (fun v _ _ => spends_pure' _) fun v hv hl => (hl (le_of_eq (beq_iff_eq.mp hv))).elim).le
        (Nat.mul_le_mul_left _ ?_)).post fun r hr => hr.1
  unfold leafWidth zkLeafSalt
  split <;> omega

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_readOpeningsP _ _ _ _ _)

theorem spends_readFoldedRowsP (cfg : WhirConfig) (root : List F) (index : ℕ)
    (positions : List ℕ) (gammas : List EF) :
    Spends (readFoldedRowsP cfg root index positions gammas)
      (rowCalls positions.length (5 * 2 ^ (cfg.oracle index).fold) (cfg.oracle index).logHeight)
      (fun r => r.length = positions.length) := by
  unfold readFoldedRowsP
  dsimp only
  costed
  · rwa [List.length_map]
  · omega

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_readFoldedRowsP _ _ _ _ _)

theorem spends_replayBatchP (rel : Relation) (k powBits : ℕ) :
    Spends (replayBatchP rel k powBits) (1 + 4 * k) fun r =>
      r.masks.length ≤ rel.masks.length + k ∧
        ∀ M, 3 ≤ M → (∀ m ∈ rel.masks, m.length ≤ M) → ∀ m ∈ r.masks, m.length ≤ M := by
  unfold replayBatchP
  dsimp only
  costed
  · rename_i x hx
    refine ⟨by simp only [List.length_append, List.length_map]; omega, fun M hM hrel m hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      rw [List.length_map]
      exact hrel m' hm'
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hm
      simp only [powers, List.length_map, List.length_range, zkWhirEll]
      exact hM
  · unfold zkWhirEll
    omega

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_replayBatchP _ _ _)
theorem getD_le (l : List WhirRound) (g : WhirRound → ℕ) (hg : g default = 0) (i : ℕ) :
    g (l.getD i default) ≤ (l.map g).foldl max 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp [hg]
  | some x => exact le_foldl_max _ _ _ (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

theorem oracle_randomness_le (cfg : WhirConfig) (i : ℕ) :
    (cfg.oracle i).randomness ≤ maxQueries cfg :=
  getD_le _ (·.numQueries) rfl i

theorem oracle_fold_le (cfg : WhirConfig) (i : ℕ) : (cfg.oracle i).fold ≤ maxFold cfg :=
  factorAt_le cfg i

theorem oracle_vars_le (cfg : WhirConfig) (i : ℕ) : (cfg.oracle i).vars ≤ cfg.numVariables :=
  Nat.sub_le _ _

/-- The longest mask, at most. -/
def maskLen (cfg : WhirConfig) : ℕ := 3 + maxQueries cfg + maxOod cfg

/-- The masks, at most. -/
def maskCount (cfg : WhirConfig) : ℕ := (cfg.nRounds + 1) * (maxFold cfg + 1)

/-- Calls of a round of a hiding opening, at most. -/
def zkRoundCalls (cfg : WhirConfig) : ℕ :=
  5 + oodCalls (maxOod cfg) + (maxQueries cfg + 7) / 8
    + rowCalls (maxQueries cfg) (5 * 2 ^ maxFold cfg) 24 + (1 + 4 * maxFold cfg)

/-- **Calls of a hiding opening**, at most. -/
def zkWhirCalls (cfg : WhirConfig) : ℕ :=
  (3 + 4 * maxFold cfg) + cfg.nRounds * zkRoundCalls cfg
    + (9 + (5 * (2 ^ cfg.numVariables + maxQueries cfg) + 7) / 8
      + maskCount cfg * ((5 * (maskLen cfg + cfg.maskQueries) + 7) / 8)
      + (maxQueries cfg + 7) / 8 + 2 * rowCalls (maxQueries cfg) (5 * 2 ^ maxFold cfg) 24
      + (cfg.maskQueries + 7) / 8
      + (cfg.nRounds + 1) * rowCalls cfg.maskQueries (5 * (1 + maxFold cfg)) 24
      + rowCalls cfg.maskQueries (5 * maskCount cfg) 24 + 4 * cfg.numVariables)

/-- What the rounds of a hiding opening keep: a tree of masks more by round, as wide as a fold
allows, and masks no more and no longer than the configuration allows. -/
abbrev ZkInv (cfg : WhirConfig) (j : ℕ) (s : List (List F × ℕ) × Relation × List F) : Prop :=
  s.1.length = j + 1 ∧ (∀ p ∈ s.1, p.2 ≤ 1 + maxFold cfg) ∧
    s.2.1.masks.length ≤ (j + 1) * (maxFold cfg + 1) ∧ ∀ m ∈ s.2.1.masks, m.length ≤ maskLen cfg

set_option maxRecDepth 8000 in
theorem spends_verifyZkWhirP (cfg : WhirConfig) (root : List F)
    (statement : List SparseStatement) (pads : Option PadClaim) :
    Spends (verifyZkWhirP cfg root statement pads) (zkWhirCalls cfg) (fun _ => True) := by
  unfold verifyZkWhirP
  dsimp only
  costed
  iterate 2
    · -- the rounds
      rename_i rel hrel
      refine spends_forInRange_turns _ (zkRoundCalls cfg) (ZkInv cfg) 0 cfg.nRounds _
        ⟨rfl, ?_, ?_, ?_⟩ fun j hj s hs => ?_
      · intro p hp
        rw [List.mem_singleton.mp hp]
        exact le_trans (oracle_fold_le cfg 0) (Nat.le_add_left _ _)
      · have h1 := hrel.1
        have h2 := oracle_fold_le cfg 0
        dsimp only [List.length_nil] at h1 ⊢
        omega
      · exact hrel.2 _ (Nat.le_add_right_of_le (Nat.le_add_right 3 _)) fun m hm => by simp at hm
      · rw [Nat.zero_add]
        costed
        · exact (spends_readFoldedRowsP _ _ _ _ _).le (rowCalls_mono
            (le_trans ‹_ ≤ (cfg.oracle j).randomness› (oracle_randomness_le cfg j))
            (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (oracle_fold_le cfg j)))
            (of_decide_eq_true ‹decide ((cfg.oracle j).logHeight ≤ 24) = true›))
        · exact spends_forIn_pure _ (fun s' => s'.1.length
              ≤ (cfg.oracle j).randomness + (cfg.rounds.getD j default).oodSamples) _ _ (by simp)
            fun x _ s' hs' => spends_pure_post _ (by
              dsimp only [ForInStep.value]
              rw [List.length_zipWith]
              exact le_trans (Nat.min_le_left _ _) hs')
        · rename_i s1 hs1 x hx
          refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton, hs.1]
          · intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · exact hs.2.1 p hp
            · rw [List.mem_singleton.mp hp]
              exact Nat.add_le_add_left (oracle_fold_le cfg (j + 1)) 1
          · have h1 := hx.1
            have h2 := oracle_fold_le cfg (j + 1)
            have h3 := hs.2.2.1
            have e : (j + 1 + 1) * (maxFold cfg + 1)
                = (j + 1) * (maxFold cfg + 1) + (maxFold cfg + 1) := Nat.succ_mul _ _
            simp only [List.length_append, List.length_singleton] at h1
            dsimp only
            omega
          · refine hx.2 _ (Nat.le_add_right_of_le (Nat.le_add_right 3 _)) fun m hm => ?_
            rcases List.mem_append.mp hm with hm | hm
            · exact hs.2.2.2 m hm
            · rw [List.mem_singleton.mp hm]
              have h1 := oracle_randomness_le cfg j
              have h2 : (cfg.rounds.getD j default).oodSamples ≤ maxOod cfg :=
                getD_le _ (·.oodSamples) rfl j
              unfold maskLen
              omega
        · have h1 : (cfg.rounds.getD j default).oodSamples ≤ maxOod cfg :=
            getD_le _ (·.oodSamples) rfl j
          have h2 := oracle_randomness_le cfg j
          have h3 := oracle_fold_le cfg (j + 1)
          unfold zkRoundCalls oodCalls
          omega
    · -- the reveals
      have hI := ‹ZkInv cfg _ _›
      exact ((spends_mapM _ ((5 * (maskLen cfg + cfg.maskQueries) + 7) / 8) (fun _ => True) _
        fun m hm => ((spends_nextEFsP _).le (by have := hI.2.2.2 m hm; omega)).post
          fun _ _ => trivial).le (Nat.mul_le_mul_right _ hI.2.2.1)).post fun _ _ => trivial
    · exact (spends_readFoldedRowsP _ _ _ _ _).le (rowCalls_mono
        (le_trans ‹_ ≤ (cfg.oracle cfg.nRounds).randomness› (oracle_randomness_le cfg _))
        (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by norm_num) (oracle_fold_le cfg _)))
        (of_decide_eq_true ‹decide ((cfg.oracle cfg.nRounds).logHeight ≤ 24) = true›))
    · exact (spends_readOpeningsP _ _ _ _ _).le (rowCalls_mono
        (le_trans ‹_ ≤ (cfg.oracle cfg.nRounds).randomness› (oracle_randomness_le cfg _))
        (show 5 * 1 ≤ 5 * 2 ^ maxFold cfg from Nat.mul_le_mul_left 5 Nat.one_le_two_pow)
        (of_decide_eq_true ‹decide ((cfg.oracle cfg.nRounds).logHeight ≤ 24) = true›))
    · exact spends_forIn_free _ _ _ fun _ _ => by costed; omega
    · -- the trees of masks
      have hI := ‹ZkInv cfg _ _›
      refine (spends_forIn_le _ (rowCalls cfg.maskQueries (5 * (1 + maxFold cfg)) 24)
        (fun _ => True) _ _ trivial fun x hx s _ => ?_).le
          (Nat.mul_le_mul_right _ (le_of_eq hI.1))
      exact (spends_bind ((spends_readOpeningsP _ _ _ _ _).le (rowCalls_mono
        ‹_ ≤ cfg.maskQueries› (Nat.mul_le_mul_left 5 (hI.2.1 x hx))
        (of_decide_eq_true ‹decide (cfg.maskLogDomain ≤ 24) = true›)))
        fun _ _ => spends_pure' _).le (Nat.add_zero _).le
    · have hI := ‹ZkInv cfg _ _›
      exact (spends_readOpeningsP _ _ _ _ _).le (rowCalls_mono ‹_ ≤ cfg.maskQueries›
        (Nat.mul_le_mul_left 5 hI.2.2.1)
        (of_decide_eq_true ‹decide (cfg.maskLogDomain ≤ 24) = true›))
    · exact spends_forIn_free _ _ _ fun _ _ => by costed; omega
  · have h1 := oracle_fold_le cfg 0
    have h2 := oracle_randomness_le cfg cfg.nRounds
    have h4 : (cfg.oracle cfg.nRounds).vars - (cfg.oracle cfg.nRounds).fold ≤ cfg.numVariables :=
      le_trans (Nat.sub_le _ _) (oracle_vars_le cfg _)
    have h3 : 2 ^ ((cfg.oracle cfg.nRounds).vars - (cfg.oracle cfg.nRounds).fold)
        ≤ 2 ^ cfg.numVariables := Nat.pow_le_pow_right (by norm_num) h4
    simp only [Nat.sub_zero, ← Nat.add_assoc, Nat.zero_add, Nat.add_zero]
    unfold zkWhirCalls maskCount
    omega

macro_rules
  | `(tactic| spends_atom) =>
    `(tactic| with_reducible exact spends_verifyZkWhirP _ _ _ _)

end ZkLeanVM.Fs
