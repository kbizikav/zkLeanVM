module

public import ZkLeanVM.Extract.Direct
public import ZkLeanVM.Extract.Execution

@[expose] public section

/-!
# Straight-line knowledge soundness of a masked proof

The executable extractor reads only the program, public input, proof and prover log.
The opening theorem and the probability analysis use classical mathematics.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM.Fs ZkLeanVM.Whir

variable {rows : List ProfileRow} {ε : ℚ} {cw : ℕ}

def directMode := some directProfile
theorem direct_masked : directMode.any (·.zkPiop) = true := rfl

private noncomputable def sessions (hc : checkRows rows ε cw = true)
    (lo : eps 102 ≤ ε) : Family Session :=
  zkFamilyWith (ε := ε) (le_trans (by unfold eps; positivity) lo) (configTable rows) directMode
    (zkMiss (configTable rows) (openingSound hc).near) fun _ hs _ => by
      refine zk_root_with (le_trans (by unfold eps; positivity) lo) (by decide +kernel) _ (openingSound hc)
        directMode rfl hs.2 hs.1 ?_ ?_ ?_ ?_ ?_ (fun _ miss => miss)
      all_goals rw [card_EF]; exact le_trans (by decide +kernel) lo

variable (backend : Decoder.Backend)

set_option maxHeartbeats 1200000 in
/-- The verifier and the extractor select the same masked WHIR row. All probability is
over the random permutation and the prover's coins, without conditioning on acceptance. -/
theorem knowledge_soundness_of_rows (hc : checkRows rows ε cw = true) (lo : eps 102 ≤ ε)
    (hg : rows.all decoderChecks = true) :
    KnowledgeSoundness (configTable rows) directMode (knowledgeError ε cw) (extract backend rows) := by
  refine ks_of_run (configTable rows) directMode (sessions hc lo) (extract backend rows)
    (verifierCalls cw) (proofChunks cw) ?_ ?_
  · intro p x proof E₁ E _ run
    exact verifier_size (configTable rows) directMode cw (fun a b c hit =>
      (checkedRow hc c ⟨a, b, hit⟩).cost) run
  intro adversary p x b log E₁ E hadv hver wf missed good stable
  have prior := noFail_before _ hver good
  have saved : recorded log = E₁ := recorded_eq_edges adversary hadv rfl prior
  let _ := supportIn E
  have accepted := runs_mayIn _ hver (fun _ he => he)
  change MonadSupport.mayReturn (verifier oraclePermutation (configTable rows) directMode p x b) true at accepted
  obtain ⟨e, σ, σ', chain, sp, fresh, hat, off, ret⟩ :=
    verifier_zk_from_start (permIn_oracle E) direct_masked accepted
  have run : Ret (((sessions hc lo).prog (p.bytecode, x)).run oraclePermutation) σ true σ' := by
    change Ret (VP.run oraclePermutation (if SessionOk (p.bytecode, x) ∧ directMode.all (·.valid) = true
      then zkProg (configTable rows) directMode (p.bytecode, x) else .fail)) σ true σ'
    rw [ite_eq_left (sessionOk_of_accepts_zk direct_masked accepted)]
    exact ret
  refine accepts_of_run_on_tape good (permIn_oracle E) chain sp fresh hat ?_ run
  intro h tape roots
  rw [off] at tape
  refine ⟨p, wf, rfl, ?_⟩
  intro result cand valid
  have words : ∀ r w, Ev.commit r w ∈ h → w = wordIn (recorded log) r := by
    intro r w mem
    obtain ⟨eq, src⟩ := roots r w mem
    rw [eq, saved, stable r src]
  obtain ⟨mem, lim⟩ := candidate_of_events backend hc hg (saved.symm ▸ prior) tape words cand
  exact missed (extract_of_candidate backend wf mem lim valid)

/-- The full table includes all 14 permitted rows, from 16 through 29 variables. -/
theorem direct_knowledge_soundness : KnowledgeSoundness (configTable directRows) directMode
    (knowledgeError directRoundError directOpeningCalls) (extract backend directRows) :=
  knowledge_soundness_of_rows backend direct_rows_checked (by decide +kernel) direct_decoder_checked

private theorem overhead_mono {n N : ℕ} (hN : N < stateCount) (le : n ≤ N) (T : ℕ) :
    fsDelta ε n + moveDelta T n ≤ fsDelta ε N + moveDelta T N := by
  have lt : (N : ℚ) < stateCount := Nat.cast_lt.mpr hN
  have h : (n : ℚ) ≤ N := Nat.cast_le.mpr le
  have pos := sub_pos.mpr lt
  have sub := sub_le_sub_left h (stateCount : ℚ)
  have fi := failI_mono hN le
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl (failF_mono hN le)) fi)
    (Fs.div_mono h (by positivity) pos sub))
    (add_le_add (Fs.div_mono le_rfl (by positivity) pos sub) fi)

/-- Include verifier overhead even when the adversary makes no permutation queries. -/
theorem error_with_verifier {Q : ℕ} (hi : Q ≤ 2^100) :
    knowledgeError directRoundError directOpeningCalls Q ≤
      ((Q + verifierCalls directOpeningCalls : ℕ) : ℚ) * ((991 / 1000) / 2 ^ 100) := by
  let n := Q + verifierCalls directOpeningCalls
  let N := 2^100 + verifierCalls directOpeningCalls
  have le : n ≤ N := Nat.add_le_add_right hi _
  have good : N < stateCount := by unfold N; decide +kernel
  have cost : fsDelta directRoundError n + moveDelta (proofChunks directOpeningCalls) n ≤
      (991 / 1000) / 2 ^ 100 :=
    le_trans (overhead_mono good le _) (by unfold N; decide +kernel)
  rw [knowledgeError, fsBound, ite_eq_left (lt_of_le_of_lt le good)]
  exact mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)

/-- Above this budget the advertised per-query bound absorbs all verifier calls. -/
theorem error_lt_per_query {Q : ℕ} (lo : 2^30 ≤ Q) (hi : Q ≤ 2^100) :
    knowledgeError directRoundError directOpeningCalls Q < (Q : ℚ) / 2 ^ 100 := by
  let n := Q + verifierCalls directOpeningCalls
  have q : 991 * n < 1000 * Q := by
    have slack : 991 * verifierCalls directOpeningCalls < 9 * 2^30 := by decide +kernel
    unfold n
    omega
  have q' : 991 * (n : ℚ) < 1000 * Q := by exact_mod_cast q
  refine lt_of_le_of_lt (error_with_verifier hi) ?_
  change (n : ℚ) * _ < _
  linarith only [q']

theorem failure_at_2_pow_40 (A : RandomPermutationAdversary)
    (cost : A.QueryCostAtMost permutationCallCost (2^40)) :
    Pr (Rpm.run (knowledgeSoundnessExperiment (configTable directRows) directMode A))
      (BreaksKnowledgeSoundness (extract backend directRows)) < 1 / 2 ^ 60 :=
  lt_of_le_of_lt (direct_knowledge_soundness backend A _ cost) (by decide +kernel)

end ZkLeanVM.Extract
