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

variable {rows : List Row} {ε : ℚ} {cw : ℕ}

def zkProfile := some directProfile
theorem zk_active : zkProfile.any (·.zkPiop) = true := rfl

private noncomputable def sessions (hc : checkedHidden rows ε cw = true)
    (lo : eps 102 ≤ ε) : Family Session :=
  zkFamilyWith (ε := ε) (le_trans (by unfold eps; positivity) lo) (lookup rows) zkProfile
    (zkMiss (lookup rows) (hiddenOpening hc).near) fun _ hs _ => by
      refine zk_root_with (le_trans (by unfold eps; positivity) lo) (by decide +kernel) _ (hiddenOpening hc)
        zkProfile rfl hs.2 hs.1 ?_ ?_ ?_ ?_ ?_ (fun _ miss => miss)
      all_goals rw [card_EF]; exact le_trans (by decide +kernel) lo

variable (backend : Decoder.Backend)

set_option maxHeartbeats 1200000 in
/-- The verifier and the extractor select the same masked WHIR row. All probability is
over the random permutation and the prover's coins, without conditioning on acceptance. -/
theorem knowledge (hc : checkedHidden rows ε cw = true) (lo : eps 102 ≤ ε)
    (hg : rows.all okGs = true) :
    KnowledgeSoundness (lookup rows) zkProfile (bound ε cw) (extract backend rows) := by
  refine ks_of_run (lookup rows) zkProfile (sessions hc lo) (extract backend rows)
    (verifierCalls cw) (proofChunks cw) ?_ ?_
  · intro p x proof E₁ E _ run
    exact verifier_size (lookup rows) zkProfile cw (fun a b c hit =>
      (initial_spec (hiddenFrom hc c ⟨a, b, hit⟩).initial).2.2.2.2.2) run
  intro adversary p x b log E₁ E hadv hver wf missed good stable
  have prior := before _ hver good
  have saved : recorded log = E₁ := exact_log adversary hadv rfl prior
  let _ := supportIn E
  have accepted := runs_mayIn _ hver (fun _ he => he)
  change MonadSupport.mayReturn (verifier oraclePermutation (lookup rows) zkProfile p x b) true at accepted
  obtain ⟨e, σ, σ', chain, sp, fresh, hat, off, ret⟩ :=
    verifier_zk_from_start (permIn_oracle E) zk_active accepted
  have run : Ret (((sessions hc lo).prog (p.bytecode, x)).run oraclePermutation) σ true σ' := by
    change Ret (VP.run oraclePermutation (if SessionOk (p.bytecode, x) ∧ zkProfile.all (·.valid) = true
      then zkProg (lookup rows) zkProfile (p.bytecode, x) else .fail)) σ true σ'
    rw [ite_eq_left (sessionOk_of_accepts_zk zk_active accepted)]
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
  obtain ⟨mem, lim⟩ := includes backend hc hg (saved.symm ▸ prior) tape words cand
  exact missed (finds backend wf mem lim valid)

/-- The full table includes all 14 permitted rows, from 16 through 29 variables. -/
theorem direct : KnowledgeSoundness (lookup directRows) zkProfile
    (bound directError directCalls) (extract backend directRows) :=
  knowledge backend direct_ok (by decide +kernel) direct_gs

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
theorem error_calls {Q : ℕ} (hi : Q ≤ 2^100) :
    bound directError directCalls Q ≤
      ((Q + verifierCalls directCalls : ℕ) : ℚ) * ((991 / 1000) / 2 ^ 100) := by
  let n := Q + verifierCalls directCalls
  let N := 2^100 + verifierCalls directCalls
  have le : n ≤ N := Nat.add_le_add_right hi _
  have good : N < stateCount := by unfold N; decide +kernel
  have cost : fsDelta directError n + moveDelta (proofChunks directCalls) n ≤
      (991 / 1000) / 2 ^ 100 :=
    le_trans (overhead_mono good le _) (by unfold N; decide +kernel)
  rw [bound, fsBound, ite_eq_left (lt_of_le_of_lt le good)]
  exact mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)

/-- Above this budget the advertised per-query bound absorbs all verifier calls. -/
theorem error_budget {Q : ℕ} (lo : 2^30 ≤ Q) (hi : Q ≤ 2^100) :
    bound directError directCalls Q < (Q : ℚ) / 2 ^ 100 := by
  let n := Q + verifierCalls directCalls
  have q : 991 * n < 1000 * Q := by
    have room : 991 * verifierCalls directCalls < 9 * 2^30 := by decide +kernel
    unfold n
    omega
  have q' : 991 * (n : ℚ) < 1000 * Q := by exact_mod_cast q
  refine lt_of_le_of_lt (error_calls hi) ?_
  change (n : ℚ) * _ < _
  linarith only [q']

theorem at_40 (A : RandomPermutationAdversary)
    (cost : A.QueryCostAtMost permutationCallCost (2^40)) :
    Pr (Rpm.run (knowledgeSoundnessExperiment (lookup directRows) zkProfile A))
      (BreaksKnowledgeSoundness (extract backend directRows)) < 1 / 2 ^ 60 :=
  lt_of_le_of_lt (direct backend A _ cost) (by decide +kernel)

end ZkLeanVM.Extract
