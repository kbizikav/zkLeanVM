module

public import ZkLeanVM.Whir.Sound
public import ZkLeanVM.Whir.Base
public import ZkLeanVM.Fs.Plain

@[expose] public section

/-!
# H1 from the configurations' parameters

`whirSound`: the assumption the soundness theorem makes of the opening that is not hidden
(`WhirSound`), from parameters for each configuration of the table (`Params`). The polynomials a
word is close to are those close to its tree at the first round's agreement; they are of the base
field (`base_of_close`). `ks_plain_params` is the soundness theorem with H1 so proved.
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Vm

variable {ε : ℚ}

theorem length_rhsVals (l : List SparseStatement) : (rhsVals l).length = valueCount l := by
  simp [rhsVals, valueCount, List.length_flatMap]

/-- A polynomial close to a committed word: to its tree, at the first round. -/
def Close0 (cfg : WhirConfig) (a : ℕ) (w : Word) (P : List EF) : Prop :=
  Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) a
    (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P

open Classical in
/-- The polynomials a word is close to, for a configuration of the table. -/
noncomputable def nearOf (whirConfigs : WhirConfigs)
    (p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → Params cfg ε) (cfg : WhirConfig)
    (w : Word) : List (List EF) :=
  if h : ∃ a b, whirConfigs a b = some cfg then
    (nearList (p cfg h) 0 (Nat.zero_le _) w).filter fun P => Close0 cfg ((p cfg h).a 0) w P
  else []

theorem close0_of_mem {whirConfigs : WhirConfigs}
    {p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → Params cfg ε} {cfg : WhirConfig} {w : Word}
    {P : List EF} (hP : P ∈ nearOf whirConfigs p cfg w) :
    ∃ h, Close0 cfg ((p cfg h).a 0) w P := by
  unfold nearOf at hP
  split at hP
  · next h => exact ⟨h, by simpa using (List.mem_filter.mp hP).2⟩
  · simp at hP

/-- **H1, from the configurations' parameters.** Each configuration of the table has parameters;
the first round's list is at most `L`, its tree has at most `2^24` leaves, its agreement is at
least the polynomials' size once folded, and the first round's list times the values, over the
field, is at most `κ`. -/
noncomputable def whirSound (whirConfigs : WhirConfigs)
    (p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → Params cfg ε) {κ : ℚ} {L : ℕ}
    (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hlh : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → lh cfg 0 ≤ 24)
    (ha : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    (hκ : ∀ cfg h, (((p cfg h).ℓ 0 * (cfg.commitmentOodSamples + maxValues - 1) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ κ) : WhirSound whirConfigs ε κ L where
  near := nearOf whirConfigs p
  near_length cfg w := by
    unfold nearOf
    split
    · next h => exact (List.length_filter_le _ _).trans ((length_nearList _ _ _ _).trans (hL cfg h))
    · simp
  near_base cfg w P hP := by
    obtain ⟨h, hc⟩ := close0_of_mem hP
    exact base_of_close (domPt_inj (hlh cfg h)) (ha cfg h) (fun _ _ => frob_ofBase _)
      (fun _ _ => tableOf_base _ _ _ _) hc
  near_size cfg w P hP := by
    obtain ⟨h, hc⟩ := close0_of_mem hP
    have := (p cfg h).fold_le 0 (Nat.zero_le _)
    rw [hc.1, nv_succ, nv_zero] at *
    congr 1
    omega
  opening a b cfg hcfg root oodPoints oodAnswers w statements K h v hpts _ hw hK1 hst hM hno := by
    have hex : ∃ a b, whirConfigs a b = some cfg := ⟨a, b, hcfg⟩
    refine le_trans (opening_sound (p cfg hex) K h v hpts hw hK1 hst
      ((length_rhsVals _).le.trans hM) fun P hP => hno P ?_) (hκ cfg hex)
    unfold nearOf
    split
    · exact List.mem_filter.mpr ⟨mem_nearList _ _ _ _ hP, by simpa using show Close0 _ _ _ _ from hP⟩
    · next hne => exact absurd hex hne

/-- **Knowledge soundness of a proof that is not masked, its opening not hidden, from the
configurations' parameters**: `ks_plain`, with the opening's soundness (H1) proved from each
configuration's parameters. -/
theorem ks_plain_params (hε0 : 0 ≤ ε) {κ : ℚ} (hκ0 : 0 ≤ κ) {L : ℕ} (whirConfigs : WhirConfigs)
    (p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → Params cfg ε)
    (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hlh : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → lh cfg 0 ≤ 24)
    (ha : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    (hκ : ∀ cfg h, (((p cfg h).ℓ 0 * (cfg.commitmentOodSamples + maxValues - 1) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ κ)
    (profile : Option Profile)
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
    KnowledgeSoundness whirConfigs profile (fsBound ε QV T)
      (logExtractor (plainCand (nearOf whirConfigs p))) :=
  ks_plain hε0 hκ0 whirConfigs (whirSound whirConfigs p hL hlh ha hκ) profile hzkP hzk hood
    hε₁ hε₂ hε₃ hε₄ hε₅ QV T hsize

end ZkLeanVM.Whir
