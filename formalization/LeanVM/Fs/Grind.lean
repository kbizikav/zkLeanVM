module

public import LeanVM.Fs.Rounds

@[expose] public section

/-!
# A proof of work before a challenge

A proof of work is a message of the prover, a nonce, then a look at the sponge: the verifier goes
on if the low bits of the first element are zero, and permutes before it draws anything. The
group after the nonce escapes with what the rest does, times the fraction of the elements that
pass (`powFrac`, `E_checkPow`): the work pays for the challenges drawn after it. The sumcheck
with a proof of work before each challenge, round by round (`E_verifySumcheckPow`): each group
escapes with the fraction of the challenges that break the invariant, times that of the work.
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Verifier

variable {α β γ : Type} {ε : ℚ}

/-- **The fraction of the field's elements whose `bits` low bits are zero**: what a proof of work
passes with. -/
noncomputable def powFrac (bits : ℕ) : ℚ :=
  ((Finset.univ.filter fun x : F => x.val % 2 ^ bits = 0).card : ℚ) / (Fintype.card F : ℚ)

theorem powFrac_zero : powFrac 0 = 1 := by
  unfold powFrac
  simp only [pow_zero, Nat.mod_one, Finset.filter_true, Finset.card_univ]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem powFrac_nonneg (bits : ℕ) : 0 ≤ powFrac bits :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem powFrac_le_one (bits : ℕ) : powFrac bits ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

/-- The mean over a rate of what its first element gives is the mean over the field. -/
theorem avg_first (g : F → ℚ) : avg (fun r : Rate => g (r 0)) = avg g := by
  have h := avg_equiv (Fin.consEquiv (n := 7) fun _ => F) fun r : Rate => g (r 0)
  rw [avg_prod] at h
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, avg_const] at h
  exact h.symm

/-- The mean of what passes a proof of work. -/
theorem avg_pow (bits : ℕ) (c : ℚ) :
    avg (fun r : Rate => if (r 0).val % 2 ^ bits = 0 then c else 0) = powFrac bits * c := by
  rw [avg_first fun x : F => if x.val % 2 ^ bits = 0 then c else 0]
  unfold avg powFrac
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  ring

/-- **A proof of work**: the nonce is a message, and the group after it escapes with the fraction
of the sponges that pass, times what the rest does after the permutation. -/
theorem E_checkPow {bits : ℕ} (hb : bits ≠ 0) {K : Unit → List Ev → View → ℚ} {c : ℚ}
    (hcε : powFrac bits * c ≤ ε) (h : List Ev) (v : View)
    (hK : ∀ h', h <+: h' → avg (fun r : Rate => K () h' (View.permuted (List.ofFn r))) ≤ c) :
    E ε (checkPowGrindingP bits) K h v = 0 := by
  unfold checkPowGrindingP
  rw [ite_eq_right hb, E_seq]
  refine E_readPaddedP (by decide) fun values _ => ?_
  refine le_trans (avg_mono fun r => ?_) (le_trans (avg_pow bits c).le hcε)
  simp only [E_seq, E_peekP, E_requireP, E_duplexP]
  have h0 : (View.permuted (List.ofFn r)).rate.getD 0 0 = r 0 := rfl
  rw [h0]
  by_cases hp : (r 0).val % 2 ^ bits = 0
  · rw [ite_eq_left hp, ite_eq_left (by simpa using hp)]
    exact hK _ ((List.prefix_append h _).trans (prefix_look _ _))
  · rw [ite_eq_right hp, ite_eq_right (by simpa using hp)]

/-! ## Sumcheck, with a proof of work before each challenge -/

/-- A round of the verifier's sumcheck, on the running claim and point. -/
def sumcheckStepPow (d bits : ℕ) (s : EF × List EF) : VP (ForInStep (EF × List EF)) := do
  let coeffs ← nextEFsP (d + 1)
  requireP (coeffs.headD 0 + sum coeffs == s.1)
  checkPowGrindingP bits
  let challenge ← sampleEFP
  pure (ForInStep.yield (evalUnivariate coeffs challenge, s.2 ++ [challenge]))

/-- The verifier's sumcheck is its rounds. -/
theorem verifySumcheckP_eq_pow (target : EF) (n d bits : ℕ) :
    verifySumcheckP target n d bits =
      (forIn (List.range' 0 n) (target, ([] : List EF)) fun _ s => sumcheckStepPow d bits s) >>=
        fun s => pure (s.2, s.1) := by
  unfold verifySumcheckP
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- **Sumcheck with proofs of work, round by round**: as `E_sumcheckRounds`, each round's group
escaping with the fraction of the challenges that break the invariant, times the fraction of the
sponges that pass the work. -/
theorem E_sumcheckRoundsPow (A : List (List EF × EF) → Prop) (b : ℕ) {d bits : ℕ} (hb : bits ≠ 0)
    (target₀ : EF) {κ : ℚ} (hκ : 0 ≤ κ)
    (hε : powFrac bits * (κ + (b : ℚ) / (Fintype.card EF : ℚ)) ≤ ε)
    (hstep : ∀ pre coeffs, A pre → coeffs.length = d + 1 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A (pre ++ [(coeffs, c)]))
    {K : EF × List EF → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1) (l : List ℕ) :
    ∀ (pre : List (List EF × EF)) (claim : EF) (h : List Ev) (v : View), A pre →
      sumcheckClaim target₀ pre = some claim → (∀ x ∈ pre, x.1.length = d + 1) →
      (∀ rounds value h' v', h <+: h' → A rounds → sumcheckClaim target₀ rounds = some value →
        rounds.length = pre.length + l.length → (∀ x ∈ rounds, x.1.length = d + 1) →
        K (value, rounds.map (·.2)) h' v' ≤ κ) →
      E ε (forIn l (claim, pre.map (·.2)) fun _ s => sumcheckStepPow d bits s) K h v ≤ κ := by
  have hε0 : 0 ≤ ε := le_trans (mul_nonneg (powFrac_nonneg bits)
    (add_nonneg hκ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) hε
  induction l with
  | nil =>
    intro pre claim h v hA hpre hlen hK
    rw [E_forIn_nil]
    exact hK pre claim h v (List.prefix_refl _) hA hpre (by simp) hlen
  | cons a l ih =>
    intro pre claim h v hA hpre hlen hK
    rw [E_forIn_cons, sumcheckStepPow, E_seq, E_nextEFsP (Nat.succ_pos d)]
    · exact hκ
    intro values hvl
    have hclen : (embedEF values).length = d + 1 := by rw [length_embedEF, hvl]; omega
    generalize embedEF values = coeffs at hclen ⊢
    obtain ⟨S, hS, hSA⟩ := hstep pre coeffs hA hclen
    refine le_trans (avg_le fun r => le_of_eq ?_) hε0
    simp only [E_seq, E_requireP]
    split
    swap
    · rfl
    next hcheck =>
    have hc : coeffs.headD 0 + Verifier.sum coeffs = claim := beq_iff_eq.mp hcheck
    refine E_checkPow hb hε _ _ fun h₁ hp₁ => ?_
    refine le_trans (avg_le_of_efOf S hκ (fun r => E_le_one _ (loopK_le_one hK1) _ _)
      fun r' hr' => ?_) (add_le_add le_rfl
        (div_le_div_of_nonneg_right (by exact_mod_cast hS) (Nat.cast_nonneg _)))
    rw [show View.permuted (List.ofFn r') = ⟨List.ofFn r', false, true⟩ from rfl, E_sampleEFP,
      E_pure]
    have hmap : pre.map (·.2) ++ [efOf r'] = (pre ++ [(coeffs, efOf r')]).map (·.2) := by simp
    show E ε (forIn l (evalUnivariate coeffs (efOf r'), pre.map (·.2) ++ [efOf r']) _) K _ _ ≤ κ
    rw [hmap]
    exact ih (pre ++ [(coeffs, efOf r')]) (evalUnivariate coeffs (efOf r')) _
      ⟨List.ofFn r', true, false⟩ (hSA _ hr')
      (by
        rw [sumcheckClaim_append, hpre]
        show sumcheckClaim claim [(coeffs, efOf r')] = _
        rw [sumcheckClaim, ite_eq_left hc]
        rfl)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hlen x hx
        · rw [List.mem_singleton.mp hx]; exact hclen)
      fun rounds value h' v' hp hA' hc' hl' hr' =>
        hK rounds value h' v' ((List.prefix_append h _).trans ((hp₁.trans (prefix_look _ _)).trans hp))
          hA' hc' (by
            simp only [List.length_append, List.length_cons, List.length_nil] at hl' ⊢
            omega) hr'

/-- **The verifier's sumcheck, with a proof of work of any size before each challenge, round by
round.** -/
theorem E_verifySumcheckPow (A : List (List EF × EF) → Prop) (b : ℕ) {d : ℕ} (bits : ℕ)
    (target : EF) {κ : ℚ} (hκ : 0 ≤ κ)
    (hε : powFrac bits * (κ + (b : ℚ) / (Fintype.card EF : ℚ)) ≤ ε)
    (hstep : ∀ pre coeffs, A pre → coeffs.length = d + 1 →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A (pre ++ [(coeffs, c)]))
    {K : List EF × EF → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (n : ℕ) (h : List Ev) (v : View) (hA : A [])
    (hK : ∀ rounds value h' v', h <+: h' → A rounds → sumcheckClaim target rounds = some value →
      rounds.length = n → (∀ x ∈ rounds, x.1.length = d + 1) →
      K (rounds.map (·.2), value) h' v' ≤ κ) :
    E ε (verifySumcheckP target n d bits) K h v ≤ κ := by
  by_cases hb : bits = 0
  · subst hb
    rw [powFrac_zero, one_mul] at hε
    exact E_verifySumcheckP A b target hκ hε hstep hK1 n h v hA hK
  rw [verifySumcheckP_eq_pow, E_seq]
  simp only [E_pure]
  exact E_sumcheckRoundsPow A b hb target hκ hε hstep
    (fun _ _ _ => hK1 _ _ _) _ [] target h v hA rfl
    (by simp) fun rounds value h' v' hp hA' hc hl hr =>
      hK rounds value h' v' hp hA' hc (by simpa using hl) hr

end LeanVM.Fs
