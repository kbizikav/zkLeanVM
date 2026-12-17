module

public import ZkGuest.ClaimReduction

@[expose] public section

/-!
# Which challenge can hide a wrong bytecode claim?

A deterministic statement about the actual guest transcript. The sets
below are defined by the inputs and by the coefficients read before
each draw. A probability bound needs a separate model for those draws.
-/

namespace ZkGuest.ClaimReduction

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

def BadRound (g : List EF → EF) (rs : List (List EF × EF)) : Prop :=
  ∃ pre coeffs c post, rs = pre ++ (coeffs, c) :: post ∧
    let bad := sumcheckBad 2 g post.length (sumcheckPoint pre) coeffs
    c ∈ bad ∧ bad.card ≤ 2

private theorem avoids {m : Memory} {tp : F} {ys : List EF} {g : List EF → EF}
    (pre : List (List EF × EF)) (h : ¬ BadRound g (pre ++ roundPairs m tp ys)) :
    SumcheckAvoids 2 g (sumcheckPoint pre) (roundPairs m tp ys) := by
  induction ys generalizing tp pre with
  | nil => trivial
  | cons c ys ih =>
    rw [roundPairs] at h ⊢
    refine ⟨fun hc => h ⟨pre, _, _, _, rfl, hc, card_sumcheckBad_le _ _ _ ?_⟩, ?_⟩
    · simp [efs]
    · have ht := ih (tp := tp + 16) (pre ++ [(efs m tp 3, c)]) (by simpa using h)
      simpa [sumcheckPoint] using ht

def BadChallenge (m : Memory) (fs : F) (p : Program) (cs : List BClaim) (out : BClaim) : Prop :=
  let a := ef m (fs + 8)
  let pts := cs.map Prod.fst
  let bad := coeffsBad (cs.map Prod.snd) (pts.map (evalMultilinearByEvals (progTable p)))
  (a ∈ bad ∧ bad.card ≤ 3) ∨
    BadRound (fun y => claimsSummand a pts (progTable p) y.reverse)
      (roundPairs m (cell m (fs + 16)) out.1)

/-- Even for a fixed permutation, a false input and a true output force
a root at the batching draw or at one of the actual sumcheck draws. -/
theorem Computed.bad_of_false {m : Memory} {π : List F → List F} {p : Program}
    {n : ℕ} {iv : Start} {fs : F} {cs : List BClaim} {out : BClaim}
    (h : Computed m π n fs iv cs out) (ht : trueOf p out)
    (hw : ¬ ∀ c ∈ cs, trueOf p c) : BadChallenge m fs p cs out := by
  obtain ⟨hn, hc, hwidth, _, target, new, final, ch, hr, hfirst, hpoint, hlast⟩ := h
  let s : Reduction.Batch n := ⟨cs, iv.nonce, hc, hwidth⟩
  have ho : out.1.length = n := by simp [hpoint, efs]
  have wrong : Reduction.Wrong (progTable p) s := fun he => hw (s.true_of_values ho ht he)
  by_cases ha : ef m (fs + 8) ∈
      coeffsBad s.values (s.points.map (evalMultilinearByEvals (progTable p)))
  · exact .inl ⟨ha, card_coeffsBad_le (by simp [hc]) (by simp [hc])⟩
  refine .inr ?_
  by_contra no
  have hclaim := hr.claim
  rw [show (natToF n).val = n from Nat.mod_eq_of_lt hn, ← hpoint, hfirst, hlast] at hclaim
  have hlen := congrArg List.length (roundPairs_point m (cell m (fs + 16)) out.1)
  rw [List.length_map, ho] at hlen
  apply Reduction.final_ne (progTable p) s wrong ha hlen hclaim
  · exact avoids [] no
  · rw [roundPairs_point, claimsSummand, ht.2, mul_comm]
    rfl

end ZkGuest.ClaimReduction
