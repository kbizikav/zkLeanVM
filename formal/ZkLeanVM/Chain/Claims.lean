module

public import ZkLeanVM.Sumcheck

@[expose] public section

/-!
# Several claims of one polynomial, reduced to one

A proof of an execution leaves a claim of its program: the value, at a point, of the
multilinear polynomial of the bytecode. The programs of a chain of proofs
(`rec_aggregation/zkdsl_implem`: `reduce_bytecode_claims`) do not check such claims: they
reduce those of the proofs they read to one, which they pass on, and whoever checks the last
proof checks the last claim. The reduction: with the powers of a challenge `α`, a sumcheck of
`Σ_x (Σ_i α^i eq(p_i, x)) B(x) = Σ_i α^i v_i`, whose last claim divided by the weights' value
at the sumcheck's point `r` is the claimed value of `B` at `r`.

Here, the transcript apart: if one of the claims is wrong, the claim passed on is wrong, outside
fewer values of `α` than there are claims and two values of each of the sumcheck's challenges
(`claims_reduce`).
-/

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Verifier

/-- The weights of the claims' points, combined with the powers of `α`. -/
def claimsWeight (α : EF) (pts : List (List EF)) (y : List EF) : EF :=
  evalUnivariate (pts.map (eqPoly · y)) α

/-- The reduction's summand: the weights times the polynomial. -/
def claimsSummand (α : EF) (pts : List (List EF)) (B : List EF) (y : List EF) : EF :=
  claimsWeight α pts y * evalMultilinearByEvals B y

theorem degLE_claimsWeight (α : EF) : ∀ pts : List (List EF), DegLE 1 (claimsWeight α pts)
  | [] => (DegLE.const 0).mono (Nat.zero_le 1)
  | p :: pts => by
    have h := ((degLE_claimsWeight α pts).const_mul α).add (degLE_eqPoly p)
    refine fun pre suf => ?_
    obtain ⟨q, hq, he⟩ := h pre suf
    exact ⟨q, hq, fun c => by
      rw [he]
      change α * evalUnivariate _ α + _ = evalUnivariate _ α * α + _
      ring⟩

theorem degLE_claimsSummand (α : EF) (pts : List (List EF)) (B : List EF) :
    DegLE 2 (claimsSummand α pts B) :=
  (degLE_claimsWeight α pts).mul (degLE_evalML B)

/-- The summand's sum over the cube: the polynomial's values at the points, combined. -/
theorem cubeSum_claimsSummand (α : EF) (B : List EF) {m : ℕ} : ∀ pts : List (List EF),
    (∀ p ∈ pts, p.length = m) →
    cubeSum m (claimsSummand α pts B) = evalUnivariate (pts.map (evalMultilinearByEvals B)) α
  | [], _ => by
    have : claimsSummand α [] B = fun y => 0 * evalMultilinearByEvals B y := rfl
    rw [this, cubeSum_mul_left, zero_mul]
    rfl
  | p :: pts, h => by
    have e : claimsSummand α (p :: pts) B = fun y =>
        α * claimsSummand α pts B y + eqPoly p y * evalMultilinearByEvals B y := by
      funext y
      change (evalUnivariate _ α * α + _) * _ = _
      unfold claimsSummand claimsWeight
      ring
    rw [e, cubeSum_add, cubeSum_mul_left,
      cubeSum_claimsSummand α B pts fun q hq => h q (List.mem_cons_of_mem _ hq),
      ← h p List.mem_cons_self, ← evalML_eq_cubeSum, List.map_cons]
    change _ = evalUnivariate _ α * α + _
    ring

/-- **The claims' reduction.** If one of the values claimed of `B` at the points is wrong, then
outside fewer values of `α` than there are claims: when the sumcheck's tests pass and none of
its challenges is bad for its round, its last claim is not the weights' value times `B`'s at
the sumcheck's point. -/
theorem claims_reduce {m : ℕ} (B : List EF) {pts : List (List EF)} {vals : List EF}
    (hlen : vals.length = pts.length) (hpts : ∀ p ∈ pts, p.length = m)
    (hne : vals ≠ pts.map (evalMultilinearByEvals B)) :
    ∃ S : Finset EF, S.card ≤ vals.length - 1 ∧ ∀ α ∉ S, ∀ (rounds : List (List EF × EF))
      (final : EF), rounds.length = m → sumcheckClaim (evalUnivariate vals α) rounds = some final →
      SumcheckAvoids 2 (claimsSummand α pts B) [] rounds →
      final ≠ claimsWeight α pts (sumcheckPoint rounds)
        * evalMultilinearByEvals B (sumcheckPoint rounds) := by
  refine ⟨coeffsBad vals (pts.map (evalMultilinearByEvals B)),
    card_coeffsBad_le (by omega) (by rw [List.length_map]; omega), fun α hα rounds final hr hcl hav => ?_⟩
  have h := sumcheck_sound (degLE_claimsSummand α pts B) rounds [] (evalUnivariate vals α) final
    (by
      simp only [List.append_nil]
      rw [hr, cubeSum_claimsSummand α B pts hpts]
      exact evalUnivariate_ne (by rw [hlen, List.length_map]) hne hα) hcl hav
  rwa [List.append_nil] at h

/-- **The claim passed on is wrong**: a value that, times the weights' value at the sumcheck's
point, is the sumcheck's last claim, is not `B`'s value there. -/
theorem claims_reduce_out {m : ℕ} (B : List EF) {pts : List (List EF)} {vals : List EF}
    (hlen : vals.length = pts.length) (hpts : ∀ p ∈ pts, p.length = m)
    (hne : vals ≠ pts.map (evalMultilinearByEvals B)) :
    ∃ S : Finset EF, S.card ≤ vals.length - 1 ∧ ∀ α ∉ S, ∀ (rounds : List (List EF × EF))
      (final out : EF), rounds.length = m →
      sumcheckClaim (evalUnivariate vals α) rounds = some final →
      SumcheckAvoids 2 (claimsSummand α pts B) [] rounds →
      out * claimsWeight α pts (sumcheckPoint rounds) = final →
      out ≠ evalMultilinearByEvals B (sumcheckPoint rounds) := by
  obtain ⟨S, hS, h⟩ := claims_reduce B hlen hpts hne
  exact ⟨S, hS, fun α hα rounds final out hr hcl hav hdiv hout =>
    h α hα rounds final hr hcl hav (by rw [← hdiv, hout, mul_comm])⟩

end ZkLeanVM.Chain
