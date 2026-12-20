module

public import LeanVM.Poly

@[expose] public section

/-!
# Sumcheck

The sumcheck verifier (`verifySumcheck`, `LeanVMStatement/Verifier/Whir.lean`) reads, each round, the
coefficients of a polynomial, tests that its values at 0 and 1 add up to the running claim, draws
a challenge and takes the polynomial's value there as the next claim. The coordinates of the
summand are bound last to first: after the challenges `c₁, …, cⱼ` the summand's last coordinates
are `cⱼ, …, c₁` (`suffix`).

Here, for a summand `g` of degree at most `d` in each coordinate:

* `sumcheckBad`: given what was read and drawn before a challenge, the challenges at which a
  wrong round polynomial takes the right value. At most `d` (`card_sumcheckBad_le`).
* `sumcheck_round`: a wrong claim stays wrong after a round, unless the challenge is one of
  those.
* `sumcheck_sound`: a wrong claim of the sum yields, after all the rounds, a wrong claim of the
  summand's value at the challenges, unless some challenge was one of those.

The statements are about the checks alone (`sumcheckClaim`), on any polynomials and challenges:
the prover's polynomials may depend on the earlier challenges, and each set of bad challenges
depends only on what precedes the challenge.
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier Polynomial

/-- The round polynomial of `g` with the coordinates `suffix` bound and `k` coordinates left to
sum over: a polynomial of degree at most `d` whose value at `c` is the sum of `g` over the cube
with the next coordinate bound to `c` (0 if `g` has none). -/
noncomputable def roundPoly (d : ℕ) (g : List EF → EF) (k : ℕ) (suffix : List EF) : EF[X] :=
  open Classical in
  if h : ∃ G : EF[X], G.natDegree ≤ d ∧ ∀ c, G.eval c = cubeSum k fun y => g (y ++ c :: suffix)
  then h.choose else 0

theorem natDegree_roundPoly_le (d : ℕ) (g : List EF → EF) (k : ℕ) (suffix : List EF) :
    (roundPoly d g k suffix).natDegree ≤ d := by
  unfold roundPoly
  split
  · next h => exact h.choose_spec.1
  · simp

theorem eval_roundPoly {d : ℕ} {g : List EF → EF} (hg : DegLE d g) (k : ℕ) (suffix : List EF)
    (c : EF) : (roundPoly d g k suffix).eval c = cubeSum k fun y => g (y ++ c :: suffix) := by
  unfold roundPoly
  split
  · next h => exact h.choose_spec.2 c
  · next h => exact absurd (exists_roundPoly hg k suffix) h

/-- The round polynomial's values at 0 and 1 add up to the sum with one more coordinate. -/
theorem roundPoly_zero_add_one {d : ℕ} {g : List EF → EF} (hg : DegLE d g) (k : ℕ)
    (suffix : List EF) :
    (roundPoly d g k suffix).eval 0 + (roundPoly d g k suffix).eval 1
      = cubeSum (k + 1) fun y => g (y ++ suffix) := by
  rw [eval_roundPoly hg, eval_roundPoly hg, cubeSum_snoc, ← cubeSum_add]
  simp

/-- **The bad challenges of a round**: those at which the polynomial read, if it is not the round
polynomial, takes the round polynomial's value. -/
noncomputable def sumcheckBad (d : ℕ) (g : List EF → EF) (k : ℕ) (suffix coeffs : List EF) :
    Finset EF :=
  (ofCoeffs coeffs - roundPoly d g k suffix).roots.toFinset

/-- A round has at most `d` bad challenges. -/
theorem card_sumcheckBad_le {d : ℕ} (g : List EF → EF) (k : ℕ) (suffix : List EF)
    {coeffs : List EF} (hlen : coeffs.length ≤ d + 1) :
    (sumcheckBad d g k suffix coeffs).card ≤ d :=
  (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <| by
    simpa using
      natDegree_sub_le_of_le (natDegree_ofCoeffs_le hlen) (natDegree_roundPoly_le d g k suffix)

/-- **One round.** If the claim is not the sum of `g` over the `k + 1` coordinates left, and the
polynomial read passes the test, then its value at the challenge is not the sum over the `k`
coordinates left after it, unless the challenge is bad. -/
theorem sumcheck_round {d : ℕ} {g : List EF → EF} (hg : DegLE d g) {k : ℕ}
    {suffix coeffs : List EF} {target : EF}
    (hcheck : coeffs.headD 0 + Verifier.sum coeffs = target)
    (hne : target ≠ cubeSum (k + 1) fun y => g (y ++ suffix))
    {c : EF} (hc : c ∉ sumcheckBad d g k suffix coeffs) :
    evalUnivariate coeffs c ≠ cubeSum k fun y => g (y ++ c :: suffix) := by
  have hpoly : ofCoeffs coeffs - roundPoly d g k suffix ≠ 0 := by
    intro h
    apply hne
    rw [← hcheck, head_add_sum, sub_eq_zero.mp h, roundPoly_zero_add_one hg]
  intro heq
  apply hc
  rw [sumcheckBad, Multiset.mem_toFinset, mem_roots hpoly, IsRoot, eval_sub, eval_ofCoeffs,
    eval_roundPoly hg, heq, sub_self]

/-- **The sumcheck verifier's checks**, on the polynomials read and the challenges drawn, in
order: the last claim, or none if a test fails. -/
def sumcheckClaim (target : EF) : List (List EF × EF) → Option EF
  | [] => some target
  | (coeffs, c) :: rest =>
    if coeffs.headD 0 + Verifier.sum coeffs = target then
      sumcheckClaim (evalUnivariate coeffs c) rest
    else none

/-- The point a sumcheck's challenges bind the summand's coordinates to: the last challenge
first. -/
def sumcheckPoint (rounds : List (List EF × EF)) : List EF := (rounds.map (·.2)).reverse

/-- No challenge is bad for its round. -/
def SumcheckAvoids (d : ℕ) (g : List EF → EF) : (suffix : List EF) → List (List EF × EF) → Prop
  | _, [] => True
  | suffix, (coeffs, c) :: rest =>
    c ∉ sumcheckBad d g rest.length suffix coeffs ∧ SumcheckAvoids d g (c :: suffix) rest

/-- **Sumcheck is sound.** If the claim is not the sum of `g` over the coordinates the rounds
bind, the tests pass and no challenge is bad for its round, then the last claim is not the value
of `g` at the challenges. -/
theorem sumcheck_sound {d : ℕ} {g : List EF → EF} (hg : DegLE d g) :
    ∀ (rounds : List (List EF × EF)) (suffix : List EF) (target value : EF),
      target ≠ cubeSum rounds.length (fun y => g (y ++ suffix)) →
      sumcheckClaim target rounds = some value →
      SumcheckAvoids d g suffix rounds →
      value ≠ g (sumcheckPoint rounds ++ suffix)
  | [], suffix, target, value, hne, hclaim, _ => by
    simp only [sumcheckClaim, Option.some.injEq] at hclaim
    subst hclaim
    simpa [sumcheckPoint, cubeSum] using hne
  | (coeffs, c) :: rest, suffix, target, value, hne, hclaim, hav => by
    simp only [sumcheckClaim] at hclaim
    split at hclaim
    · next hcheck =>
      have hround := sumcheck_round hg hcheck hne hav.1
      have := sumcheck_sound hg rest (c :: suffix) _ value hround hclaim hav.2
      simpa [sumcheckPoint] using this
    · simp at hclaim

end LeanVM
