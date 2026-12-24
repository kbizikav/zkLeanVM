module

public import LeanVM.ZeroKnowledge.Coefficients
public import LeanVM.ZeroKnowledge.Start

@[expose] public section

/-!
# WHIR's last transmitted fields

The base-case calculation uses evaluation coordinates. The proof sends
univariate coefficients, followed by the code randomness, and ends with
a plain sumcheck on the revealed table against the public weights.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir LeanVM.Fs

variable {c : WhirConfig}

def coefficients (s : Base.Secret c) : List EF :=
  toCoefficients (Base.finalVars c) (List.ofFn s.1)

theorem coefficients_spec (s : Base.Secret c) :
    (coefficients s).length = 2 ^ Base.finalVars c ∧
      evalsOf (Base.finalVars c) (coefficients s) = List.ofFn s.1 :=
  toCoefficients_spec _ _ List.length_ofFn

def finalMessage (s : Base.Secret c) : List EF :=
  coefficients s ++ List.ofFn s.2.1

/-- The transmitted coefficients give exactly the opened symbols of the revealed code. -/
theorem eval_finalMessage (p : Positions c) (s : Base.Secret c)
    (j : Fin (Base.lastOracle c).randomness) :
    evalUnivariate (finalMessage s) (query p (Fin.last _) j) = Base.lastRows p s j := by
  obtain ⟨hl, he⟩ := coefficients_spec s
  rw [finalMessage, evalUnivariate_append, ← evalML_evalsOf_expand _ _ _ hl, he, hl, Base.eval_vec]
  rfl

/-- Information sent by the opening, grouped by source, with the final reveal in wire
coordinates and the last sumcheck's nonconstant coefficients. -/
structure Disclosure (c : WhirConfig) where
  pre : Prefix c
  masks : MaskRows c
  blindClaim : EF
  message : List EF
  reveals : Mask c → List EF
  fresh : Base.Last c
  blinds : MaskRows c
  finalRounds : Batch.Tails (Base.finalVars c) 2 EF

@[inline] def disclose (d : Draws c) (rho : OOD c) (start : Relation)
    (point : Vec (Base.finalVars c) EF) (v : View c) : Disclosure c :=
  let (pre, ms, blindClaim, s, fresh, blinds) := v
  let rel := relation d rho start pre
  ⟨pre, ms, blindClaim, finalMessage s,
   Base.reveal s, fresh, blinds,
   Batch.product (Base.finalVars c) rel (List.ofFn s.1) point⟩

/-- The last sumcheck really reduces the public inner product to the verifier's
point value, using the coefficients it receives. -/
theorem final_replay (d : Draws c) (rho : OOD c) {start : Relation}
    (hc : Fits c) (ha : AffineWeights c.numVariables start)
    (point : Vec (Base.finalVars c) EF)
    (v : View c) :
    let out := disclose d rho start point v
    let rel := relation d rho start out.pre
    let target := Batch.tableSum (Base.finalVars c) rel.terms rel.challenges (List.ofFn v.2.2.2.1.1)
    (Batch.replay target (Batch.rounds out.finalRounds point)).2 =
      evalMultilinearByCoeffs (out.message.take (2 ^ Base.finalVars c)) (List.ofFn point).reverse *
        tW rel.terms (rel.challenges ++ List.ofFn point) := by
  obtain ⟨pre, ms, bc, s, fresh, blinds⟩ := v
  let rel := relation d rho start pre
  have hw : AffineWeights (Base.finalVars c) rel := by
    have h := current_affine d rho pre hc ha (Fin.last _)
    rw [Fin.val_last, next_vars, current, List.take_of_length_le (by simp)] at h
    exact h
  have h := Batch.product_correct (rel := rel) (T := List.ofFn s.1) point le_rfl List.length_ofFn hw
  unfold Batch.Ordinary at h
  rw [bindAll_eq_singleton _ _ (by simp), Nat.sub_self, Batch.tableSum, Batch.tableSum,
    cubeSum, List.append_nil, mul_comm] at h
  dsimp only [disclose, finalMessage]
  obtain ⟨hl, he⟩ := coefficients_spec s
  rw [List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le,
    ← evalML_evalsOf _ _ _ List.length_ofFn, he]
  exact h

end LeanVM.ZeroKnowledge.Opening
