module

public import ZkGuest.ReaderAirParts

@[expose] public section

/-! The three evaluations combine to the final value required by the AIR sumcheck. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

theorem coefficients (p1 : Rec1.Post Poseidon.permute m fp)
    (p2 : Rec2.Post Poseidon.permute m fp) (p3 : Rec3.Post Poseidon.permute m fp)
    (p6 : Rec6.Post Poseidon.permute m fp)
    (p14 : Rec14.Post Poseidon.permute m fp) (p15 : Rec15.Post Poseidon.permute m fp) :
    let weight := coefficient (busClaims m fp).2.1 (airPoint m fp)
    weight 18 = fieldAt m fp 4738 * fieldAt m fp 4735 ∧
    weight 17 = fieldAt m fp 4766 * fieldAt m fp 4763 ∧
    weight 14 = fieldAt m fp 4793 * fieldAt m fp 4790 := by
  obtain ⟨ex₁, ex₂, _, ex, eout, eloc, eptr, _, eprod, ep, _⟩ := afterFacts p14 107
  obtain ⟨ext₁, ext₂, _, ext, xout, xloc, xptr, _, xprod, xp, _⟩ := afterFacts p15 14
  obtain ⟨perm₁, perm₂, _, perm, pout, ploc, pptr, _, pprod, pp, _⟩ := afterFacts p15 83
  rw [eout, ex₁, ex₂, (afterFacts p2 31).1, (afterFacts p2 23).1] at ex
  rw [xout, ext₁, ext₂, (afterFacts p3 59).1, (afterFacts p1 101).1] at ext
  rw [pout, perm₁, perm₂, (afterFacts p6 136).1, (afterFacts p6 135).1] at perm
  rw [ep, eptr, eloc] at eprod
  rw [xp, xptr, xloc] at xprod
  rw [pp, pptr, ploc] at pprod
  have coeff := fun h => coefficient_eq (m := m) (cell m (fp + 73)) (cell m (fp + 4727)) 23 18 h
  exact ⟨(coeff 18 (by decide) (by decide)).trans (congrArg₂ (· * ·) eprod.symm ex.symm),
    (coeff 17 (by decide) (by decide)).trans (congrArg₂ (· * ·) xprod.symm ext.symm),
    (coeff 14 (by decide) (by decide)).trans (congrArg₂ (· * ·) pprod.symm perm.symm)⟩

set_option maxRecDepth 4500 in
theorem air_final (w : Weights m fp) (zero : ef m 8 = 0) (p1 : Rec1.Post Poseidon.permute m fp)
    (p2 : Rec2.Post Poseidon.permute m fp) (p3 : Rec3.Post Poseidon.permute m fp)
    (p6 : Rec6.Post Poseidon.permute m fp)
    (p14 : Rec14.Post Poseidon.permute m fp) (p15 : Rec15.Post Poseidon.permute m fp) :
    airFinalValue liftTables (columnsAt m fp).gkrPoint (airPoint m fp)
      (evalEq (betaAt m false fp)) (powers (alpha m fp) 145) (airValues m fp) =
        fieldAt m fp 4728 := by
  obtain ⟨tx, ty, tz⟩ := evaluations w p14 p15
  obtain ⟨cx, cy, cz⟩ := coefficients p1 p2 p3 p6 p14 p15
  obtain ⟨ax, termX, bx, weightedX, accX, _⟩ := afterFacts p14 117
  obtain ⟨ay, termY, weightedY, accY, _⟩ := afterFacts p15 24
  obtain ⟨az, termZ, weightedZ, out, accZ, _⟩ := afterFacts p15 93
  have final := (afterFacts p15 208).1
  rw [w.one, mul_one, out, accZ, accY, accX, ← (afterFacts p1 6).1, zero,
    bx, weightedX, ax, termX, weightedY, ay, termY, weightedZ, az, termZ] at final
  have point : (columnsAt m fp).gkrPoint = (busClaims m fp).2.1 := rfl
  rw [liftTables, final_unroll, point, tx, ty, tz, cx, cy, cz, mul_assoc, mul_assoc, mul_assoc]
  exact final.symm

end ZkGuest.Reader
