module

public import ZkGuest.ReaderMaskedAirSum

@[expose] public section

/-! The line evaluates 22 execution, 42 extension and 110 permutation columns. LogUp and AIR draw points of different lengths. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def lineValues (m : Memory) (fp : F) := efs m (cell m (fp + 15912)) 174

def airCheck (m : Memory) (fp : F) :=
  airFinalValue stepTables (point m fp) (scPoint m fp) (evalEq (betaAt m true fp)) (weights m fp)

theorem evaluations (b : Blocks m fp) (init : MaskedAir.Initial.Post Poseidon.permute m fp)
    (h : MaskedAir.Line.Post Poseidon.permute m fp) :
    let ps := weights m fp
    let vs := lineValues m fp
    let beta := evalEq (betaAt m true fp)
    constraintsAt executionTable beta ((ps.drop 0).take 14) ((vs.drop 0).take 22) =
      fieldAt m fp 15914 ∧
    constraintsAt extensionTable beta ((ps.drop 14).take 35) ((vs.drop 22).take 42) =
      fieldAt m fp 15939 ∧
    constraintsAt poseidonTable beta ((ps.drop 49).take 96) ((vs.drop 64).take 110) =
      fieldAt m fp 15963 := by
  obtain ⟨ax, bx, cx, dx, sx, ox, _⟩ := afterFacts h 17
  obtain ⟨ay, bys, cy, dy, sy, oy, _⟩ := afterFacts h 39
  obtain ⟨az, bz, cz, dz, sz, oz, _⟩ := afterFacts h 60
  rw [(afterFacts init 23).1] at cy
  rw [(afterFacts init 41).1] at cz
  rw [(afterFacts h 38).1] at bys
  rw [(afterFacts h 59).1] at bz
  dsimp only [lineValues]
  rw [← powers_at init, efs_slice _ 0 14 (by decide), efs_slice _ 14 35 (by decide),
    efs_slice _ 49 96 (by decide), efs_slice _ 0 22 (by decide), efs_slice _ 22 42 (by decide),
    efs_slice _ 64 110 (by decide), Nat.mul_zero, natToF_zero, add_zero, add_zero]
  exact ⟨(evaluate_at 0 (by decide) b.memory.beta ax bx cx dx sx ox).symm,
    (evaluate_at 1 (by decide) b.memory.beta ay bys cy dy sy oy).symm,
    (evaluate_at 2 (by decide) b.memory.beta az bz cz dz sz oz).symm⟩

theorem coefficients (dir : Directories m fp) (h : MaskedAir.Line.Post Poseidon.permute m fp) :
    let weight := Reader.coefficient (point m fp) (scPoint m fp)
    weight 19 = fieldAt m fp 15919 * fieldAt m fp 15916 ∧
    weight 18 = fieldAt m fp 15944 * fieldAt m fp 15941 ∧
    weight 15 = fieldAt m fp 15968 * fieldAt m fp 15965 := by
  obtain ⟨ex₁, ex₂, _, ex, eout, eloc, eptr, _, eprod, ep, _⟩ := afterFacts h 23
  obtain ⟨ext₁, ext₂, _, ext, xout, xloc, xptr, _, xprod, xp, _⟩ := afterFacts h 45
  obtain ⟨perm₁, perm₂, _, perm, pout, ploc, pptr, _, pprod, pp, _⟩ := afterFacts h 66
  have e : cell m (fp + 9855) = cell m (fp + 9542) + 25 := dir.1.2.2.2.2
  have x : cell m (fp + 9856) = cell m (fp + 9542) + 30 := dir.2.1.2.2.2.2
  have p : cell m (fp + 9857) = cell m (fp + 9542) + 45 := dir.2.2.2.2.2.2
  rw [eout, ex₁, ex₂, e] at ex
  rw [xout, ext₁, ext₂, x] at ext
  rw [pout, perm₁, perm₂, p] at perm
  rw [ep, eptr, eloc] at eprod
  rw [xp, xptr, xloc] at xprod
  rw [pp, pptr, ploc] at pprod
  have coeff := Reader.coefficient_eq (m := m) (cell m (fp + 9542)) (cell m (fp + 15803)) 24 19
  exact ⟨(coeff 19 (by decide) (by decide)).trans (congrArg₂ (· * ·) eprod.symm ex.symm),
    (coeff 18 (by decide) (by decide)).trans (congrArg₂ (· * ·) xprod.symm ext.symm),
    (coeff 15 (by decide) (by decide)).trans (congrArg₂ (· * ·) pprod.symm perm.symm)⟩

theorem air_final (b : Blocks m fp) (dir : Directories m fp)
    (init : MaskedAir.Initial.Post Poseidon.permute m fp)
    (h : MaskedAir.Line.Post Poseidon.permute m fp) :
    airCheck m fp (lineValues m fp) = ef m (fp + 15980) := by
  obtain ⟨tx, ty, tz⟩ := evaluations b init h
  obtain ⟨cx, cy, cz⟩ := coefficients dir h
  obtain ⟨ax, termX, bx, weightedX, accX, _⟩ := afterFacts h 33
  obtain ⟨ay, termY, weightedY, accY, _⟩ := afterFacts h 55
  obtain ⟨az, termZ, weightedZ, accZ, _⟩ := afterFacts h 76
  rw [airCheck, stepTables, final_unroll, tx, ty, tz, cx, cy, cz, mul_assoc, mul_assoc, mul_assoc,
    accZ, accY, accX, bx, weightedX, ax, termX, weightedY, ay, termY, weightedZ, az, termZ,
    b.memory.zero]
  rfl

end ZkGuest.Reader.Masked
