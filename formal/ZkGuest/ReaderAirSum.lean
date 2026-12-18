module

public import ZkGuest.ReaderCompare

@[expose] public section

/-! The guest batches the three precompile claims with powers of the post-LogUp challenge. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def alpha (m : Memory) (fp : F) := ef m (cell m (fp + 4552) + 8)

private theorem air_formula (gamma : EF) (ps : List EF) :
    airInitialSum (columnsAt m fp) gamma ps =
      ps.getD 0 0 * fieldAt m fp 1352 + ps.getD 1 0 * (gamma - fieldAt m fp 1366) +
      (ps.getD 14 0 * (0 - fieldAt m fp 1655) + ps.getD 15 0 * (gamma - fieldAt m fp 1669)) +
      (ps.getD 49 0 * (0 - fieldAt m fp 2605) + ps.getD 50 0 * (gamma - fieldAt m fp 2619)) := by
  change 0 + ps.getD 0 0 * 1 * fieldAt m fp 1352 + ps.getD 1 0 * gamma * 1
    + (0 - ps.getD 1 0) * fieldAt m fp 1366 + ps.getD 14 0 * (0 - 1) * fieldAt m fp 1655
    + ps.getD 15 0 * gamma * 1 + (0 - ps.getD 15 0) * fieldAt m fp 1669
    + ps.getD 49 0 * (0 - 1) * fieldAt m fp 2605 + ps.getD 50 0 * gamma * 1
    + (0 - ps.getD 50 0) * fieldAt m fp 2619 = _
  ring

theorem air_powers (p14 : Rec14.Post Poseidon.permute m fp) :
    efs m (cell m (fp + 4625)) 145 = powers (alpha m fp) 145 := by
  obtain ⟨ptr, arg, power, dest, _⟩ := afterFacts p14 53
  rw [arg, ptr, dest] at power
  refine List.map_congr_left fun i hi => ?_
  exact (power i (List.mem_range.mp hi)).trans (EF_pow_eq _ _).symm

private theorem air_inputs (w : Weights m fp) (p2 : Rec2.Post Poseidon.permute m fp)
    (p3 : Rec3.Post Poseidon.permute m fp) (p7 : Rec7.Post Poseidon.permute m fp) :
    ef m (cell m (fp + 324)) = fieldAt m fp 1352 ∧ ef m (fp + 340) = fieldAt m fp 1366 ∧
    ef m (fp + 330) = fieldAt m fp 1655 ∧ ef m (fp + 345) = fieldAt m fp 1669 ∧
    ef m (fp + 335) = fieldAt m fp 2605 ∧ ef m (fp + 350) = fieldAt m fp 2619 := by
  rw [(afterFacts p2 30).1, (afterFacts p2 56).1, (afterFacts p2 57).1,
    (afterFacts p3 84).1, (afterFacts p3 85).1, (afterFacts p7 20).1, (afterFacts p7 21).1]
  simp only [w.one, mul_one]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
theorem air_target (w : Weights m fp) (zero : ef m 8 = 0) (p1 : Rec1.Post Poseidon.permute m fp)
    (p2 : Rec2.Post Poseidon.permute m fp) (p3 : Rec3.Post Poseidon.permute m fp)
    (p7 : Rec7.Post Poseidon.permute m fp) (p14 : Rec14.Post Poseidon.permute m fp) :
    ef m (cell m (fp + 4719)) =
      airInitialSum (columnsAt m fp) (gammaAt m false fp) (powers (alpha m fp) 145) := by
  obtain ⟨n₁, d₁, n₂, d₂, n₃, d₃⟩ := air_inputs w p2 p3 p7
  obtain ⟨num₁, ptr₁, diff₁, pow₁, den₁, loc₁, term₁, acc₁,
    negPtr₂, zero₂, sign₂, weight₂, num₂, ptr₂, diff₂, pow₂, den₂, term₂, acc₂,
    negPtr₃, zero₃, sign₃, weight₃, num₃, ptr₃, diff₃, pow₃, den₃, term₃, loc₃, acc₃, _⟩ :=
      afterFacts p14 57
  rw [w.gamma, d₁] at diff₁
  rw [← zero₂, zero, n₂] at sign₂
  rw [w.gamma, d₂] at diff₂
  rw [← zero₃, zero, n₃] at sign₃
  rw [w.gamma, d₃] at diff₃
  rw [loc₃, acc₃, acc₂, acc₁, ← (afterFacts p1 6).1, zero, zero_add,
    loc₁, term₁, num₁, n₁, den₁, pow₁, ptr₁, ← sub_eq_of_eq_add' diff₁,
    term₂, num₂, weight₂, negPtr₂, ← sub_eq_of_eq_add' sign₂,
    den₂, pow₂, ptr₂, ← sub_eq_of_eq_add' diff₂,
    term₃, num₃, weight₃, negPtr₃, ← sub_eq_of_eq_add' sign₃,
    den₃, pow₃, ptr₃, ← sub_eq_of_eq_add' diff₃]
  rw [air_formula, ← air_powers p14]
  have get (i : ℕ) (hi : i < 145) :
      (efs m (cell m (fp + 4625)) 145).getD i 0 = ef m (cell m (fp + 4625) + natToF (5 * i)) := by
    simp [efs, List.getD, hi]
  rw [get 0 (by decide), get 1 (by decide), get 14 (by decide), get 15 (by decide),
    get 49 (by decide), get 50 (by decide), Nat.mul_zero, natToF_zero, add_zero]
  rfl

end ZkGuest.Reader
