module

public import ZkGuest.ReaderAirData

@[expose] public section

/-! The guest stores the sumcheck point backwards. A shorter table uses its first coordinates and multiplies by the rest. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def coefficient (z r : List EF) (h : ℕ) :=
  prod (r.take (r.length - h)) * eqPoly (lastN z h) (lastN r h).reverse

def constraintsAt (t : Table) (beta ps vals : List EF) :=
  Verifier.dotProduct ps (t.constraints (vals.take t.nColumns) (vals.drop t.nColumns) beta)

theorem final_unroll (z r beta ps vals : List EF) :
    airFinalValue liftTables z r beta ps vals =
      0 + coefficient z r 18 * constraintsAt executionTable beta
          ((ps.drop 0).take 14) ((vals.drop 0).take 22)
        + coefficient z r 17 * constraintsAt extensionTable beta
          ((ps.drop 14).take 35) ((vals.drop 22).take 42)
        + coefficient z r 14 * constraintsAt poseidonTable beta
          ((ps.drop 49).take 96) ((vals.drop 64).take 110) := rfl

theorem eq_extension (a b : F) (n : ℕ) :
    eqPoly (efs m a n) (efs m b n) = eqProd m false a b n := by
  rw [eqPoly, prod_eq, efs, efs, List.zipWith_map, List.zipWith_self]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  simp only [Nat.zero_add, extA, Bool.false_eq_true, ↓reduceIte, ExtensionOp.term]
  ring

theorem split_row (a : F) {n : ℕ} (i : ℕ) (le : i ≤ n) :
    efs m a n = efs m a i ++ efs m (a + natToF (5 * i)) (n - i) := by
  rw [← efs_add, Nat.add_sub_of_le le]

theorem coefficient_eq (h : ℕ) (le : h ≤ 18) :
    coefficient (busClaims m fp).2.1 (airPoint m fp) h =
      (efs m (cell m (fp + 4727) + natToF (5 * h)) (18 - h)).prod *
      eqProd m false (cell m (fp + 73) + natToF (5 * (23 - h))) (cell m (fp + 4727)) h := by
  have suffix : lastN (busClaims m fp).2.1 h =
      efs m (cell m (fp + 73) + natToF (5 * (23 - h))) h := by
    have s := last_efs m (cell m (fp + 73)) (23 - h) h
    rw [Nat.sub_add_cancel (by omega)] at s
    exact s
  have len : (airPoint m fp).length = 18 := by simp [airPoint, rowCells, efs]
  rw [coefficient, suffix, lastN, len]
  change prod ((efs m (cell m (fp + 4727)) 18).reverse.take (18 - h)) *
    eqPoly _ ((efs m (cell m (fp + 4727)) 18).reverse.drop (18 - h)).reverse = _
  rw [split_row _ h le, List.reverse_append,
    List.take_left' (by simp [efs]), List.drop_left' (by simp [efs]),
    List.reverse_reverse, prod_eq, List.prod_reverse, eq_extension]

theorem weight_slice (p14 : Rec14.Post Poseidon.permute m fp) (i n : ℕ) (bound : i + n ≤ 145) :
    ((powers (alpha m fp) 145).drop i).take n =
      efs m (cell m (fp + 4625) + natToF (5 * i)) n := by
  rw [← air_powers p14, split_row _ i (by omega), List.drop_left' (by simp [efs])]
  rw [split_row _ n (by omega), List.take_left' (by simp [efs])]

theorem evaluate_at (i : ℕ) (hi : i < 3) (w : Weights m fp) {frame vals ps y : F}
    (tag : cell m (frame + 2) = natToF i)
    (arg : cell m (frame + 3) = vals)
    (powersPtr : cell m (frame + 4) = ps)
    (beta : cell m (frame + 5) = cell m (fp + 69))
    (spec : Evaluate.Spec m frame) (out : cell m (frame + 6) = y) :
    ef m y = constraintsAt (Air.table i) (evalEq (betaAt m false fp))
      (efs m ps (Air.table i).nConstraints)
      (efs m vals ((Air.table i).nColumns + (Air.table i).nShift)) := by
  obtain ⟨k, hk, which, run⟩ := spec
  have same : k = i := natToF_inj (by unfold P; omega) (by unfold P; omega) (which.symm.trans tag)
  subst k
  rw [arg, powersPtr, beta, out] at run
  rw [← w.beta]
  exact run

theorem value_slices :
    ((airValues m fp).drop 0).take 22 = rowCells m fp 4731 22 ∧
    ((airValues m fp).drop 22).take 42 = rowCells m fp 4759 42 ∧
    ((airValues m fp).drop 64).take 110 = rowCells m fp 4786 110 := by
  have len (i n : ℕ) : (rowCells m fp i n).length = n := by simp [rowCells, efs]
  unfold airValues
  refine ⟨?_, ?_, ?_⟩
  · rw [List.drop_zero, List.append_assoc, List.take_left' (len _ _)]
  · rw [List.append_assoc, List.drop_left' (len _ _), List.take_left' (len _ _)]
  · rw [List.drop_left' (by rw [List.length_append, len, len]), List.take_of_length_le (len _ _).le]

theorem evaluations (w : Weights m fp) (p14 : Rec14.Post Poseidon.permute m fp)
    (p15 : Rec15.Post Poseidon.permute m fp) :
    let ps := powers (alpha m fp) 145
    let vs := airValues m fp
    let beta := evalEq (betaAt m false fp)
    constraintsAt executionTable beta ((ps.drop 0).take 14) ((vs.drop 0).take 22) =
      fieldAt m fp 4733 ∧
    constraintsAt extensionTable beta ((ps.drop 14).take 35) ((vs.drop 22).take 42) =
      fieldAt m fp 4761 ∧
    constraintsAt poseidonTable beta ((ps.drop 49).take 96) ((vs.drop 64).take 110) =
      fieldAt m fp 4788 := by
  obtain ⟨ax, bx, cx, dx, sx, ox, _⟩ := afterFacts p14 101
  obtain ⟨ay, bys, cy, dy, sy, oy, _⟩ := afterFacts p15 8
  obtain ⟨az, bz, cz, dz, sz, oz, _⟩ := afterFacts p15 77
  rw [(afterFacts p14 68).1] at cy
  rw [(afterFacts p14 79).1] at cz
  obtain ⟨x, y, z⟩ := value_slices (m := m) (fp := fp)
  dsimp only
  rw [x, y, z, weight_slice p14 0 14 (by decide), weight_slice p14 14 35 (by decide),
    weight_slice p14 49 96 (by decide), Nat.mul_zero, natToF_zero, add_zero]
  exact ⟨(evaluate_at 0 (by decide) w ax bx cx dx sx ox).symm,
    (evaluate_at 1 (by decide) w ay bys cy dy sy oy).symm,
    (evaluate_at 2 (by decide) w az bz cz dz sz oz).symm⟩

end ZkGuest.Reader
