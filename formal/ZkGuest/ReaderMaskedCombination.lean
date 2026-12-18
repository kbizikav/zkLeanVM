module

public import ZkGuest.SpotChecks
public import ZkGuest.ReaderMaskedFresh
public import ZkLeanVM.Whir.ZkBase

@[expose] public section

/-! Coefficient-wise combination commutes with evaluation, including rows of unequal lengths. The four longer rows retain their original power indices. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches SpotChecks

def combinedAt (weights : List EF) (rows : List (List EF)) (x : EF) :=
  evalUnivariate ((List.range ((rows.map List.length).foldl max 0)).map fun i =>
    Verifier.dotProduct weights (rows.map (·.getD i 0))) x

theorem combined_eval (weights : List EF) (rows : List (List EF)) (x : EF) :
    combinedAt weights rows x = Verifier.dotProduct weights (rows.map (evalUnivariate · x)) := by
  rw [combinedAt, ← eval_ofCoeffs, ofCoeffs_combined, eval_lincomb, colLeaf, List.map_map]
  simp only [Function.comp_def, eval_ofCoeffs]

variable (m : Memory) (fp pw : F) (x : EF)

def piece (start : ℕ) (rows : List (ℕ × ℕ)) :=
  Verifier.dotProduct (efs m (pw + natToF (5 * start)) rows.length)
    ((members m fp rows).map (evalUnivariate · x))

theorem piece_append (k : ℕ) (as bs : List (ℕ × ℕ)) :
    piece m fp pw x k (as ++ bs) =
      piece m fp pw x k as + piece m fp pw x (k + as.length) bs := by
  unfold piece members
  rw [List.length_append, efs_add, List.map_append, List.map_append,
    split_dot (by rw [length_efs, List.length_map, List.length_map]), Nat.mul_add, natToF_add, add_assoc]

variable {m fp} {i : ℕ}

theorem short_piece (dir : Reveals.Directory m fp) (hi : i < 5) :
    piece m fp pw x (SpotChecks.offset i) (Reveals.short i) =
      ((keys i).map (amount m (slot m fp 334) pw x)).sum := by
  rw [piece, Verifier.dotProduct, sum_eq, members, Reveals.short, keys]
  simp only [efs, List.length_map, List.length_range, List.map_map]
  rw [List.zipWith_map, List.zipWith_self]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  dsimp only [Function.comp_apply, amount, source]
  have ptr : cell m (slot m fp 334 + natToF i) = fp + natToF (Reveals.start i) := by
    rw [dir.1, add_assoc]
    simpa only [slot, natToF_add, show natToF 335 = 335 from rfl] using dir.2.2 i hi
  rw [ptr, Nat.mul_add, natToF_add, ← add_assoc, mul_comm]
  simp only [slot, natToF_add, ← add_assoc]
  rfl

theorem long_piece (dir : Reveals.Directory m fp) (i : ℕ) :
    piece m fp pw x (6 + 5 * i) [Reveals.long i] =
      SpotRow.evaluate m (cell m (slot m fp 340 + natToF i))
        (Reveals.rowSize (SaltedSwitch.count i + 1)) x * ef m (pw + natToF (5 * (6 + 5 * i))) := by
  rw [piece, members, List.length_singleton, efs_cons, List.map_singleton, List.map_singleton,
    Air.dotProduct_cons, Air.dotProduct_nil_right, add_zero, mul_comm, dir.2.1, Reveals.long]
  dsimp only [SpotRow.evaluate, slot]
  rw [natToF_add, ← add_assoc]
  rfl

private theorem part_eq (dir : Reveals.Directory m fp) {k : ℕ}
    (hi : i < 5) (pos : k = SpotChecks.offset i) :
    piece m fp pw x k (Reveals.short i) =
      ((keys i).map (amount m (slot m fp 334) pw x)).sum := pos.symm ▸ short_piece pw x dir hi

private theorem extra_eq (dir : Reveals.Directory m fp) (i : ℕ) {k : ℕ} (pos : k = 6 + 5 * i) :
    piece m fp pw x k [Reveals.long i] =
      SpotRow.evaluate m (cell m (slot m fp 340 + natToF i))
        (Reveals.rowSize (SaltedSwitch.count i + 1)) x * ef m (pw + natToF (5 * k)) := by
  subst k
  exact long_piece pw x dir i

theorem members_length (m : Memory) (fp : F) :
    (members m fp Reveals.plan).length = 26 := by
  rw [members, List.length_map]
  rfl

private theorem collect (a b c d e f g h k : EF) :
    a + b + c + d + e + f + g + h + k = a + c + e + g + k + b + d + f + h := by ac_rfl

set_option maxHeartbeats 500000 in
theorem combined_lhs {a short : F} (dir : Reveals.Directory m fp) (p : Powers m 26 a pw)
    (c : Combined m (slot m fp 334) pw shorts short) :
    combinedAt (powers (ef m a) (members m fp Reveals.plan).length) (members m fp Reveals.plan) x =
      SpotRow.lhs m pw short (slot m fp 340) x := by
  have start : Verifier.dotProduct (efs m pw 26)
      ((members m fp Reveals.plan).map (evalUnivariate · x)) = piece m fp pw x 0 Reveals.plan := by
    rw [piece, Nat.mul_zero, natToF_zero, add_zero]
    rfl
  rw [combined_eval, members_length, ← powers_efs p, start, Reveals.plan, SpotRow.lhs, c]
  simp only [piece_append, List.length_append, show (Reveals.short 0).length = 6 from rfl,
    show (Reveals.short 1).length = 4 from rfl, show (Reveals.short 2).length = 4 from rfl,
    show (Reveals.short 3).length = 4 from rfl, List.length_singleton, Nat.reduceAdd,
    shorts, List.map_append, List.sum_append]
  rw [part_eq pw x dir (k := 0) (by decide : 0 < 5) rfl, part_eq pw x dir (k := 7) (by decide : 1 < 5) rfl,
    part_eq pw x dir (k := 12) (by decide : 2 < 5) rfl, part_eq pw x dir (k := 17) (by decide : 3 < 5) rfl,
    part_eq pw x dir (k := 22) (by decide : 4 < 5) rfl, extra_eq pw x dir 0 (k := 6) rfl, extra_eq pw x dir 1 (k := 11) rfl,
    extra_eq pw x dir 2 (k := 16) rfl, extra_eq pw x dir 3 (k := 21) rfl]
  simp only [natToF_zero, add_zero]
  exact collect _ _ _ _ _ _ _ _ _

end ZkGuest.Reader.Masked
