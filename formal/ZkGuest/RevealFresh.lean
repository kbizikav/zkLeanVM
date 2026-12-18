module

public import ZkGuest.RevealWeights
public import ZkGuest.SpotChecks

@[expose] public section

/-! The folded rows and the fresh tree share the same 13 sampled indices. The equation uses the authenticated evaluation points of the folded rows. -/

namespace ZkGuest.RevealFresh

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Reader SaltedBatches

variable (π : List F → List F) (m : Memory) (fp : F)

def Post : Prop :=
  let a := slot m fp
  Ground π m 21 (a 447) (a 1319) ∧
  Sampled π m 2 (a 1319) (a 1349) (a 1350) ∧
  ZkGuest.Batch π m 17 11 373019801 13 (a 1350) (a 139) (a 1368) (a 1354) ∧
  ZkGuest.Batch π m 17 2 373019801 13 (a 1350) (a 326) (a 1396) (a 1382) ∧
  SaltedFold.Folded m false 4 13 (a 1354) (a 155) (a 1413) ∧
  ∀ j < 13,
    evalUnivariate (efs m (a 333) 21) (EF.ofBase (cell m (a 1368 + natToF j))) =
      ef m (cell m (a 1382 + natToF j)) + ef m (a 330) * ef m (a 1413 + 5 * natToF j)

theorem checks {loop : F} (one : ef m 32 = 1) (zero : cell m (loop + 2) = 0)
    (data : cell m (loop + 3) = slot m fp 333) (rows : cell m (loop + 4) = slot m fp 1413)
    (fresh : cell m (loop + 5) = slot m fp 1382) (scale : cell m (loop + 6) = slot m fp 330)
    (pts : cell m (loop + 7) = slot m fp 1368)
    (steps : FixedLoop.Spec m 13 38 5 (SwitchRows.fresh m) loop) :
    ∀ j < 13,
      evalUnivariate (efs m (slot m fp 333) 21) (EF.ofBase (cell m (slot m fp 1368 + natToF j))) =
        ef m (cell m (slot m fp 1382 + natToF j)) +
          ef m (slot m fp 330) * ef m (slot m fp 1413 + 5 * natToF j) := by
  intro j hj
  rw [← data, ← rows, ← fresh, ← scale, ← pts]
  have step := steps (by decide) zero j hj
  rw [SwitchRows.fresh, one, mul_one] at step
  exact step

def Tail.Post : Prop :=
  RevealFresh.Post π m fp ∧ SpotChecks.Call π m fp ∧
    RevealWeights.Sum.Post π m fp ∧ RevealWeights.Post m fp

structure Checked : Prop where
  batches : SaltedBatches.Post π m fp
  reveals : Reveals.Post π m fp
  sums : RevealSums.Post m fp
  tail : Tail.Post π m fp

end ZkGuest.RevealFresh
