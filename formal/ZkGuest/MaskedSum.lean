module

public import ZkGuest.MaskedRounds

@[expose] public section

/-! The degree-three and degree-eleven sumchecks have identical wrapper instructions around their two loop specializations. -/

namespace ZkGuest.MaskedSum

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def Post (permute : List F → List F) (m : Memory) (d : ℕ) (fp : F) : Prop :=
  cell m (fp + 14) = fp + 15
  ∧ Pos permute m (cell m (fp + 2)) 8 (fp + 15) false none true
  ∧ cell m (cell m (fp + 2) + 16) = cell m (fp + 32)
  ∧ cell m (fp + 31) = cell m (fp + 32)
  ∧ cell m (fp + 33) = cell m (fp + 14) + 8
  ∧ cell m (cell m (fp + 34) + 2) = cell m (fp + 14)
  ∧ Receipt permute m 1 (cell m (cell m (fp + 34) + 2)) (cell m (cell m (fp + 34) + 3)) (cell m (cell m (fp + 34) + 4))
  ∧ cell m (cell m (fp + 34) + 3) = cell m (fp + 35)
  ∧ cell m (cell m (fp + 34) + 4) = cell m (fp + 36)
  ∧ cell m (cell m (fp + 36) + 5) = 0
  ∧ cell m (cell m (fp + 36) + 6) = 0
  ∧ cell m (cell m (fp + 36) + 7) = 0
  ∧ cell m (fp + 37) = cell m (fp + 35)
  ∧ cell m (fp + 38) = cell m (fp + 36)
  ∧ cell m (fp + 39) = cell m (fp + 3) + 1
  ∧ cell m (fp + 40) = 4 * cell m (fp + 39)
  ∧ cell m (cell m (fp + 41)) = cell m (fp + 37)
  ∧ cell m (cell m (fp + 41) + 1) = cell m (fp + 38)
  ∧ cell m (cell m (fp + 41) + 2) = 8
  ∧ cell m (cell m (fp + 41) + 3) = 8
  ∧ cell m (cell m (fp + 42) + 2) = 0
  ∧ cell m (cell m (fp + 42) + 3) = cell m (fp + 41)
  ∧ cell m (cell m (fp + 42) + 4) = cell m (fp + 8)
  ∧ cell m (cell m (fp + 42) + 5) = cell m (fp + 7)
  ∧ cell m (cell m (fp + 42) + 6) = cell m (fp + 3)
  ∧ MaskedRounds.Spec permute m d 0 (cell m (fp + 42))
  ∧ cell m (fp + 43) = 4 * cell m (fp + 3)
  ∧ ef m (fp + 44) = ef m (cell m (fp + 33)) * ef m (cell m (fp + 4))
  ∧ ef m (fp + 44) = ef m (cell m (fp + 38)) + ef m (cell m (fp + 9))
  ∧ ef m (fp + 49) = ef m (cell m (fp + 33)) * ef m (cell m (fp + 5))
  ∧ cell m (fp + 55) = cell m (fp + 41) + cell m (fp + 43)
  ∧ cell m (cell m (fp + 55) + 2) = cell m (fp + 54)
  ∧ cell m (fp + 56) = fp + 57
  ∧ cell m (fp + 57) = cell m (fp + 6)
  ∧ cell m (fp + 58) = fp + 59
  ∧ ef m (fp + 59) = EF.ofBase (cell m (cell m (fp + 56))) * ef m (cell m (fp + 54))
  ∧ ef m (fp + 49) = ef m (cell m (fp + 58)) + ef m (cell m (fp + 10))
  ∧ cell m (fp + 64) = fp + 65
  ∧ 32 = cell m (fp + 70)
  ∧ ef m (cell m (fp + 70)) = ef m (fp + 23) * ef m (fp + 65)
  ∧ cell m (cell m (fp + 55) + 1) = cell m (fp + 71)
  ∧ cell m (fp + 12) = fp + 72
  ∧ ef m (fp + 72) = ef m (cell m (fp + 71)) * ef m (cell m (fp + 64))
  ∧ cell m (cell m (fp + 55) + 3) = cell m (fp + 77)
  ∧ cell m (fp + 13) = fp + 78
  ∧ ef m (fp + 78) = ef m (cell m (fp + 77)) * ef m (cell m (fp + 64))
  ∧ cell m (cell m (fp + 55)) = cell m (fp + 11)

end ZkGuest.MaskedSum
