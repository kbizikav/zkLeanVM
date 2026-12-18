module

public import ZkGuest.PadRows
public import ZkGuest.SaltedBatches

@[expose] public section

/-! Padding uses the final 2^14 cells of the committed table. Row and column selectors occupy disjoint coordinates of the folding point. -/

namespace ZkGuest.PadWeights

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def Post (_π : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (fp + 10) = cell m (fp + 4) + 110
  ∧ ef m (fp + 5) = extVal m ExtensionOp.eq false (cell m (fp + 10)) (cell m (fp + 3)) 0 3
  ∧ ef m (fp + 11) = extVal m ExtensionOp.eq true 37 (cell m (fp + 4)) 0 11
  ∧ cell m (fp + 16) = fp + 17
  ∧ ef m (fp + 17) = ef m (fp + 5) * ef m (fp + 11)
  ∧ cell m (fp + 22) = cell m (fp + 4) + 55
  ∧ cell m (cell m (fp + 23) + 2) = cell m (fp + 22)
  ∧ EqTable m 6 (cell m (cell m (fp + 23) + 2)) (cell m (cell m (fp + 23) + 3))
  ∧ cell m (cell m (fp + 23) + 3) = cell m (fp + 24)
  ∧ cell m (fp + 25) = cell m (fp + 4) + 85
  ∧ cell m (cell m (fp + 26) + 2) = cell m (fp + 25)
  ∧ EqTable m 5 (cell m (cell m (fp + 26) + 2)) (cell m (cell m (fp + 26) + 3))
  ∧ cell m (cell m (fp + 26) + 3) = cell m (fp + 27)
  ∧ cell m (cell m (fp + 28) + 2) = 0
  ∧ cell m (cell m (fp + 28) + 3) = cell m (fp + 27)
  ∧ cell m (cell m (fp + 28) + 4) = cell m (fp + 2)
  ∧ cell m (cell m (fp + 28) + 5) = cell m (fp + 24)
  ∧ cell m (cell m (fp + 28) + 6) = cell m (fp + 16)
  ∧ PadRows.Spec m 147 (cell m (fp + 28))

def Call.Post (π : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 17877) + 2) = cell m (fp + 16050)
  ∧ cell m (cell m (fp + 17877) + 3) = cell m (fp + 100)
  ∧ cell m (cell m (fp + 17877) + 4) = cell m (fp + 17856)
  ∧ SaltedBatches.Post π m (cell m (fp + 17877))
  ∧ cell m (cell m (fp + 17877) + 5) = cell m (fp + 17878)
  ∧ cell m (cell m (fp + 17877) + 6) = cell m (fp + 17873)
  ∧ cell m (cell m (fp + 17877) + 7) = cell m (fp + 17874)
  ∧ cell m (cell m (fp + 17877) + 8) = cell m (fp + 17875)
  ∧ cell m (cell m (fp + 17877) + 9) = cell m (fp + 17876)
  ∧ cell m (cell m (fp + 17879) + 2) = cell m (fp + 123)
  ∧ cell m (cell m (fp + 17879) + 3) = cell m (fp + 103)
  ∧ cell m (cell m (fp + 17879) + 4) = cell m (fp + 17873)
  ∧ PadWeights.Post π m (cell m (fp + 17879))
  ∧ ef m (fp + 17880) = ef m (cell m (fp + 17874)) + ef m (cell m (fp + 17867))

end ZkGuest.PadWeights
