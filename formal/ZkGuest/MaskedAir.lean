module

public import ZkGuest.Air
public import ZkGuest.MaskedSum
public import ZkGuest.Piop
public import ZkGuest.Receipt
public import ZkGuest.ReaderMaskedWrites

@[expose] public section

/-! The three straight-line segments after LogUp. Each postcondition follows the order of the guest instructions and calls in the shared reader frame. -/

namespace ZkGuest.MaskedAir

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def Initial.Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (fp + 15625) = cell m (fp + 15523) + 8
  ∧ cell m (cell m (fp + 15626) + 2) = cell m (fp + 15625)
  ∧ Powers m 145 (cell m (cell m (fp + 15626) + 2)) (cell m (cell m (fp + 15626) + 3))
  ∧ cell m (cell m (fp + 15626) + 3) = cell m (fp + 15627)
  ∧ ef m (fp + 15628) = ef m (cell m (fp + 15627)) * ef m (cell m (fp + 9843))
  ∧ cell m (fp + 15633) = fp + 15634
  ∧ ef m (fp + 113) = ef m (cell m (fp + 9849)) + ef m (cell m (fp + 15633))
  ∧ cell m (fp + 15639) = cell m (fp + 15627) + 5
  ∧ ef m (fp + 15640) = ef m (cell m (fp + 15639)) * ef m (cell m (fp + 15633))
  ∧ cell m (fp + 15645) = fp + 15646
  ∧ ef m (fp + 15646) = ef m (fp + 15628) + ef m (fp + 15640)
  ∧ ef m (fp + 15651) = ef m (cell m (fp + 28)) + ef m (cell m (fp + 15645))
  ∧ ef m (fp + 15656) = ef m (cell m (fp + 15627)) * ef m (cell m (fp + 9846))
  ∧ ef m (fp + 15661) = ef m (cell m (fp + 15639)) * ef m (cell m (fp + 9852))
  ∧ cell m (fp + 15666) = fp + 15667
  ∧ ef m (fp + 15656) = ef m (fp + 15661) + ef m (fp + 15667)
  ∧ ef m (fp + 15672) = ef m (cell m (fp + 28)) + ef m (cell m (fp + 15666))
  ∧ cell m (fp + 15677) = fp + 15678
  ∧ 8 = cell m (fp + 15683)
  ∧ ef m (cell m (fp + 15683)) = ef m (cell m (fp + 9844)) + ef m (cell m (fp + 15677))
  ∧ cell m (fp + 15684) = fp + 15685
  ∧ 8 = cell m (fp + 15690)
  ∧ ef m (cell m (fp + 15690)) = ef m (cell m (fp + 9847)) + ef m (cell m (fp + 15684))
  ∧ cell m (fp + 15691) = cell m (fp + 15627) + 70
  ∧ ef m (fp + 15692) = ef m (cell m (fp + 15691)) * ef m (cell m (fp + 15677))
  ∧ cell m (fp + 15697) = fp + 15698
  ∧ ef m (fp + 113) = ef m (cell m (fp + 9850)) + ef m (cell m (fp + 15697))
  ∧ cell m (fp + 15703) = cell m (fp + 15627) + 75
  ∧ ef m (fp + 15704) = ef m (cell m (fp + 15703)) * ef m (cell m (fp + 15697))
  ∧ ef m (fp + 15709) = ef m (fp + 15692) + ef m (fp + 15704)
  ∧ ef m (fp + 15714) = ef m (fp + 15651) + ef m (fp + 15709)
  ∧ ef m (fp + 15719) = ef m (cell m (fp + 15691)) * ef m (cell m (fp + 15684))
  ∧ ef m (fp + 15724) = ef m (cell m (fp + 15703)) * ef m (cell m (fp + 9853))
  ∧ ef m (fp + 15719) = ef m (fp + 15724) + ef m (fp + 15729)
  ∧ ef m (fp + 15734) = ef m (fp + 15672) + ef m (fp + 15729)
  ∧ cell m (fp + 15739) = fp + 15740
  ∧ 8 = cell m (fp + 15745)
  ∧ ef m (cell m (fp + 15745)) = ef m (cell m (fp + 9845)) + ef m (cell m (fp + 15739))
  ∧ cell m (fp + 15746) = fp + 15747
  ∧ 8 = cell m (fp + 15752)
  ∧ ef m (cell m (fp + 15752)) = ef m (cell m (fp + 9848)) + ef m (cell m (fp + 15746))
  ∧ cell m (fp + 15753) = cell m (fp + 15627) + 245
  ∧ ef m (fp + 15754) = ef m (cell m (fp + 15753)) * ef m (cell m (fp + 15739))
  ∧ cell m (fp + 15759) = fp + 15760
  ∧ ef m (fp + 113) = ef m (cell m (fp + 9851)) + ef m (cell m (fp + 15759))
  ∧ cell m (fp + 15765) = cell m (fp + 15627) + 250
  ∧ ef m (fp + 15766) = ef m (cell m (fp + 15765)) * ef m (cell m (fp + 15759))
  ∧ ef m (fp + 15771) = ef m (fp + 15754) + ef m (fp + 15766)
  ∧ cell m (fp + 15776) = fp + 15777
  ∧ ef m (fp + 15777) = ef m (fp + 15714) + ef m (fp + 15771)
  ∧ ef m (fp + 15782) = ef m (cell m (fp + 15753)) * ef m (cell m (fp + 15746))
  ∧ ef m (fp + 15787) = ef m (cell m (fp + 15765)) * ef m (cell m (fp + 9854))
  ∧ ef m (fp + 15782) = ef m (fp + 15787) + ef m (fp + 15792)
  ∧ cell m (fp + 15797) = fp + 15798
  ∧ ef m (fp + 15798) = ef m (fp + 15734) + ef m (fp + 15792)
  ∧ cell m (fp + 15803) = fp + 15804
  ∧ cell m (fp + 15899) = cell m (fp + 123) + 6780
  ∧ cell m (fp + 15900) = cell m (fp + 9084) + 205
  ∧ cell m (fp + 15901) = cell m (fp + 9300) + 205
  ∧ cell m (cell m (fp + 15903) + 2) = cell m (fp + 15523)
  ∧ cell m (cell m (fp + 15903) + 3) = 19
  ∧ cell m (cell m (fp + 15903) + 4) = cell m (fp + 15776)
  ∧ cell m (cell m (fp + 15903) + 5) = cell m (fp + 15797)
  ∧ cell m (cell m (fp + 15903) + 6) = 262144
  ∧ cell m (cell m (fp + 15903) + 7) = cell m (fp + 15899)
  ∧ cell m (cell m (fp + 15903) + 8) = cell m (fp + 15803)
  ∧ cell m (cell m (fp + 15903) + 9) = cell m (fp + 15900)
  ∧ cell m (cell m (fp + 15903) + 10) = cell m (fp + 15901)
  ∧ MaskedSum.Post permute m 11 (cell m (fp + 15903))
  ∧ cell m (cell m (fp + 15903) + 11) = cell m (fp + 15902)
  ∧ cell m (cell m (fp + 15903) + 12) = cell m (fp + 15904)
  ∧ cell m (cell m (fp + 15903) + 13) = cell m (fp + 15905)

def Line.Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 15906) + 2) = cell m (fp + 15902)
  ∧ Receipt permute m 7 (cell m (cell m (fp + 15906) + 2)) (cell m (cell m (fp + 15906) + 3)) (cell m (cell m (fp + 15906) + 4))
  ∧ cell m (cell m (fp + 15906) + 3) = cell m (fp + 15907)
  ∧ cell m (cell m (fp + 15906) + 4) = cell m (fp + 15908)
  ∧ cell m (cell m (fp + 15908) + 50) = 0
  ∧ cell m (cell m (fp + 15908) + 51) = 0
  ∧ cell m (cell m (fp + 15908) + 52) = 0
  ∧ cell m (cell m (fp + 15908) + 53) = 0
  ∧ cell m (cell m (fp + 15908) + 54) = 0
  ∧ cell m (cell m (fp + 15908) + 55) = 0
  ∧ cell m (fp + 15909) = cell m (fp + 15907) + 8
  ∧ cell m (cell m (fp + 15910) + 2) = cell m (fp + 15907)
  ∧ Receipt permute m 109 (cell m (cell m (fp + 15910) + 2)) (cell m (cell m (fp + 15910) + 3)) (cell m (cell m (fp + 15910) + 4))
  ∧ cell m (cell m (fp + 15910) + 3) = cell m (fp + 15911)
  ∧ cell m (cell m (fp + 15910) + 4) = cell m (fp + 15912)
  ∧ cell m (cell m (fp + 15912) + 870) = 0
  ∧ cell m (cell m (fp + 15912) + 871) = 0
  ∧ cell m (cell m (fp + 15913) + 2) = 0
  ∧ cell m (cell m (fp + 15913) + 3) = cell m (fp + 15912)
  ∧ cell m (cell m (fp + 15913) + 4) = cell m (fp + 15627)
  ∧ cell m (cell m (fp + 15913) + 5) = cell m (fp + 9539)
  ∧ Evaluate.Spec m (cell m (fp + 15913))
  ∧ cell m (cell m (fp + 15913) + 6) = cell m (fp + 15914)
  ∧ cell m (cell m (fp + 15915) + 2) = cell m (fp + 9855)
  ∧ cell m (cell m (fp + 15915) + 3) = cell m (fp + 15803)
  ∧ cell m (cell m (fp + 15915) + 4) = 19
  ∧ ef m (cell m (cell m (fp + 15915) + 5)) = eqProd m false (cell m (cell m (fp + 15915) + 2)) (cell m (cell m (fp + 15915) + 3)) 19
  ∧ cell m (cell m (fp + 15915) + 5) = cell m (fp + 15916)
  ∧ cell m (fp + 15917) = cell m (fp + 15803) + 95
  ∧ cell m (cell m (fp + 15918) + 2) = cell m (fp + 15917)
  ∧ cell m (cell m (fp + 15918) + 3) = 0
  ∧ ef m (cell m (cell m (fp + 15918) + 4)) = (efs m (cell m (cell m (fp + 15918) + 2)) 0).prod
  ∧ cell m (cell m (fp + 15918) + 4) = cell m (fp + 15919)
  ∧ cell m (fp + 15920) = fp + 15921
  ∧ ef m (fp + 15921) = ef m (cell m (fp + 15916)) * ef m (cell m (fp + 15914))
  ∧ cell m (fp + 15926) = fp + 15927
  ∧ ef m (fp + 15927) = ef m (cell m (fp + 15919)) * ef m (cell m (fp + 15920))
  ∧ ef m (fp + 15932) = ef m (cell m (fp + 28)) + ef m (cell m (fp + 15926))
  ∧ cell m (fp + 15937) = cell m (fp + 15912) + 110
  ∧ cell m (cell m (fp + 15938) + 2) = 1
  ∧ cell m (cell m (fp + 15938) + 3) = cell m (fp + 15937)
  ∧ cell m (cell m (fp + 15938) + 4) = cell m (fp + 15691)
  ∧ cell m (cell m (fp + 15938) + 5) = cell m (fp + 9539)
  ∧ Evaluate.Spec m (cell m (fp + 15938))
  ∧ cell m (cell m (fp + 15938) + 6) = cell m (fp + 15939)
  ∧ cell m (cell m (fp + 15940) + 2) = cell m (fp + 9856)
  ∧ cell m (cell m (fp + 15940) + 3) = cell m (fp + 15803)
  ∧ cell m (cell m (fp + 15940) + 4) = 18
  ∧ ef m (cell m (cell m (fp + 15940) + 5)) = eqProd m false (cell m (cell m (fp + 15940) + 2)) (cell m (cell m (fp + 15940) + 3)) 18
  ∧ cell m (cell m (fp + 15940) + 5) = cell m (fp + 15941)
  ∧ cell m (fp + 15942) = cell m (fp + 15803) + 90
  ∧ cell m (cell m (fp + 15943) + 2) = cell m (fp + 15942)
  ∧ cell m (cell m (fp + 15943) + 3) = 1
  ∧ ef m (cell m (cell m (fp + 15943) + 4)) = (efs m (cell m (cell m (fp + 15943) + 2)) 1).prod
  ∧ cell m (cell m (fp + 15943) + 4) = cell m (fp + 15944)
  ∧ cell m (fp + 15945) = fp + 15946
  ∧ ef m (fp + 15946) = ef m (cell m (fp + 15941)) * ef m (cell m (fp + 15939))
  ∧ ef m (fp + 15951) = ef m (cell m (fp + 15944)) * ef m (cell m (fp + 15945))
  ∧ ef m (fp + 15956) = ef m (fp + 15932) + ef m (fp + 15951)
  ∧ cell m (fp + 15961) = cell m (fp + 15912) + 320
  ∧ cell m (cell m (fp + 15962) + 2) = 2
  ∧ cell m (cell m (fp + 15962) + 3) = cell m (fp + 15961)
  ∧ cell m (cell m (fp + 15962) + 4) = cell m (fp + 15753)
  ∧ cell m (cell m (fp + 15962) + 5) = cell m (fp + 9539)
  ∧ Evaluate.Spec m (cell m (fp + 15962))
  ∧ cell m (cell m (fp + 15962) + 6) = cell m (fp + 15963)
  ∧ cell m (cell m (fp + 15964) + 2) = cell m (fp + 9857)
  ∧ cell m (cell m (fp + 15964) + 3) = cell m (fp + 15803)
  ∧ cell m (cell m (fp + 15964) + 4) = 15
  ∧ ef m (cell m (cell m (fp + 15964) + 5)) = eqProd m false (cell m (cell m (fp + 15964) + 2)) (cell m (cell m (fp + 15964) + 3)) 15
  ∧ cell m (cell m (fp + 15964) + 5) = cell m (fp + 15965)
  ∧ cell m (fp + 15966) = cell m (fp + 15803) + 75
  ∧ cell m (cell m (fp + 15967) + 2) = cell m (fp + 15966)
  ∧ cell m (cell m (fp + 15967) + 3) = 4
  ∧ ef m (cell m (cell m (fp + 15967) + 4)) = (efs m (cell m (cell m (fp + 15967) + 2)) 4).prod
  ∧ cell m (cell m (fp + 15967) + 4) = cell m (fp + 15968)
  ∧ cell m (fp + 15969) = fp + 15970
  ∧ ef m (fp + 15970) = ef m (cell m (fp + 15965)) * ef m (cell m (fp + 15963))
  ∧ ef m (fp + 15975) = ef m (cell m (fp + 15968)) * ef m (cell m (fp + 15969))
  ∧ ef m (fp + 15980) = ef m (fp + 15956) + ef m (fp + 15975)
  ∧ cell m (cell m (fp + 15985) + 2) = cell m (fp + 15909)
  ∧ Powers m 11 (cell m (cell m (fp + 15985) + 2)) (cell m (cell m (fp + 15985) + 3))
  ∧ cell m (cell m (fp + 15985) + 3) = cell m (fp + 15986)
  ∧ cell m (fp + 15987) = cell m (fp + 15986) + 5
  ∧ ef m (fp + 15988) = extVal m ExtensionOp.dotProduct false (cell m (fp + 15908)) (cell m (fp + 15987)) 0 10
  ∧ ef m (fp + 15980) = ef m (fp + 15988) + ef m (fp + 15993)
  ∧ cell m (fp + 15998) = cell m (fp + 123) + 8790
  ∧ cell m (fp + 15999) = fp + 16000
  ∧ ef m (fp + 16000) = extVal m ExtensionOp.dotProduct false (cell m (fp + 15998)) (cell m (fp + 15987)) 0 10
  ∧ ef m (cell m (fp + 15904)) = ef m (fp + 15993) + ef m (fp + 9295)
  ∧ ef m (fp + 9511) = ef m (cell m (fp + 15905)) + ef m (cell m (fp + 15999))

def Batch.Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 16005) + 2) = cell m (fp + 15911)
  ∧ Sampled permute m 2 (cell m (cell m (fp + 16005) + 2)) (cell m (cell m (fp + 16005) + 3)) (cell m (cell m (fp + 16005) + 4))
  ∧ cell m (cell m (fp + 16005) + 3) = cell m (fp + 16006)
  ∧ cell m (cell m (fp + 16005) + 4) = cell m (fp + 16007)
  ∧ cell m (cell m (fp + 16008) + 2) = cell m (fp + 16007)
  ∧ EqTable m 3 (cell m (cell m (fp + 16008) + 2)) (cell m (cell m (fp + 16008) + 3))
  ∧ cell m (cell m (fp + 16008) + 3) = cell m (fp + 16009)
  ∧ cell m (fp + 16010) = fp + 16011
  ∧ ef m (fp + 16011) = extVal m ExtensionOp.dotProduct true (cell m (fp + 2)) (cell m (fp + 16009)) 0 8
  ∧ cell m (fp + 16016) = fp + 16017
  ∧ Pos permute m (cell m (fp + 16006)) 8 (fp + 16017) false none true
  ∧ cell m (cell m (fp + 16006) + 16) = cell m (fp + 16034)
  ∧ cell m (fp + 16033) = cell m (fp + 16034)
  ∧ cell m (fp + 16035) = cell m (fp + 16016) + 8
  ∧ cell m (cell m (fp + 16036) + 2) = cell m (fp + 16035)
  ∧ Powers m 43 (cell m (cell m (fp + 16036) + 2)) (cell m (cell m (fp + 16036) + 3))
  ∧ cell m (cell m (fp + 16036) + 3) = cell m (fp + 16037)
  ∧ cell m (fp + 16038) = fp + 16039
  ∧ ef m (fp + 16039) = extVal m ExtensionOp.dotProduct false (cell m (fp + 9084)) (cell m (fp + 16037)) 0 43
  ∧ cell m (fp + 16044) = fp + 16045
  ∧ ef m (fp + 16045) = extVal m ExtensionOp.dotProduct false (cell m (fp + 9300)) (cell m (fp + 16037)) 0 43

structure Checked (π : List F → List F) (m : Memory) (fp : F) : Prop where
  columns : Reader.Masked.Checked π m fp
  initial : Initial.Post π m fp
  line : Line.Post π m fp
  batch : Batch.Post π m fp

end ZkGuest.MaskedAir
