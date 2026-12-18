module

public import ZkGuest.MaskedStart
public import ZkGuest.PadWeights

@[expose] public section

/-! The sparse selectors multiply exactly the coefficient addresses recorded at the first combination. -/

namespace ZkGuest.MaskedEnd

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

inductive Accumulated (m : Memory) (base : F) : List F → List ℕ → EF → EF → Prop where
  | nil {a} : Accumulated m base [] [] a a
  | step {p j u a b t ps js c}
      (addr : u = base + natToF (5 * j))
      (prod : t = ef m p * ef m u)
      (sum : b = a + t)
      (rest : Accumulated m base ps js b c) :
      Accumulated m base (p :: ps) (j :: js) a c

def Global.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (fp + 17885) = cell m (fp + 17873) + 25
  ∧ cell m (cell m (fp + 17886) + 2) = cell m (fp + 17885)
  ∧ cell m (cell m (fp + 17886) + 3) = cell m (fp + 9584)
  ∧ cell m (cell m (fp + 17886) + 4) = 20
  ∧ ef m (cell m (cell m (fp + 17886) + 5)) = eqProd m false (cell m (cell m (fp + 17886) + 2)) (cell m (cell m (fp + 17886) + 3)) 20
  ∧ cell m (cell m (fp + 17886) + 5) = cell m (fp + 17887)
  ∧ cell m (cell m (fp + 17888) + 2) = 0
  ∧ cell m (cell m (fp + 17888) + 3) = 5
  ∧ cell m (cell m (fp + 17888) + 4) = cell m (fp + 17873)
  ∧ Prefix.Spec m (cell m (fp + 17888))
  ∧ cell m (cell m (fp + 17888) + 5) = cell m (fp + 17889)
  ∧ cell m (fp + 17890) = fp + 17891
  ∧ ef m (fp + 17891) = ef m (cell m (fp + 16071)) * ef m (cell m (fp + 17889))
  ∧ ef m (fp + 17896) = ef m (cell m (fp + 17890)) * ef m (cell m (fp + 17887))
  ∧ ef m (fp + 17901) = ef m (fp + 17880) + ef m (fp + 17896)
  ∧ cell m (cell m (fp + 17906) + 2) = 1
  ∧ cell m (cell m (fp + 17906) + 3) = 5
  ∧ cell m (cell m (fp + 17906) + 4) = cell m (fp + 17873)
  ∧ Prefix.Spec m (cell m (fp + 17906))
  ∧ cell m (cell m (fp + 17906) + 5) = cell m (fp + 17907)
  ∧ cell m (fp + 17908) = fp + 17909
  ∧ ef m (fp + 17909) = ef m (cell m (fp + 16094)) * ef m (cell m (fp + 17907))
  ∧ ef m (fp + 17914) = ef m (cell m (fp + 17908)) * ef m (cell m (fp + 17887))
  ∧ ef m (fp + 17919) = ef m (fp + 17901) + ef m (fp + 17914)
  ∧ cell m (fp + 17929) = cell m (fp + 17873) + 110
  ∧ ef m (fp + 17924) = extVal m ExtensionOp.eq false (cell m (fp + 17929)) (cell m (fp + 16007)) 0 3
  ∧ cell m (cell m (fp + 17930) + 2) = 0
  ∧ cell m (cell m (fp + 17930) + 3) = 22
  ∧ cell m (cell m (fp + 17930) + 4) = cell m (fp + 17873)
  ∧ Prefix.Spec m (cell m (fp + 17930))
  ∧ cell m (cell m (fp + 17930) + 5) = cell m (fp + 17931)
  ∧ ef m (fp + 17932) = ef m (cell m (fp + 16115)) * ef m (cell m (fp + 17931))
  ∧ ef m (fp + 17937) = ef m (fp + 17932) * ef m (fp + 17924)
  ∧ ef m (fp + 17942) = ef m (fp + 17919) + ef m (fp + 17937)
  ∧ 40 = cell m (fp + 17948)
  ∧ 1048576 = cell m (fp + 17947)
  ∧ cell m (fp + 17950) = 2 * cell m (fp + 17947)
  ∧ cell m (fp + 17956) = cell m (fp + 17873) + 40
  ∧ ef m (fp + 17951) = extVal m ExtensionOp.eq false (cell m (fp + 17956)) (cell m (fp + 9621)) 0 17
  ∧ cell m (fp + 17950) = 131072 * cell m (fp + 17957)
  ∧ cell m (cell m (fp + 17958) + 2) = cell m (fp + 17957)
  ∧ cell m (cell m (fp + 17958) + 3) = 8
  ∧ cell m (cell m (fp + 17958) + 4) = cell m (fp + 17873)
  ∧ Prefix.Spec m (cell m (fp + 17958))
  ∧ cell m (cell m (fp + 17958) + 5) = cell m (fp + 17959)
  ∧ ef m (fp + 17960) = ef m (cell m (fp + 16126)) * ef m (cell m (fp + 17959))
  ∧ ef m (fp + 17965) = ef m (fp + 17960) * ef m (fp + 17951)
  ∧ ef m (fp + 17970) = ef m (fp + 17942) + ef m (fp + 17965)
  ∧ 38 = cell m (fp + 17976)
  ∧ 524288 = cell m (fp + 17975)
  ∧ cell m (fp + 17978) = 0 * cell m (fp + 17975)
  ∧ cell m (fp + 17979) = cell m (fp + 17978) + 2621440
  ∧ cell m (cell m (fp + 17980) + 2) = cell m (fp + 17979)
  ∧ cell m (cell m (fp + 17980) + 3) = 25
  ∧ cell m (cell m (fp + 17980) + 4) = cell m (fp + 17873)
  ∧ Prefix.Spec m (cell m (fp + 17980))
  ∧ cell m (cell m (fp + 17980) + 5) = cell m (fp + 17981)
  ∧ ef m (fp + 17982) = ef m (cell m (fp + 16147)) * ef m (cell m (fp + 17981))
  ∧ ef m (fp + 17987) = ef m (fp + 17970) + ef m (fp + 17982)
  ∧ 38 = cell m (fp + 17993)
  ∧ 524288 = cell m (fp + 17992)
  ∧ cell m (fp + 17995) = 1 * cell m (fp + 17992)
  ∧ cell m (fp + 17995) = cell m (fp + 17996) + 1
  ∧ cell m (fp + 17997) = cell m (fp + 17996) + 2621440
  ∧ cell m (cell m (fp + 17998) + 2) = cell m (fp + 17997)
  ∧ cell m (cell m (fp + 17998) + 3) = 25
  ∧ cell m (cell m (fp + 17998) + 4) = cell m (fp + 17873)
  ∧ Prefix.Spec m (cell m (fp + 17998))
  ∧ cell m (cell m (fp + 17998) + 5) = cell m (fp + 17999)
  ∧ ef m (fp + 18000) = ef m (cell m (fp + 16164)) * ef m (cell m (fp + 17999))
  ∧ ef m (fp + 18005) = ef m (fp + 17987) + ef m (fp + 18000)

def Exec.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 18010) + 2) = 5
  ∧ cell m (cell m (fp + 18010) + 3) = 6
  ∧ cell m (cell m (fp + 18010) + 4) = cell m (fp + 17873)
  ∧ Columns.Spec m 5 19 (cell m (fp + 18010))
  ∧ cell m (cell m (fp + 18010) + 5) = cell m (fp + 18011)
  ∧ cell m (fp + 18012) = cell m (fp + 17873) + 30
  ∧ cell m (cell m (fp + 18013) + 2) = cell m (fp + 9855)
  ∧ cell m (cell m (fp + 18013) + 3) = cell m (fp + 18012)
  ∧ cell m (cell m (fp + 18013) + 4) = 19
  ∧ ef m (cell m (cell m (fp + 18013) + 5)) = eqProd m false (cell m (cell m (fp + 18013) + 2)) (cell m (cell m (fp + 18013) + 3)) 19
  ∧ cell m (cell m (fp + 18013) + 5) = cell m (fp + 18014)
  ∧ Accumulated m (cell m (fp + 18011)) (MaskedStart.cursors m fp 16181 16202 18)
      Reader.execIndices (ef m (cell m (fp + 28))) (ef m (fp + 18220))
  ∧ cell m (fp + 18219) = fp + 18220
  ∧ ef m (fp + 18225) = ef m (cell m (fp + 18219)) * ef m (cell m (fp + 18014))
  ∧ ef m (fp + 18230) = ef m (fp + 18005) + ef m (fp + 18225)
  ∧ cell m (cell m (fp + 18235) + 2) = cell m (fp + 15803)
  ∧ cell m (cell m (fp + 18235) + 3) = cell m (fp + 18012)
  ∧ cell m (cell m (fp + 18235) + 4) = 19
  ∧ NextMle m 19 (cell m (cell m (fp + 18235) + 2)) (cell m (cell m (fp + 18235) + 3)) (cell m (cell m (fp + 18235) + 5))
  ∧ cell m (cell m (fp + 18235) + 5) = cell m (fp + 18236)
  ∧ cell m (fp + 18237) = fp + 18238
  ∧ ef m (fp + 18238) = extVal m ExtensionOp.dotProduct false (cell m (fp + 16580)) (cell m (fp + 18011)) 0 2
  ∧ ef m (fp + 18243) = ef m (cell m (fp + 18237)) * ef m (cell m (fp + 18236))
  ∧ ef m (fp + 18248) = ef m (fp + 18230) + ef m (fp + 18243)
  ∧ cell m (cell m (fp + 18253) + 2) = cell m (fp + 15803)
  ∧ cell m (cell m (fp + 18253) + 3) = cell m (fp + 18012)
  ∧ cell m (cell m (fp + 18253) + 4) = 19
  ∧ ef m (cell m (cell m (fp + 18253) + 5)) = eqProd m false (cell m (cell m (fp + 18253) + 2)) (cell m (cell m (fp + 18253) + 3)) 19
  ∧ cell m (cell m (fp + 18253) + 5) = cell m (fp + 18254)
  ∧ cell m (fp + 18255) = fp + 18256
  ∧ ef m (fp + 18256) = extVal m ExtensionOp.dotProduct false (cell m (fp + 16599)) (cell m (fp + 18011)) 0 20
  ∧ ef m (fp + 18261) = ef m (cell m (fp + 18255)) * ef m (cell m (fp + 18254))
  ∧ ef m (fp + 18266) = ef m (fp + 18248) + ef m (fp + 18261)

def Ext.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 18271) + 2) = 50
  ∧ cell m (cell m (fp + 18271) + 3) = 7
  ∧ cell m (cell m (fp + 18271) + 4) = cell m (fp + 17873)
  ∧ Columns.Spec m 5 28 (cell m (fp + 18271))
  ∧ cell m (cell m (fp + 18271) + 5) = cell m (fp + 18272)
  ∧ cell m (fp + 18273) = cell m (fp + 17873) + 35
  ∧ cell m (cell m (fp + 18274) + 2) = cell m (fp + 9856)
  ∧ cell m (cell m (fp + 18274) + 3) = cell m (fp + 18273)
  ∧ cell m (cell m (fp + 18274) + 4) = 18
  ∧ ef m (cell m (cell m (fp + 18274) + 5)) = eqProd m false (cell m (cell m (fp + 18274) + 2)) (cell m (cell m (fp + 18274) + 3)) 18
  ∧ cell m (cell m (fp + 18274) + 5) = cell m (fp + 18275)
  ∧ Accumulated m (cell m (fp + 18272)) (MaskedStart.cursors m fp 16621 16652 17)
      Reader.extIndices (ef m (cell m (fp + 28))) (ef m (fp + 18471))
  ∧ cell m (fp + 18470) = fp + 18471
  ∧ ef m (fp + 18476) = ef m (cell m (fp + 18470)) * ef m (cell m (fp + 18275))
  ∧ ef m (fp + 18481) = ef m (fp + 18266) + ef m (fp + 18476)
  ∧ cell m (cell m (fp + 18486) + 2) = cell m (fp + 15803)
  ∧ cell m (cell m (fp + 18486) + 3) = cell m (fp + 18273)
  ∧ cell m (cell m (fp + 18486) + 4) = 18
  ∧ NextMle m 18 (cell m (cell m (fp + 18486) + 2)) (cell m (cell m (fp + 18486) + 3)) (cell m (cell m (fp + 18486) + 5))
  ∧ cell m (cell m (fp + 18486) + 5) = cell m (fp + 18487)
  ∧ cell m (fp + 18488) = fp + 18489
  ∧ ef m (fp + 18489) = extVal m ExtensionOp.dotProduct false (cell m (fp + 17009)) (cell m (fp + 18272)) 0 13
  ∧ ef m (fp + 18494) = ef m (cell m (fp + 18488)) * ef m (cell m (fp + 18487))
  ∧ ef m (fp + 18499) = ef m (fp + 18481) + ef m (fp + 18494)
  ∧ cell m (cell m (fp + 18504) + 2) = cell m (fp + 15803)
  ∧ cell m (cell m (fp + 18504) + 3) = cell m (fp + 18273)
  ∧ cell m (cell m (fp + 18504) + 4) = 18
  ∧ ef m (cell m (cell m (fp + 18504) + 5)) = eqProd m false (cell m (cell m (fp + 18504) + 2)) (cell m (cell m (fp + 18504) + 3)) 18
  ∧ cell m (cell m (fp + 18504) + 5) = cell m (fp + 18505)
  ∧ cell m (fp + 18506) = fp + 18507
  ∧ ef m (fp + 18507) = extVal m ExtensionOp.dotProduct false (cell m (fp + 17028)) (cell m (fp + 18272)) 0 29
  ∧ ef m (fp + 18512) = ef m (cell m (fp + 18506)) * ef m (cell m (fp + 18505))
  ∧ ef m (fp + 18517) = ef m (fp + 18499) + ef m (fp + 18512)

def Perm.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 18522) + 2) = 632
  ∧ cell m (cell m (fp + 18522) + 3) = 10
  ∧ cell m (cell m (fp + 18522) + 4) = cell m (fp + 17873)
  ∧ Columns.Spec m 7 109 (cell m (fp + 18522))
  ∧ cell m (cell m (fp + 18522) + 5) = cell m (fp + 18523)
  ∧ cell m (fp + 18524) = cell m (fp + 17873) + 50
  ∧ cell m (cell m (fp + 18525) + 2) = cell m (fp + 9857)
  ∧ cell m (cell m (fp + 18525) + 3) = cell m (fp + 18524)
  ∧ cell m (cell m (fp + 18525) + 4) = 15
  ∧ ef m (cell m (cell m (fp + 18525) + 5)) = eqProd m false (cell m (cell m (fp + 18525) + 2)) (cell m (cell m (fp + 18525) + 3)) 15
  ∧ cell m (cell m (fp + 18525) + 5) = cell m (fp + 18526)
  ∧ Accumulated m (cell m (fp + 18523)) (MaskedStart.cursors m fp 17050 17081 35)
      Reader.permIndices (ef m (cell m (fp + 28))) (ef m (fp + 18920))
  ∧ cell m (fp + 18919) = fp + 18920
  ∧ ef m (fp + 18925) = ef m (cell m (fp + 18919)) * ef m (cell m (fp + 18526))
  ∧ ef m (fp + 18930) = ef m (fp + 18517) + ef m (fp + 18925)
  ∧ cell m (cell m (fp + 18935) + 2) = cell m (fp + 15803)
  ∧ cell m (cell m (fp + 18935) + 3) = cell m (fp + 18524)
  ∧ cell m (cell m (fp + 18935) + 4) = 15
  ∧ ef m (cell m (cell m (fp + 18935) + 5)) = eqProd m false (cell m (cell m (fp + 18935) + 2)) (cell m (cell m (fp + 18935) + 3)) 15
  ∧ cell m (cell m (fp + 18935) + 5) = cell m (fp + 18936)
  ∧ cell m (fp + 18937) = fp + 18938
  ∧ ef m (fp + 18938) = extVal m ExtensionOp.dotProduct false (cell m (fp + 17816)) (cell m (fp + 18523)) 0 110
  ∧ ef m (fp + 18943) = ef m (cell m (fp + 18937)) * ef m (cell m (fp + 18936))
  ∧ cell m (fp + 18948) = fp + 18949
  ∧ ef m (fp + 18949) = ef m (fp + 18930) + ef m (fp + 18943)
  ∧ cell m (fp + 18954) = fp + 18955
  ∧ ef m (fp + 18955) = ef m (cell m (fp + 18948)) * ef m (cell m (fp + 17875))
  ∧ ef m (cell m (fp + 17876)) = ef m (cell m (fp + 18954)) * ef m 32

structure Checked (π : List F → List F) (m : Memory) (fp : F) : Prop where
  inputs : MaskedStart.Checked π m fp
  call : PadWeights.Call.Post π m fp
  globals : Global.Post π m fp
  exec : Exec.Post π m fp
  ext : Ext.Post π m fp
  perm : Perm.Post π m fp

end ZkGuest.MaskedEnd
