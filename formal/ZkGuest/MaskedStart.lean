module

public import ZkGuest.MaskedAir
public import ZkGuest.ReaderStackTerms

@[expose] public section

/-! The caller accumulates the values and their mask corrections in parallel. For the sparse columns each step uses one consecutive power in both sums. -/

namespace ZkGuest.MaskedStart

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def cursors (m : Memory) (fp : F) (first next n : ℕ) :=
  cell m (fp + natToF first) ::
    (List.range n).map fun i => cell m (fp + natToF (next + 21 * i))

inductive Products (m : Memory) (fp : F) : F → EF → EF → List ℕ → List F → F → EF → EF → Prop where
  | nil {p c w} : Products m fp p c w [] [] p c w
  | step {p q i a b c w u v keys ps last x y}
      (term : a = Reader.fieldAt m fp i * ef m p)
      (sum : u = a + c)
      (weight : b = Reader.fieldAt m fp (i + 330) * ef m p)
      (mask : v = b + w)
      (next : q = p + 5)
      (rest : Products m fp q u v keys ps last x y) :
      Products m fp p c w (i :: keys) (p :: ps) last x y

def Start.Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (fp + 16050) = fp + 16051
  ∧ Pos permute m (cell m (fp + 16016)) 8 (fp + 16051) false none true
  ∧ cell m (cell m (fp + 16016) + 16) = cell m (fp + 16068)
  ∧ cell m (fp + 16067) = cell m (fp + 16068)
  ∧ cell m (fp + 16069) = cell m (fp + 16050) + 8
  ∧ cell m (cell m (fp + 16070) + 2) = cell m (fp + 16069)
  ∧ Powers m 256 (cell m (cell m (fp + 16070) + 2)) (cell m (cell m (fp + 16070) + 3))
  ∧ cell m (cell m (fp + 16070) + 3) = cell m (fp + 16071)
  ∧ cell m (fp + 16072) = fp + 16073
  ∧ ef m (fp + 16073) = ef m (cell m (fp + 9558)) * ef m (cell m (fp + 16071))
  ∧ ef m (fp + 16078) = ef m (cell m (fp + 16072)) + ef m (cell m (fp + 28))
  ∧ cell m (fp + 16083) = fp + 16084
  ∧ ef m (fp + 16084) = ef m (cell m (fp + 9560)) * ef m (cell m (fp + 16071))
  ∧ ef m (fp + 16089) = ef m (cell m (fp + 16083)) + ef m (cell m (fp + 28))
  ∧ cell m (fp + 16094) = cell m (fp + 16071) + 5
  ∧ ef m (fp + 16095) = ef m (cell m (fp + 9552)) * ef m (cell m (fp + 16094))
  ∧ ef m (fp + 16100) = ef m (fp + 16095) + ef m (fp + 16078)
  ∧ ef m (fp + 16105) = ef m (cell m (fp + 9554)) * ef m (cell m (fp + 16094))
  ∧ ef m (fp + 16110) = ef m (fp + 16105) + ef m (fp + 16089)
  ∧ cell m (fp + 16115) = cell m (fp + 16094) + 5
  ∧ ef m (fp + 16116) = ef m (cell m (fp + 16010)) * ef m (cell m (fp + 16115))
  ∧ ef m (fp + 16121) = ef m (fp + 16116) + ef m (fp + 16100)
  ∧ cell m (fp + 16126) = cell m (fp + 16115) + 5
  ∧ ef m (fp + 16127) = ef m (cell m (fp + 9764)) * ef m (cell m (fp + 16126))
  ∧ ef m (fp + 16132) = ef m (fp + 16127) + ef m (fp + 16121)
  ∧ ef m (fp + 16137) = ef m (cell m (fp + 9766)) * ef m (cell m (fp + 16126))
  ∧ ef m (fp + 16142) = ef m (fp + 16137) + ef m (fp + 16110)
  ∧ cell m (fp + 16147) = cell m (fp + 16126) + 5
  ∧ cell m (fp + 16148) = fp + 16149
  ∧ 0 = cell m (fp + 16149)
  ∧ 0 = cell m (fp + 16150)
  ∧ 0 = cell m (fp + 16151)
  ∧ 0 = cell m (fp + 16152)
  ∧ 0 = cell m (fp + 16153)
  ∧ ef m (fp + 16154) = ef m (cell m (fp + 16148)) * ef m (cell m (fp + 16147))
  ∧ ef m (fp + 16159) = ef m (fp + 16154) + ef m (fp + 16132)
  ∧ cell m (fp + 16164) = cell m (fp + 16147) + 5
  ∧ cell m (fp + 16165) = fp + 16166
  ∧ 131071 = cell m (fp + 16166)
  ∧ 0 = cell m (fp + 16167)
  ∧ 0 = cell m (fp + 16168)
  ∧ 0 = cell m (fp + 16169)
  ∧ 0 = cell m (fp + 16170)
  ∧ ef m (fp + 16171) = ef m (cell m (fp + 16165)) * ef m (cell m (fp + 16164))
  ∧ ef m (fp + 16176) = ef m (fp + 16171) + ef m (fp + 16159)

def Exec.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  cell m (fp + 16181) = cell m (fp + 16164) + 5 ∧
  Products m fp (cell m (fp + 16181)) (ef m (fp + 16176)) (ef m (fp + 16142))
    (Reader.execIndices.map (9858 + ·)) (cursors m fp 16181 16202 18)
    (cell m (fp + 16559) + 5) (ef m (fp + 16565)) (ef m (fp + 16575))

def ExecAir.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (fp + 16580) = cell m (fp + 16559) + 5
  ∧ cell m (fp + 16581) = cell m (fp + 123) + 7920
  ∧ cell m (fp + 16582) = cell m (fp + 15912) + 100
  ∧ ef m (fp + 16583) = extVal m ExtensionOp.dotProduct false (cell m (fp + 16582)) (cell m (fp + 16580)) 0 2
  ∧ ef m (fp + 16588) = ef m (fp + 16565) + ef m (fp + 16583)
  ∧ cell m (fp + 16593) = cell m (fp + 16581) + 100
  ∧ ef m (fp + 16594) = extVal m ExtensionOp.dotProduct false (cell m (fp + 16593)) (cell m (fp + 16580)) 0 2
  ∧ cell m (fp + 16599) = cell m (fp + 16580) + 10
  ∧ ef m (fp + 16600) = extVal m ExtensionOp.dotProduct false (cell m (fp + 15912)) (cell m (fp + 16599)) 0 20
  ∧ ef m (fp + 16605) = ef m (fp + 16588) + ef m (fp + 16600)
  ∧ ef m (fp + 16610) = extVal m ExtensionOp.dotProduct false (cell m (fp + 16581)) (cell m (fp + 16599)) 0 20
  ∧ cell m (fp + 16615) = fp + 16616
  ∧ ef m (fp + 16616) = ef m (fp + 16594) + ef m (fp + 16610)
  ∧ cell m (fp + 16621) = cell m (fp + 16599) + 100
  ∧ ef m (fp + 16622) = ef m (cell m (fp + 15909)) * ef m (cell m (fp + 16615))
  ∧ ef m (fp + 16627) = ef m (fp + 16575) + ef m (fp + 16622)

def Ext.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  Products m fp (cell m (fp + 16621)) (ef m (fp + 16605)) (ef m (fp + 16627))
    (Reader.extIndices.map (9968 + ·)) (cursors m fp 16621 16652 17)
    (cell m (fp + 16988) + 5) (ef m (fp + 16994)) (ef m (fp + 17004))

def ExtAir.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (fp + 17009) = cell m (fp + 16988) + 5
  ∧ cell m (fp + 17010) = cell m (fp + 123) + 8030
  ∧ cell m (fp + 17011) = cell m (fp + 15937) + 145
  ∧ ef m (fp + 17012) = extVal m ExtensionOp.dotProduct false (cell m (fp + 17011)) (cell m (fp + 17009)) 0 13
  ∧ ef m (fp + 17017) = ef m (fp + 16994) + ef m (fp + 17012)
  ∧ cell m (fp + 17022) = cell m (fp + 17010) + 145
  ∧ ef m (fp + 17023) = extVal m ExtensionOp.dotProduct false (cell m (fp + 17022)) (cell m (fp + 17009)) 0 13
  ∧ cell m (fp + 17028) = cell m (fp + 17009) + 65
  ∧ ef m (fp + 17029) = extVal m ExtensionOp.dotProduct false (cell m (fp + 15937)) (cell m (fp + 17028)) 0 29
  ∧ ef m (fp + 17034) = ef m (fp + 17017) + ef m (fp + 17029)
  ∧ ef m (fp + 17039) = extVal m ExtensionOp.dotProduct false (cell m (fp + 17010)) (cell m (fp + 17028)) 0 29
  ∧ cell m (fp + 17044) = fp + 17045
  ∧ ef m (fp + 17045) = ef m (fp + 17023) + ef m (fp + 17039)
  ∧ cell m (fp + 17050) = cell m (fp + 17028) + 145
  ∧ ef m (fp + 17051) = ef m (cell m (fp + 15909)) * ef m (cell m (fp + 17044))
  ∧ ef m (fp + 17056) = ef m (fp + 17004) + ef m (fp + 17051)

def Perm.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  Products m fp (cell m (fp + 17050)) (ef m (fp + 17034)) (ef m (fp + 17056))
    (Reader.permIndices.map (10078 + ·)) (cursors m fp 17050 17081 35)
    (cell m (fp + 17795) + 5) (ef m (fp + 17801)) (ef m (fp + 17811))

def PermAir.Post (_permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (fp + 17816) = cell m (fp + 17795) + 5
  ∧ cell m (fp + 17817) = cell m (fp + 123) + 8240
  ∧ ef m (fp + 17818) = extVal m ExtensionOp.dotProduct false (cell m (fp + 15961)) (cell m (fp + 17816)) 0 110
  ∧ ef m (fp + 17823) = ef m (fp + 17801) + ef m (fp + 17818)
  ∧ cell m (fp + 17828) = fp + 17829
  ∧ ef m (fp + 17829) = extVal m ExtensionOp.dotProduct false (cell m (fp + 17817)) (cell m (fp + 17816)) 0 110
  ∧ cell m (fp + 17834) = fp + 17835
  ∧ ef m (fp + 17835) = ef m (cell m (fp + 28)) + ef m (cell m (fp + 17828))
  ∧ cell m (fp + 17840) = cell m (fp + 17816) + 550
  ∧ ef m (fp + 17841) = ef m (cell m (fp + 15909)) * ef m (cell m (fp + 17834))
  ∧ ef m (fp + 17846) = ef m (fp + 17811) + ef m (fp + 17841)
  ∧ ef m (fp + 17851) = ef m (cell m (fp + 17840)) * ef m (cell m (fp + 16038))
  ∧ cell m (fp + 17856) = fp + 17857
  ∧ ef m (fp + 17823) = ef m (fp + 17851) + ef m (fp + 17857)
  ∧ ef m (fp + 17862) = ef m (cell m (fp + 17840)) * ef m (cell m (fp + 16044))
  ∧ cell m (fp + 17867) = fp + 17868
  ∧ ef m (fp + 17846) = ef m (fp + 17862) + ef m (fp + 17868)

structure Checked (π : List F → List F) (m : Memory) (fp : F) : Prop where
  air : MaskedAir.Checked π m fp
  start : Start.Post π m fp
  exec : Exec.Post π m fp
  execAir : ExecAir.Post π m fp
  ext : Ext.Post π m fp
  extAir : ExtAir.Post π m fp
  perm : Perm.Post π m fp
  permAir : PermAir.Post π m fp

end ZkGuest.MaskedStart
