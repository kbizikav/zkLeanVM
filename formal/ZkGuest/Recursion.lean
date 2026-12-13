module

public import ZkGuest.Gkr
public import ZkGuest.Piop
public import ZkGuest.Params

@[expose] public section

/-!
# `recursion`, in parts

The terminal node's verifier of the proof system (recursion.py) is one long run in one frame.
It is read in parts (`tools/gen_guest.py`, `recursion`), each from where the last ends, and
what a part leaves is what the run knows there, as it is: the facts of its instructions and
what its calls say, of the frame's cells (`Post`, written from the run by
`tools/lemma_skel.py --post`). The memory is written once, so the parts' facts all hold where
the function returns.
-/

namespace ZkGuest

open ZkStatement ZkLeanVM ZkLeanVM.Guest

variable (permute : List F → List F) (m : Memory)

namespace Rec1

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (fp + 7) = fp + 8
    ∧ ef m (cell m (fp + 3)) = ef m (cell m (fp + 7)) * ef m 32
    ∧ cell m (fp + 25) = cell m (fp + 7) + 3
    ∧ cell m (fp + 26) = cell m (fp + 3) + 3
    ∧ ef m (cell m (fp + 26)) = ef m (cell m (fp + 25)) * ef m 32
    ∧ cell m (fp + 27) = cell m (fp + 7) + 8
    ∧ 8 = cell m (fp + 28)
    ∧ 8 = cell m (fp + 29)
    ∧ ef m (cell m (fp + 29)) = ef m (cell m (fp + 27)) * ef m 32
    ∧ cell m (fp + 30) = cell m (fp + 27) + 3
    ∧ 8 = cell m (fp + 31)
    ∧ ef m (cell m (fp + 31)) = ef m (cell m (fp + 30)) * ef m 32
    ∧ cell m (fp + 24) = cell m (fp + 6)
    ∧ cell m (cell m (fp + 33) + 2) = cell m (fp + 7)
    ∧ cell m (cell m (fp + 33) + 3) = cell m (fp + 2)
    ∧ Observe.Spec permute m (cell m (fp + 33))
    ∧ cell m (cell m (fp + 33) + 4) = cell m (fp + 32)
    ∧ cell m (cell m (fp + 35) + 2) = cell m (fp + 32)
    ∧ Received permute m 1 (cell m (cell m (fp + 35) + 2)) (cell m (cell m (fp + 35) + 3)) (cell m (cell m (fp + 35) + 4))
    ∧ cell m (cell m (fp + 35) + 3) = cell m (fp + 34)
    ∧ cell m (cell m (fp + 35) + 4) = cell m (fp + 36)
    ∧ cell m (cell m (fp + 36) + 5) = 0
    ∧ cell m (cell m (fp + 36) + 6) = 0
    ∧ cell m (cell m (fp + 36) + 7) = 0
    ∧ cell m (cell m (fp + 36)) = 4
    ∧ cell m (cell m (fp + 36) + 1) = 19
    ∧ cell m (cell m (fp + 36) + 2) = 18
    ∧ cell m (cell m (fp + 36) + 3) = 17
    ∧ cell m (cell m (fp + 36) + 4) = 14
    ∧ cell m (cell m (fp + 37) + 2) = 4
    ∧ cell m (cell m (fp + 37) + 3) = 24
    ∧ Listed m ([1, 1, 1, 1, 1]) (cell m (cell m (fp + 37) + 4))
    ∧ cell m (cell m (fp + 37) + 4) = cell m (fp + 38)
    ∧ cell m (cell m (fp + 38)) = cell m (fp + 39)
    ∧ cell m (cell m (fp + 41) + 2) = cell m (fp + 34)
    ∧ cell m (cell m (fp + 41) + 3) = cell m (fp + 39)
    ∧ Committed permute m 1 (cell m (cell m (fp + 41) + 2)) (cell m (cell m (fp + 41) + 4)) (cell m (cell m (fp + 41) + 5)) (cell m (cell m (fp + 41) + 6)) (cell m (cell m (fp + 41) + 7))
    ∧ cell m (cell m (fp + 41) + 4) = cell m (fp + 40)
    ∧ cell m (cell m (fp + 41) + 5) = cell m (fp + 42)
    ∧ cell m (cell m (fp + 41) + 6) = cell m (fp + 43)
    ∧ cell m (cell m (fp + 41) + 7) = cell m (fp + 44)
    ∧ cell m (fp + 45) = cell m (fp + 40) + 8
    ∧ cell m (fp + 46) = fp + 47
    ∧ Pos permute m (cell m (fp + 40)) 8 (fp + 47) false none true
    ∧ cell m (cell m (fp + 40) + 16) = cell m (fp + 64)
    ∧ cell m (fp + 63) = cell m (fp + 64)
    ∧ cell m (cell m (fp + 65) + 2) = cell m (fp + 46)
    ∧ Sampled permute m 3 (cell m (cell m (fp + 65) + 2)) (cell m (cell m (fp + 65) + 3)) (cell m (cell m (fp + 65) + 4))
    ∧ cell m (cell m (fp + 65) + 3) = cell m (fp + 66)
    ∧ cell m (cell m (fp + 65) + 4) = cell m (fp + 67)
    ∧ cell m (cell m (fp + 68) + 2) = cell m (fp + 67)
    ∧ EqTable m 4 (cell m (cell m (fp + 68) + 2)) (cell m (cell m (fp + 68) + 3))
    ∧ cell m (cell m (fp + 68) + 3) = cell m (fp + 69)
    ∧ cell m (cell m (fp + 71) + 2) = cell m (fp + 66)
    ∧ cell m (cell m (fp + 71) + 3) = 23
    ∧ Gkr.Spec permute m (cell m (fp + 71))
    ∧ cell m (cell m (fp + 71) + 4) = cell m (fp + 70)
    ∧ cell m (cell m (fp + 71) + 5) = cell m (fp + 72)
    ∧ cell m (cell m (fp + 71) + 6) = cell m (fp + 73)
    ∧ cell m (cell m (fp + 71) + 7) = cell m (fp + 74)
    ∧ cell m (cell m (fp + 71) + 8) = cell m (fp + 75)
    ∧ 8 = cell m (fp + 76)
    ∧ ef m (cell m (fp + 76)) = ef m (cell m (fp + 72)) * ef m 32
    ∧ cell m (cell m (fp + 77) + 2) = 0
    ∧ cell m (cell m (fp + 77) + 3) = 4
    ∧ cell m (cell m (fp + 77) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 77))
    ∧ cell m (cell m (fp + 77) + 5) = cell m (fp + 78)
    ∧ cell m (cell m (fp + 79) + 2) = cell m (fp + 70)
    ∧ Received permute m 1 (cell m (cell m (fp + 79) + 2)) (cell m (cell m (fp + 79) + 3)) (cell m (cell m (fp + 79) + 4))
    ∧ cell m (cell m (fp + 79) + 3) = cell m (fp + 80)
    ∧ cell m (cell m (fp + 79) + 4) = cell m (fp + 81)
    ∧ cell m (cell m (fp + 81) + 5) = 0
    ∧ cell m (cell m (fp + 81) + 6) = 0
    ∧ cell m (cell m (fp + 81) + 7) = 0
    ∧ cell m (cell m (fp + 82) + 2) = cell m (fp + 80)
    ∧ Received permute m 1 (cell m (cell m (fp + 82) + 2)) (cell m (cell m (fp + 82) + 3)) (cell m (cell m (fp + 82) + 4))
    ∧ cell m (cell m (fp + 82) + 3) = cell m (fp + 83)
    ∧ cell m (cell m (fp + 82) + 4) = cell m (fp + 84)
    ∧ cell m (cell m (fp + 84) + 5) = 0
    ∧ cell m (cell m (fp + 84) + 6) = 0
    ∧ cell m (cell m (fp + 84) + 7) = 0
    ∧ ef m (fp + 85) = ef m (cell m (fp + 78)) * ef m (cell m (fp + 81))
    ∧ 8 = cell m (fp + 95)
    ∧ ef m (cell m (fp + 95)) = ef m (fp + 85) + ef m (fp + 90)
    ∧ cell m (fp + 96) = cell m (fp + 73) + 20
    ∧ cell m (cell m (fp + 97) + 2) = cell m (fp + 96)
    ∧ cell m (cell m (fp + 97) + 3) = 19
    ∧ MleIota.Spec m (cell m (fp + 97))
    ∧ cell m (cell m (fp + 97) + 4) = cell m (fp + 98)
    ∧ cell m (cell m (fp + 99) + 2) = 1
    ∧ cell m (cell m (fp + 99) + 3) = cell m (fp + 98)
    ∧ cell m (cell m (fp + 99) + 4) = cell m (fp + 84)
    ∧ cell m (cell m (fp + 99) + 5) = cell m (fp + 69)
    ∧ Fingerprint.Spec m (cell m (fp + 99))
    ∧ cell m (cell m (fp + 99) + 6) = cell m (fp + 100)
    ∧ cell m (fp + 101) = fp + 102
    ∧ ef m (cell m (fp + 45)) = ef m (cell m (fp + 100)) + ef m (cell m (fp + 101))
    ∧ ef m (fp + 107) = ef m (cell m (fp + 78)) * ef m (cell m (fp + 101))
    ∧ 38 = cell m (fp + 113)
    ∧ 524288 = cell m (fp + 112)
    ∧ cell m (fp + 115) = cell m (fp + 73) + 30
    ∧ cell m (fp + 112) = 131072 * cell m (fp + 116)
    ∧ cell m (cell m (fp + 117) + 2) = cell m (fp + 116)
    ∧ cell m (cell m (fp + 117) + 3) = 6
    ∧ cell m (cell m (fp + 117) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 117))
    ∧ cell m (cell m (fp + 117) + 5) = cell m (fp + 118)
    ∧ 36 = cell m (fp + 120)
    ∧ 262144 = cell m (fp + 119)
    ∧ cell m (fp + 112) = cell m (fp + 122) * cell m (fp + 119)
    ∧ cell m (cell m (fp + 123) + 2) = cell m (fp + 122)
    ∧ cell m (cell m (fp + 123) + 3) = 5
    ∧ cell m (cell m (fp + 123) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 123))
    ∧ cell m (cell m (fp + 123) + 5) = cell m (fp + 124)
    ∧ cell m (fp + 4) = fp + 125
    ∧ ef m (fp + 125) = ef m (cell m (fp + 115)) * ef m 32
    ∧ cell m (fp + 237) = cell m (fp + 115) + 5
    ∧ ef m (fp + 130) = ef m (cell m (fp + 237)) * ef m 32
    ∧ cell m (fp + 238) = cell m (fp + 115) + 10
    ∧ ef m (fp + 135) = ef m (cell m (fp + 238)) * ef m 32
    ∧ cell m (fp + 239) = cell m (fp + 115) + 15
    ∧ ef m (fp + 140) = ef m (cell m (fp + 239)) * ef m 32
    ∧ cell m (fp + 240) = cell m (fp + 115) + 20
    ∧ ef m (fp + 145) = ef m (cell m (fp + 240)) * ef m 32
    ∧ cell m (fp + 241) = cell m (fp + 115) + 25
    ∧ ef m (fp + 150) = ef m (cell m (fp + 241)) * ef m 32
    ∧ cell m (fp + 242) = cell m (fp + 115) + 30
    ∧ ef m (fp + 155) = ef m (cell m (fp + 242)) * ef m 32
    ∧ cell m (fp + 243) = cell m (fp + 115) + 35
    ∧ ef m (fp + 160) = ef m (cell m (fp + 243)) * ef m 32
    ∧ cell m (fp + 244) = cell m (fp + 115) + 40
    ∧ ef m (fp + 165) = ef m (cell m (fp + 244)) * ef m 32
    ∧ cell m (fp + 245) = cell m (fp + 115) + 45
    ∧ ef m (fp + 170) = ef m (cell m (fp + 245)) * ef m 32
    ∧ cell m (fp + 246) = cell m (fp + 115) + 50
    ∧ ef m (fp + 175) = ef m (cell m (fp + 246)) * ef m 32
    ∧ cell m (fp + 247) = cell m (fp + 115) + 55
    ∧ ef m (fp + 180) = ef m (cell m (fp + 247)) * ef m 32
    ∧ cell m (fp + 248) = cell m (fp + 115) + 60
    ∧ ef m (fp + 185) = ef m (cell m (fp + 248)) * ef m 32
    ∧ cell m (fp + 249) = cell m (fp + 115) + 65
    ∧ ef m (fp + 190) = ef m (cell m (fp + 249)) * ef m 32
    ∧ cell m (fp + 250) = cell m (fp + 115) + 70
    ∧ ef m (fp + 195) = ef m (cell m (fp + 250)) * ef m 32
    ∧ cell m (fp + 251) = cell m (fp + 115) + 75
    ∧ ef m (fp + 200) = ef m (cell m (fp + 251)) * ef m 32
    ∧ cell m (fp + 252) = cell m (fp + 115) + 80
    ∧ ef m (fp + 205) = ef m (cell m (fp + 252)) * ef m 32
    ∧ ef m (fp + 210) = ef m (cell m (fp + 67)) * ef m 32
    ∧ cell m (fp + 253) = cell m (fp + 67) + 5
    ∧ ef m (fp + 215) = ef m (cell m (fp + 253)) * ef m 32
    ∧ cell m (fp + 254) = cell m (fp + 67) + 10
    ∧ ef m (fp + 220) = ef m (cell m (fp + 254)) * ef m 32
    ∧ cell m (fp + 255) = cell m (fp + 67) + 15
    ∧ ef m (fp + 225) = ef m (cell m (fp + 255)) * ef m 32
    ∧ 0 = cell m (fp + 235)
    ∧ 0 = cell m (fp + 236)
    ∧ cell m (cell m (fp + 256) + 2) = cell m (fp + 83)
    ∧ Received permute m 1 (cell m (cell m (fp + 256) + 2)) (cell m (cell m (fp + 256) + 3)) (cell m (cell m (fp + 256) + 4))

end Rec1

namespace Rec2

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 256) + 3) = cell m (fp + 257)
    ∧ cell m (cell m (fp + 256) + 4) = cell m (fp + 258)
    ∧ cell m (cell m (fp + 258) + 5) = 0
    ∧ cell m (cell m (fp + 258) + 6) = 0
    ∧ cell m (cell m (fp + 258) + 7) = 0
    ∧ ef m (fp + 259) = ef m (cell m (fp + 118)) * ef m (cell m (fp + 258))
    ∧ ef m (fp + 90) = ef m (fp + 259) + ef m (fp + 264)
    ∧ cell m (cell m (fp + 269) + 2) = cell m (fp + 115)
    ∧ cell m (cell m (fp + 269) + 3) = 17
    ∧ MleIota.Spec m (cell m (fp + 269))
    ∧ cell m (cell m (fp + 269) + 4) = cell m (fp + 270)
    ∧ cell m (fp + 271) = cell m (fp + 69) + 60
    ∧ ef m (fp + 272) = ef m (cell m (fp + 270)) * ef m (cell m (fp + 271))
    ∧ cell m (fp + 277) = cell m (fp + 69) + 75
    ∧ cell m (fp + 278) = fp + 279
    ∧ 2 = cell m (fp + 279)
    ∧ ef m (fp + 280) = EF.ofBase (cell m (cell m (fp + 278))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 285) = ef m (fp + 272) + ef m (fp + 280)
    ∧ ef m (fp + 290) = ef m (fp + 230) + ef m (fp + 285)
    ∧ cell m (fp + 295) = fp + 296
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 290) + ef m (fp + 296)
    ∧ ef m (fp + 301) = ef m (cell m (fp + 118)) * ef m (cell m (fp + 295))
    ∧ ef m (fp + 306) = ef m (fp + 107) + ef m (fp + 301)
    ∧ cell m (fp + 312) = cell m (fp + 73) + 25
    ∧ cell m (cell m (fp + 313) + 2) = cell m (fp + 312)
    ∧ cell m (cell m (fp + 313) + 3) = 18
    ∧ ZerosPow2.Spec m 17 (cell m (fp + 313))
    ∧ cell m (cell m (fp + 313) + 4) = cell m (fp + 311)
    ∧ ef m (fp + 314) = ef m (cell m (fp + 124)) * ef m (cell m (fp + 311))
    ∧ ef m (fp + 319) = ef m (fp + 306) + ef m (fp + 314)
    ∧ cell m (fp + 324) = fp + 325
    ∧ cell m (fp + 355) = cell m (fp + 312)
    ∧ cell m (cell m (fp + 1348) + 2) = 3
    ∧ cell m (cell m (fp + 1348) + 3) = 5
    ∧ cell m (cell m (fp + 1348) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1348))
    ∧ cell m (cell m (fp + 1348) + 5) = cell m (fp + 1349)
    ∧ cell m (cell m (fp + 1350) + 2) = cell m (fp + 257)
    ∧ Received permute m 1 (cell m (cell m (fp + 1350) + 2)) (cell m (cell m (fp + 1350) + 3)) (cell m (cell m (fp + 1350) + 4))
    ∧ cell m (cell m (fp + 1350) + 3) = cell m (fp + 1351)
    ∧ cell m (cell m (fp + 1350) + 4) = cell m (fp + 1352)
    ∧ cell m (cell m (fp + 1352) + 5) = 0
    ∧ cell m (cell m (fp + 1352) + 6) = 0
    ∧ cell m (cell m (fp + 1352) + 7) = 0
    ∧ ef m (fp + 1353) = ef m (cell m (fp + 1349)) * ef m (cell m (fp + 1352))
    ∧ cell m (fp + 1358) = fp + 1359
    ∧ ef m (fp + 1359) = ef m (fp + 264) + ef m (fp + 1353)
    ∧ cell m (cell m (fp + 1364) + 2) = cell m (fp + 1351)
    ∧ Received permute m 1 (cell m (cell m (fp + 1364) + 2)) (cell m (cell m (fp + 1364) + 3)) (cell m (cell m (fp + 1364) + 4))
    ∧ cell m (cell m (fp + 1364) + 3) = cell m (fp + 1365)
    ∧ cell m (cell m (fp + 1364) + 4) = cell m (fp + 1366)
    ∧ cell m (cell m (fp + 1366) + 5) = 0
    ∧ cell m (cell m (fp + 1366) + 6) = 0
    ∧ cell m (cell m (fp + 1366) + 7) = 0
    ∧ ef m (fp + 1367) = ef m (cell m (fp + 1349)) * ef m (cell m (fp + 1366))
    ∧ ef m (fp + 1372) = ef m (fp + 319) + ef m (fp + 1367)
    ∧ ef m (fp + 325) = ef m (cell m (fp + 1352)) * ef m 32
    ∧ ef m (fp + 340) = ef m (cell m (fp + 1366)) * ef m 32
    ∧ cell m (cell m (fp + 1377) + 2) = cell m (fp + 1365)
    ∧ Received permute m 9 (cell m (cell m (fp + 1377) + 2)) (cell m (cell m (fp + 1377) + 3)) (cell m (cell m (fp + 1377) + 4))
    ∧ cell m (cell m (fp + 1377) + 3) = cell m (fp + 1378)
    ∧ cell m (cell m (fp + 1377) + 4) = cell m (fp + 1379)
    ∧ cell m (cell m (fp + 1379) + 65) = 0
    ∧ cell m (cell m (fp + 1379) + 66) = 0
    ∧ cell m (cell m (fp + 1379) + 67) = 0
    ∧ cell m (cell m (fp + 1379) + 68) = 0
    ∧ cell m (cell m (fp + 1379) + 69) = 0
    ∧ cell m (cell m (fp + 1379) + 70) = 0
    ∧ cell m (cell m (fp + 1379) + 71) = 0
    ∧ cell m (fp + 366) = cell m (fp + 1379)
    ∧ cell m (fp + 367) = cell m (fp + 1379) + 5
    ∧ cell m (fp + 368) = cell m (fp + 1379) + 10
    ∧ cell m (fp + 369) = cell m (fp + 1379) + 15
    ∧ cell m (fp + 370) = cell m (fp + 1379) + 20
    ∧ cell m (fp + 371) = cell m (fp + 1379) + 25
    ∧ cell m (fp + 372) = cell m (fp + 1379) + 30
    ∧ cell m (fp + 373) = cell m (fp + 1379) + 35
    ∧ cell m (fp + 374) = cell m (fp + 1379) + 40
    ∧ cell m (fp + 375) = cell m (fp + 1379) + 45
    ∧ cell m (fp + 376) = cell m (fp + 1379) + 50
    ∧ cell m (fp + 377) = cell m (fp + 1379) + 55
    ∧ cell m (fp + 358) = cell m (fp + 1379) + 60
    ∧ cell m (fp + 1380) = fp + 1381
    ∧ ef m (fp + 1381) = ef m (cell m (fp + 366)) * ef m 32
    ∧ ef m (fp + 1386) = ef m (cell m (fp + 367)) * ef m 32
    ∧ ef m (fp + 1391) = ef m (cell m (fp + 368)) * ef m 32
    ∧ ef m (fp + 1396) = ef m (cell m (fp + 369)) * ef m 32
    ∧ ef m (fp + 1401) = ef m (cell m (fp + 370)) * ef m 32
    ∧ ef m (fp + 1406) = ef m (cell m (fp + 371)) * ef m 32
    ∧ ef m (fp + 1411) = ef m (cell m (fp + 372)) * ef m 32
    ∧ ef m (fp + 1416) = ef m (cell m (fp + 373)) * ef m 32
    ∧ ef m (fp + 1421) = ef m (cell m (fp + 374)) * ef m 32
    ∧ ef m (fp + 1426) = ef m (cell m (fp + 375)) * ef m 32
    ∧ ef m (fp + 1431) = ef m (cell m (fp + 376)) * ef m 32
    ∧ ef m (fp + 1436) = ef m (cell m (fp + 377)) * ef m 32
    ∧ ef m (fp + 1441) = ef m (cell m (fp + 358)) * ef m 32
    ∧ cell m (cell m (fp + 1446) + 2) = 4
    ∧ cell m (cell m (fp + 1446) + 3) = 5
    ∧ cell m (cell m (fp + 1446) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1446))
    ∧ cell m (cell m (fp + 1446) + 5) = cell m (fp + 1447)
    ∧ cell m (fp + 1448) = fp + 1449
    ∧ ef m (fp + 1449) = ef m (cell m (fp + 1358)) + ef m (cell m (fp + 1447))
    ∧ ef m (fp + 1454) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1380)) (cell m (fp + 69)) 0 13
    ∧ cell m (fp + 1459) = fp + 1460
    ∧ 2 = cell m (fp + 1460)
    ∧ ef m (fp + 1461) = EF.ofBase (cell m (cell m (fp + 1459))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 1466) = ef m (fp + 1454) + ef m (fp + 1461)
    ∧ cell m (fp + 1471) = fp + 1472
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 1466) + ef m (fp + 1472)
    ∧ ef m (fp + 1477) = ef m (cell m (fp + 1447)) * ef m (cell m (fp + 1471))
    ∧ ef m (fp + 1482) = ef m (fp + 1372) + ef m (fp + 1477)
    ∧ cell m (cell m (fp + 1487) + 2) = cell m (fp + 1378)
    ∧ Received permute m 2 (cell m (cell m (fp + 1487) + 2)) (cell m (cell m (fp + 1487) + 3)) (cell m (cell m (fp + 1487) + 4))
    ∧ cell m (cell m (fp + 1487) + 3) = cell m (fp + 1488)
    ∧ cell m (cell m (fp + 1487) + 4) = cell m (fp + 1489)
    ∧ cell m (cell m (fp + 1489) + 10) = 0
    ∧ cell m (cell m (fp + 1489) + 11) = 0
    ∧ cell m (cell m (fp + 1489) + 12) = 0
    ∧ cell m (cell m (fp + 1489) + 13) = 0
    ∧ cell m (cell m (fp + 1489) + 14) = 0
    ∧ cell m (cell m (fp + 1489) + 15) = 0
    ∧ cell m (fp + 360) = cell m (fp + 1489)
    ∧ cell m (fp + 363) = cell m (fp + 1489) + 5
    ∧ cell m (fp + 1490) = fp + 1491
    ∧ ef m (fp + 1491) = ef m (cell m (fp + 360)) * ef m 32
    ∧ ef m (fp + 1496) = ef m (cell m (fp + 363)) * ef m 32
    ∧ cell m (cell m (fp + 1501) + 2) = 5
    ∧ cell m (cell m (fp + 1501) + 3) = 5
    ∧ cell m (cell m (fp + 1501) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1501))
    ∧ cell m (cell m (fp + 1501) + 5) = cell m (fp + 1502)
    ∧ cell m (fp + 1503) = fp + 1504
    ∧ ef m (fp + 1504) = ef m (cell m (fp + 1448)) + ef m (cell m (fp + 1502))
    ∧ ef m (fp + 1509) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1490)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 1514) = fp + 1515
    ∧ 1 = cell m (fp + 1515)
    ∧ ef m (fp + 1516) = EF.ofBase (cell m (cell m (fp + 1514))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 1521) = ef m (fp + 1509) + ef m (fp + 1516)
    ∧ cell m (fp + 1526) = fp + 1527
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 1521) + ef m (fp + 1527)
    ∧ ef m (fp + 1532) = ef m (cell m (fp + 1502)) * ef m (cell m (fp + 1526))
    ∧ ef m (fp + 1537) = ef m (fp + 1482) + ef m (fp + 1532)
    ∧ cell m (cell m (fp + 1542) + 2) = cell m (fp + 1488)
    ∧ Received permute m 2 (cell m (cell m (fp + 1542) + 2)) (cell m (cell m (fp + 1542) + 3)) (cell m (cell m (fp + 1542) + 4))

end Rec2

namespace Rec3

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 1542) + 3) = cell m (fp + 1543)
    ∧ cell m (cell m (fp + 1542) + 4) = cell m (fp + 1544)
    ∧ cell m (cell m (fp + 1544) + 10) = 0
    ∧ cell m (cell m (fp + 1544) + 11) = 0
    ∧ cell m (cell m (fp + 1544) + 12) = 0
    ∧ cell m (cell m (fp + 1544) + 13) = 0
    ∧ cell m (cell m (fp + 1544) + 14) = 0
    ∧ cell m (cell m (fp + 1544) + 15) = 0
    ∧ cell m (fp + 361) = cell m (fp + 1544)
    ∧ cell m (fp + 364) = cell m (fp + 1544) + 5
    ∧ cell m (fp + 1545) = fp + 1546
    ∧ ef m (fp + 1546) = ef m (cell m (fp + 361)) * ef m 32
    ∧ ef m (fp + 1551) = ef m (cell m (fp + 364)) * ef m 32
    ∧ cell m (cell m (fp + 1556) + 2) = 6
    ∧ cell m (cell m (fp + 1556) + 3) = 5
    ∧ cell m (cell m (fp + 1556) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1556))
    ∧ cell m (cell m (fp + 1556) + 5) = cell m (fp + 1557)
    ∧ cell m (fp + 1558) = fp + 1559
    ∧ ef m (fp + 1559) = ef m (cell m (fp + 1503)) + ef m (cell m (fp + 1557))
    ∧ ef m (fp + 1564) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1545)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 1569) = fp + 1570
    ∧ 1 = cell m (fp + 1570)
    ∧ ef m (fp + 1571) = EF.ofBase (cell m (cell m (fp + 1569))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 1576) = ef m (fp + 1564) + ef m (fp + 1571)
    ∧ cell m (fp + 1581) = fp + 1582
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 1576) + ef m (fp + 1582)
    ∧ ef m (fp + 1587) = ef m (cell m (fp + 1557)) * ef m (cell m (fp + 1581))
    ∧ ef m (fp + 1592) = ef m (fp + 1537) + ef m (fp + 1587)
    ∧ cell m (cell m (fp + 1597) + 2) = cell m (fp + 1543)
    ∧ Received permute m 2 (cell m (cell m (fp + 1597) + 2)) (cell m (cell m (fp + 1597) + 3)) (cell m (cell m (fp + 1597) + 4))
    ∧ cell m (cell m (fp + 1597) + 3) = cell m (fp + 1598)
    ∧ cell m (cell m (fp + 1597) + 4) = cell m (fp + 1599)
    ∧ cell m (cell m (fp + 1599) + 10) = 0
    ∧ cell m (cell m (fp + 1599) + 11) = 0
    ∧ cell m (cell m (fp + 1599) + 12) = 0
    ∧ cell m (cell m (fp + 1599) + 13) = 0
    ∧ cell m (cell m (fp + 1599) + 14) = 0
    ∧ cell m (cell m (fp + 1599) + 15) = 0
    ∧ cell m (fp + 362) = cell m (fp + 1599)
    ∧ cell m (fp + 365) = cell m (fp + 1599) + 5
    ∧ cell m (fp + 1600) = fp + 1601
    ∧ ef m (fp + 1601) = ef m (cell m (fp + 362)) * ef m 32
    ∧ ef m (fp + 1606) = ef m (cell m (fp + 365)) * ef m 32
    ∧ cell m (cell m (fp + 1611) + 2) = 7
    ∧ cell m (cell m (fp + 1611) + 3) = 5
    ∧ cell m (cell m (fp + 1611) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1611))
    ∧ cell m (cell m (fp + 1611) + 5) = cell m (fp + 1612)
    ∧ ef m (fp + 1613) = ef m (cell m (fp + 1558)) + ef m (cell m (fp + 1612))
    ∧ ef m (fp + 1618) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1600)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 1623) = fp + 1624
    ∧ 1 = cell m (fp + 1624)
    ∧ ef m (fp + 1625) = EF.ofBase (cell m (cell m (fp + 1623))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 1630) = ef m (fp + 1618) + ef m (fp + 1625)
    ∧ cell m (fp + 1635) = fp + 1636
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 1630) + ef m (fp + 1636)
    ∧ ef m (fp + 1641) = ef m (cell m (fp + 1612)) * ef m (cell m (fp + 1635))
    ∧ ef m (fp + 1646) = ef m (fp + 1592) + ef m (fp + 1641)
    ∧ cell m (fp + 356) = cell m (fp + 115)
    ∧ cell m (cell m (fp + 1651) + 2) = 16
    ∧ cell m (cell m (fp + 1651) + 3) = 6
    ∧ cell m (cell m (fp + 1651) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1651))
    ∧ cell m (cell m (fp + 1651) + 5) = cell m (fp + 1652)
    ∧ cell m (cell m (fp + 1653) + 2) = cell m (fp + 1598)
    ∧ Received permute m 1 (cell m (cell m (fp + 1653) + 2)) (cell m (cell m (fp + 1653) + 3)) (cell m (cell m (fp + 1653) + 4))
    ∧ cell m (cell m (fp + 1653) + 3) = cell m (fp + 1654)
    ∧ cell m (cell m (fp + 1653) + 4) = cell m (fp + 1655)
    ∧ cell m (cell m (fp + 1655) + 5) = 0
    ∧ cell m (cell m (fp + 1655) + 6) = 0
    ∧ cell m (cell m (fp + 1655) + 7) = 0
    ∧ ef m (fp + 1656) = ef m (cell m (fp + 1652)) * ef m (cell m (fp + 1655))
    ∧ cell m (fp + 1661) = fp + 1662
    ∧ ef m (fp + 1662) = ef m (fp + 1613) + ef m (fp + 1656)
    ∧ cell m (cell m (fp + 1667) + 2) = cell m (fp + 1654)
    ∧ Received permute m 1 (cell m (cell m (fp + 1667) + 2)) (cell m (cell m (fp + 1667) + 3)) (cell m (cell m (fp + 1667) + 4))
    ∧ cell m (cell m (fp + 1667) + 3) = cell m (fp + 1668)
    ∧ cell m (cell m (fp + 1667) + 4) = cell m (fp + 1669)
    ∧ cell m (cell m (fp + 1669) + 5) = 0
    ∧ cell m (cell m (fp + 1669) + 6) = 0
    ∧ cell m (cell m (fp + 1669) + 7) = 0
    ∧ ef m (fp + 1670) = ef m (cell m (fp + 1652)) * ef m (cell m (fp + 1669))
    ∧ ef m (fp + 1675) = ef m (fp + 1646) + ef m (fp + 1670)
    ∧ ef m (fp + 330) = ef m (cell m (fp + 1655)) * ef m 32
    ∧ ef m (fp + 345) = ef m (cell m (fp + 1669)) * ef m 32
    ∧ cell m (cell m (fp + 1680) + 2) = cell m (fp + 1668)
    ∧ Received permute m 2 (cell m (cell m (fp + 1680) + 2)) (cell m (cell m (fp + 1680) + 3)) (cell m (cell m (fp + 1680) + 4))
    ∧ cell m (cell m (fp + 1680) + 3) = cell m (fp + 1681)
    ∧ cell m (cell m (fp + 1680) + 4) = cell m (fp + 1682)
    ∧ cell m (cell m (fp + 1682) + 10) = 0
    ∧ cell m (cell m (fp + 1682) + 11) = 0
    ∧ cell m (cell m (fp + 1682) + 12) = 0
    ∧ cell m (cell m (fp + 1682) + 13) = 0
    ∧ cell m (cell m (fp + 1682) + 14) = 0
    ∧ cell m (cell m (fp + 1682) + 15) = 0
    ∧ cell m (fp + 474) = cell m (fp + 1682)
    ∧ cell m (fp + 482) = cell m (fp + 1682) + 5
    ∧ cell m (fp + 1683) = fp + 1684
    ∧ ef m (fp + 1684) = ef m (cell m (fp + 474)) * ef m 32
    ∧ ef m (fp + 1689) = ef m (cell m (fp + 482)) * ef m 32
    ∧ cell m (cell m (fp + 1694) + 2) = 17
    ∧ cell m (cell m (fp + 1694) + 3) = 6
    ∧ cell m (cell m (fp + 1694) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1694))
    ∧ cell m (cell m (fp + 1694) + 5) = cell m (fp + 1695)
    ∧ cell m (fp + 1696) = fp + 1697
    ∧ ef m (fp + 1697) = ef m (cell m (fp + 1661)) + ef m (cell m (fp + 1695))
    ∧ ef m (fp + 1702) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1683)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 1707) = fp + 1708
    ∧ 1 = cell m (fp + 1708)
    ∧ ef m (fp + 1709) = EF.ofBase (cell m (cell m (fp + 1707))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 1714) = ef m (fp + 1702) + ef m (fp + 1709)
    ∧ cell m (fp + 1719) = fp + 1720
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 1714) + ef m (fp + 1720)
    ∧ ef m (fp + 1725) = ef m (cell m (fp + 1695)) * ef m (cell m (fp + 1719))
    ∧ ef m (fp + 1730) = ef m (fp + 1675) + ef m (fp + 1725)
    ∧ cell m (cell m (fp + 1735) + 2) = cell m (fp + 1681)
    ∧ Received permute m 1 (cell m (cell m (fp + 1735) + 2)) (cell m (cell m (fp + 1735) + 3)) (cell m (cell m (fp + 1735) + 4))
    ∧ cell m (cell m (fp + 1735) + 3) = cell m (fp + 1736)
    ∧ cell m (cell m (fp + 1735) + 4) = cell m (fp + 1737)
    ∧ cell m (cell m (fp + 1737) + 5) = 0
    ∧ cell m (cell m (fp + 1737) + 6) = 0
    ∧ cell m (cell m (fp + 1737) + 7) = 0
    ∧ cell m (fp + 483) = cell m (fp + 1737)
    ∧ cell m (fp + 1738) = fp + 1739
    ∧ cell m (fp + 1749) = fp + 1750
    ∧ cell m (fp + 1755) = fp + 1756
    ∧ 1 = cell m (fp + 1756)
    ∧ ef m (fp + 1750) = EF.ofBase (cell m (cell m (fp + 1755))) + ef m (cell m (fp + 474))
    ∧ ef m (fp + 1739) = ef m (cell m (fp + 1749)) * ef m 32
    ∧ ef m (fp + 1744) = ef m (cell m (fp + 483)) * ef m 32
    ∧ cell m (cell m (fp + 1757) + 2) = 18
    ∧ cell m (cell m (fp + 1757) + 3) = 6
    ∧ cell m (cell m (fp + 1757) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1757))

end Rec3

namespace Rec4

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 1757) + 5) = cell m (fp + 1758)
    ∧ cell m (fp + 1759) = fp + 1760
    ∧ ef m (fp + 1760) = ef m (cell m (fp + 1696)) + ef m (cell m (fp + 1758))
    ∧ ef m (fp + 1765) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1738)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 1770) = fp + 1771
    ∧ 1 = cell m (fp + 1771)
    ∧ ef m (fp + 1772) = EF.ofBase (cell m (cell m (fp + 1770))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 1777) = ef m (fp + 1765) + ef m (fp + 1772)
    ∧ cell m (fp + 1782) = fp + 1783
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 1777) + ef m (fp + 1783)
    ∧ ef m (fp + 1788) = ef m (cell m (fp + 1758)) * ef m (cell m (fp + 1782))
    ∧ ef m (fp + 1793) = ef m (fp + 1730) + ef m (fp + 1788)
    ∧ cell m (cell m (fp + 1798) + 2) = cell m (fp + 1736)
    ∧ Received permute m 1 (cell m (cell m (fp + 1798) + 2)) (cell m (cell m (fp + 1798) + 3)) (cell m (cell m (fp + 1798) + 4))
    ∧ cell m (cell m (fp + 1798) + 3) = cell m (fp + 1799)
    ∧ cell m (cell m (fp + 1798) + 4) = cell m (fp + 1800)
    ∧ cell m (cell m (fp + 1800) + 5) = 0
    ∧ cell m (cell m (fp + 1800) + 6) = 0
    ∧ cell m (cell m (fp + 1800) + 7) = 0
    ∧ cell m (fp + 484) = cell m (fp + 1800)
    ∧ cell m (fp + 1801) = fp + 1802
    ∧ cell m (fp + 1812) = fp + 1813
    ∧ cell m (fp + 1818) = fp + 1819
    ∧ 2 = cell m (fp + 1819)
    ∧ ef m (fp + 1813) = EF.ofBase (cell m (cell m (fp + 1818))) + ef m (cell m (fp + 474))
    ∧ ef m (fp + 1802) = ef m (cell m (fp + 1812)) * ef m 32
    ∧ ef m (fp + 1807) = ef m (cell m (fp + 484)) * ef m 32
    ∧ cell m (cell m (fp + 1820) + 2) = 19
    ∧ cell m (cell m (fp + 1820) + 3) = 6
    ∧ cell m (cell m (fp + 1820) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1820))
    ∧ cell m (cell m (fp + 1820) + 5) = cell m (fp + 1821)
    ∧ cell m (fp + 1822) = fp + 1823
    ∧ ef m (fp + 1823) = ef m (cell m (fp + 1759)) + ef m (cell m (fp + 1821))
    ∧ ef m (fp + 1828) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1801)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 1833) = fp + 1834
    ∧ 1 = cell m (fp + 1834)
    ∧ ef m (fp + 1835) = EF.ofBase (cell m (cell m (fp + 1833))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 1840) = ef m (fp + 1828) + ef m (fp + 1835)
    ∧ cell m (fp + 1845) = fp + 1846
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 1840) + ef m (fp + 1846)
    ∧ ef m (fp + 1851) = ef m (cell m (fp + 1821)) * ef m (cell m (fp + 1845))
    ∧ ef m (fp + 1856) = ef m (fp + 1793) + ef m (fp + 1851)
    ∧ cell m (cell m (fp + 1861) + 2) = cell m (fp + 1799)
    ∧ Received permute m 1 (cell m (cell m (fp + 1861) + 2)) (cell m (cell m (fp + 1861) + 3)) (cell m (cell m (fp + 1861) + 4))
    ∧ cell m (cell m (fp + 1861) + 3) = cell m (fp + 1862)
    ∧ cell m (cell m (fp + 1861) + 4) = cell m (fp + 1863)
    ∧ cell m (cell m (fp + 1863) + 5) = 0
    ∧ cell m (cell m (fp + 1863) + 6) = 0
    ∧ cell m (cell m (fp + 1863) + 7) = 0
    ∧ cell m (fp + 485) = cell m (fp + 1863)
    ∧ cell m (fp + 1864) = fp + 1865
    ∧ cell m (fp + 1875) = fp + 1876
    ∧ cell m (fp + 1881) = fp + 1882
    ∧ 3 = cell m (fp + 1882)
    ∧ ef m (fp + 1876) = EF.ofBase (cell m (cell m (fp + 1881))) + ef m (cell m (fp + 474))
    ∧ ef m (fp + 1865) = ef m (cell m (fp + 1875)) * ef m 32
    ∧ ef m (fp + 1870) = ef m (cell m (fp + 485)) * ef m 32
    ∧ cell m (cell m (fp + 1883) + 2) = 20
    ∧ cell m (cell m (fp + 1883) + 3) = 6
    ∧ cell m (cell m (fp + 1883) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1883))
    ∧ cell m (cell m (fp + 1883) + 5) = cell m (fp + 1884)
    ∧ cell m (fp + 1885) = fp + 1886
    ∧ ef m (fp + 1886) = ef m (cell m (fp + 1822)) + ef m (cell m (fp + 1884))
    ∧ ef m (fp + 1891) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1864)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 1896) = fp + 1897
    ∧ 1 = cell m (fp + 1897)
    ∧ ef m (fp + 1898) = EF.ofBase (cell m (cell m (fp + 1896))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 1903) = ef m (fp + 1891) + ef m (fp + 1898)
    ∧ cell m (fp + 1908) = fp + 1909
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 1903) + ef m (fp + 1909)
    ∧ ef m (fp + 1914) = ef m (cell m (fp + 1884)) * ef m (cell m (fp + 1908))
    ∧ ef m (fp + 1919) = ef m (fp + 1856) + ef m (fp + 1914)
    ∧ cell m (cell m (fp + 1924) + 2) = cell m (fp + 1862)
    ∧ Received permute m 1 (cell m (cell m (fp + 1924) + 2)) (cell m (cell m (fp + 1924) + 3)) (cell m (cell m (fp + 1924) + 4))
    ∧ cell m (cell m (fp + 1924) + 3) = cell m (fp + 1925)
    ∧ cell m (cell m (fp + 1924) + 4) = cell m (fp + 1926)
    ∧ cell m (cell m (fp + 1926) + 5) = 0
    ∧ cell m (cell m (fp + 1926) + 6) = 0
    ∧ cell m (cell m (fp + 1926) + 7) = 0
    ∧ cell m (fp + 486) = cell m (fp + 1926)
    ∧ cell m (fp + 1927) = fp + 1928
    ∧ cell m (fp + 1938) = fp + 1939
    ∧ cell m (fp + 1944) = fp + 1945
    ∧ 4 = cell m (fp + 1945)
    ∧ ef m (fp + 1939) = EF.ofBase (cell m (cell m (fp + 1944))) + ef m (cell m (fp + 474))
    ∧ ef m (fp + 1928) = ef m (cell m (fp + 1938)) * ef m 32
    ∧ ef m (fp + 1933) = ef m (cell m (fp + 486)) * ef m 32
    ∧ cell m (cell m (fp + 1946) + 2) = 21
    ∧ cell m (cell m (fp + 1946) + 3) = 6
    ∧ cell m (cell m (fp + 1946) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 1946))
    ∧ cell m (cell m (fp + 1946) + 5) = cell m (fp + 1947)
    ∧ cell m (fp + 1948) = fp + 1949
    ∧ ef m (fp + 1949) = ef m (cell m (fp + 1885)) + ef m (cell m (fp + 1947))
    ∧ ef m (fp + 1954) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1927)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 1959) = fp + 1960
    ∧ 1 = cell m (fp + 1960)
    ∧ ef m (fp + 1961) = EF.ofBase (cell m (cell m (fp + 1959))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 1966) = ef m (fp + 1954) + ef m (fp + 1961)
    ∧ cell m (fp + 1971) = fp + 1972
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 1966) + ef m (fp + 1972)
    ∧ ef m (fp + 1977) = ef m (cell m (fp + 1947)) * ef m (cell m (fp + 1971))
    ∧ ef m (fp + 1982) = ef m (fp + 1919) + ef m (fp + 1977)
    ∧ cell m (cell m (fp + 1987) + 2) = cell m (fp + 1925)
    ∧ Received permute m 2 (cell m (cell m (fp + 1987) + 2)) (cell m (cell m (fp + 1987) + 3)) (cell m (cell m (fp + 1987) + 4))
    ∧ cell m (cell m (fp + 1987) + 3) = cell m (fp + 1988)
    ∧ cell m (cell m (fp + 1987) + 4) = cell m (fp + 1989)
    ∧ cell m (cell m (fp + 1989) + 10) = 0
    ∧ cell m (cell m (fp + 1989) + 11) = 0
    ∧ cell m (cell m (fp + 1989) + 12) = 0
    ∧ cell m (cell m (fp + 1989) + 13) = 0
    ∧ cell m (cell m (fp + 1989) + 14) = 0
    ∧ cell m (cell m (fp + 1989) + 15) = 0
    ∧ cell m (fp + 475) = cell m (fp + 1989)
    ∧ cell m (fp + 487) = cell m (fp + 1989) + 5
    ∧ cell m (fp + 1990) = fp + 1991
    ∧ ef m (fp + 1991) = ef m (cell m (fp + 475)) * ef m 32
    ∧ ef m (fp + 1996) = ef m (cell m (fp + 487)) * ef m 32
    ∧ cell m (cell m (fp + 2001) + 2) = 22
    ∧ cell m (cell m (fp + 2001) + 3) = 6
    ∧ cell m (cell m (fp + 2001) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2001))
    ∧ cell m (cell m (fp + 2001) + 5) = cell m (fp + 2002)
    ∧ cell m (fp + 2003) = fp + 2004
    ∧ ef m (fp + 2004) = ef m (cell m (fp + 1948)) + ef m (cell m (fp + 2002))
    ∧ ef m (fp + 2009) = extVal m ExtensionOp.dotProduct false (cell m (fp + 1990)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2014) = fp + 2015
    ∧ 1 = cell m (fp + 2015)
    ∧ ef m (fp + 2016) = EF.ofBase (cell m (cell m (fp + 2014))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2021) = ef m (fp + 2009) + ef m (fp + 2016)
    ∧ cell m (fp + 2026) = fp + 2027
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2021) + ef m (fp + 2027)
    ∧ ef m (fp + 2032) = ef m (cell m (fp + 2002)) * ef m (cell m (fp + 2026))
    ∧ ef m (fp + 2037) = ef m (fp + 1982) + ef m (fp + 2032)
    ∧ cell m (cell m (fp + 2042) + 2) = cell m (fp + 1988)
    ∧ Received permute m 1 (cell m (cell m (fp + 2042) + 2)) (cell m (cell m (fp + 2042) + 3)) (cell m (cell m (fp + 2042) + 4))

end Rec4

namespace Rec5

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 2042) + 3) = cell m (fp + 2043)
    ∧ cell m (cell m (fp + 2042) + 4) = cell m (fp + 2044)
    ∧ cell m (cell m (fp + 2044) + 5) = 0
    ∧ cell m (cell m (fp + 2044) + 6) = 0
    ∧ cell m (cell m (fp + 2044) + 7) = 0
    ∧ cell m (fp + 488) = cell m (fp + 2044)
    ∧ cell m (fp + 2045) = fp + 2046
    ∧ cell m (fp + 2056) = fp + 2057
    ∧ cell m (fp + 2062) = fp + 2063
    ∧ 1 = cell m (fp + 2063)
    ∧ ef m (fp + 2057) = EF.ofBase (cell m (cell m (fp + 2062))) + ef m (cell m (fp + 475))
    ∧ ef m (fp + 2046) = ef m (cell m (fp + 2056)) * ef m 32
    ∧ ef m (fp + 2051) = ef m (cell m (fp + 488)) * ef m 32
    ∧ cell m (cell m (fp + 2064) + 2) = 23
    ∧ cell m (cell m (fp + 2064) + 3) = 6
    ∧ cell m (cell m (fp + 2064) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2064))
    ∧ cell m (cell m (fp + 2064) + 5) = cell m (fp + 2065)
    ∧ cell m (fp + 2066) = fp + 2067
    ∧ ef m (fp + 2067) = ef m (cell m (fp + 2003)) + ef m (cell m (fp + 2065))
    ∧ ef m (fp + 2072) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2045)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2077) = fp + 2078
    ∧ 1 = cell m (fp + 2078)
    ∧ ef m (fp + 2079) = EF.ofBase (cell m (cell m (fp + 2077))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2084) = ef m (fp + 2072) + ef m (fp + 2079)
    ∧ cell m (fp + 2089) = fp + 2090
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2084) + ef m (fp + 2090)
    ∧ ef m (fp + 2095) = ef m (cell m (fp + 2065)) * ef m (cell m (fp + 2089))
    ∧ ef m (fp + 2100) = ef m (fp + 2037) + ef m (fp + 2095)
    ∧ cell m (cell m (fp + 2105) + 2) = cell m (fp + 2043)
    ∧ Received permute m 1 (cell m (cell m (fp + 2105) + 2)) (cell m (cell m (fp + 2105) + 3)) (cell m (cell m (fp + 2105) + 4))
    ∧ cell m (cell m (fp + 2105) + 3) = cell m (fp + 2106)
    ∧ cell m (cell m (fp + 2105) + 4) = cell m (fp + 2107)
    ∧ cell m (cell m (fp + 2107) + 5) = 0
    ∧ cell m (cell m (fp + 2107) + 6) = 0
    ∧ cell m (cell m (fp + 2107) + 7) = 0
    ∧ cell m (fp + 489) = cell m (fp + 2107)
    ∧ cell m (fp + 2108) = fp + 2109
    ∧ cell m (fp + 2119) = fp + 2120
    ∧ cell m (fp + 2125) = fp + 2126
    ∧ 2 = cell m (fp + 2126)
    ∧ ef m (fp + 2120) = EF.ofBase (cell m (cell m (fp + 2125))) + ef m (cell m (fp + 475))
    ∧ ef m (fp + 2109) = ef m (cell m (fp + 2119)) * ef m 32
    ∧ ef m (fp + 2114) = ef m (cell m (fp + 489)) * ef m 32
    ∧ cell m (cell m (fp + 2127) + 2) = 24
    ∧ cell m (cell m (fp + 2127) + 3) = 6
    ∧ cell m (cell m (fp + 2127) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2127))
    ∧ cell m (cell m (fp + 2127) + 5) = cell m (fp + 2128)
    ∧ cell m (fp + 2129) = fp + 2130
    ∧ ef m (fp + 2130) = ef m (cell m (fp + 2066)) + ef m (cell m (fp + 2128))
    ∧ ef m (fp + 2135) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2108)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2140) = fp + 2141
    ∧ 1 = cell m (fp + 2141)
    ∧ ef m (fp + 2142) = EF.ofBase (cell m (cell m (fp + 2140))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2147) = ef m (fp + 2135) + ef m (fp + 2142)
    ∧ cell m (fp + 2152) = fp + 2153
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2147) + ef m (fp + 2153)
    ∧ ef m (fp + 2158) = ef m (cell m (fp + 2128)) * ef m (cell m (fp + 2152))
    ∧ ef m (fp + 2163) = ef m (fp + 2100) + ef m (fp + 2158)
    ∧ cell m (cell m (fp + 2168) + 2) = cell m (fp + 2106)
    ∧ Received permute m 1 (cell m (cell m (fp + 2168) + 2)) (cell m (cell m (fp + 2168) + 3)) (cell m (cell m (fp + 2168) + 4))
    ∧ cell m (cell m (fp + 2168) + 3) = cell m (fp + 2169)
    ∧ cell m (cell m (fp + 2168) + 4) = cell m (fp + 2170)
    ∧ cell m (cell m (fp + 2170) + 5) = 0
    ∧ cell m (cell m (fp + 2170) + 6) = 0
    ∧ cell m (cell m (fp + 2170) + 7) = 0
    ∧ cell m (fp + 490) = cell m (fp + 2170)
    ∧ cell m (fp + 2171) = fp + 2172
    ∧ cell m (fp + 2182) = fp + 2183
    ∧ cell m (fp + 2188) = fp + 2189
    ∧ 3 = cell m (fp + 2189)
    ∧ ef m (fp + 2183) = EF.ofBase (cell m (cell m (fp + 2188))) + ef m (cell m (fp + 475))
    ∧ ef m (fp + 2172) = ef m (cell m (fp + 2182)) * ef m 32
    ∧ ef m (fp + 2177) = ef m (cell m (fp + 490)) * ef m 32
    ∧ cell m (cell m (fp + 2190) + 2) = 25
    ∧ cell m (cell m (fp + 2190) + 3) = 6
    ∧ cell m (cell m (fp + 2190) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2190))
    ∧ cell m (cell m (fp + 2190) + 5) = cell m (fp + 2191)
    ∧ cell m (fp + 2192) = fp + 2193
    ∧ ef m (fp + 2193) = ef m (cell m (fp + 2129)) + ef m (cell m (fp + 2191))
    ∧ ef m (fp + 2198) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2171)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2203) = fp + 2204
    ∧ 1 = cell m (fp + 2204)
    ∧ ef m (fp + 2205) = EF.ofBase (cell m (cell m (fp + 2203))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2210) = ef m (fp + 2198) + ef m (fp + 2205)
    ∧ cell m (fp + 2215) = fp + 2216
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2210) + ef m (fp + 2216)
    ∧ ef m (fp + 2221) = ef m (cell m (fp + 2191)) * ef m (cell m (fp + 2215))
    ∧ ef m (fp + 2226) = ef m (fp + 2163) + ef m (fp + 2221)
    ∧ cell m (cell m (fp + 2231) + 2) = cell m (fp + 2169)
    ∧ Received permute m 1 (cell m (cell m (fp + 2231) + 2)) (cell m (cell m (fp + 2231) + 3)) (cell m (cell m (fp + 2231) + 4))
    ∧ cell m (cell m (fp + 2231) + 3) = cell m (fp + 2232)
    ∧ cell m (cell m (fp + 2231) + 4) = cell m (fp + 2233)
    ∧ cell m (cell m (fp + 2233) + 5) = 0
    ∧ cell m (cell m (fp + 2233) + 6) = 0
    ∧ cell m (cell m (fp + 2233) + 7) = 0
    ∧ cell m (fp + 491) = cell m (fp + 2233)
    ∧ cell m (fp + 2234) = fp + 2235
    ∧ cell m (fp + 2245) = fp + 2246
    ∧ cell m (fp + 2251) = fp + 2252
    ∧ 4 = cell m (fp + 2252)
    ∧ ef m (fp + 2246) = EF.ofBase (cell m (cell m (fp + 2251))) + ef m (cell m (fp + 475))
    ∧ ef m (fp + 2235) = ef m (cell m (fp + 2245)) * ef m 32
    ∧ ef m (fp + 2240) = ef m (cell m (fp + 491)) * ef m 32
    ∧ cell m (cell m (fp + 2253) + 2) = 26
    ∧ cell m (cell m (fp + 2253) + 3) = 6
    ∧ cell m (cell m (fp + 2253) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2253))
    ∧ cell m (cell m (fp + 2253) + 5) = cell m (fp + 2254)
    ∧ cell m (fp + 2255) = fp + 2256
    ∧ ef m (fp + 2256) = ef m (cell m (fp + 2192)) + ef m (cell m (fp + 2254))
    ∧ ef m (fp + 2261) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2234)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2266) = fp + 2267
    ∧ 1 = cell m (fp + 2267)
    ∧ ef m (fp + 2268) = EF.ofBase (cell m (cell m (fp + 2266))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2273) = ef m (fp + 2261) + ef m (fp + 2268)
    ∧ cell m (fp + 2278) = fp + 2279
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2273) + ef m (fp + 2279)
    ∧ ef m (fp + 2284) = ef m (cell m (fp + 2254)) * ef m (cell m (fp + 2278))
    ∧ ef m (fp + 2289) = ef m (fp + 2226) + ef m (fp + 2284)
    ∧ cell m (cell m (fp + 2294) + 2) = cell m (fp + 2232)
    ∧ Received permute m 2 (cell m (cell m (fp + 2294) + 2)) (cell m (cell m (fp + 2294) + 3)) (cell m (cell m (fp + 2294) + 4))
    ∧ cell m (cell m (fp + 2294) + 3) = cell m (fp + 2295)
    ∧ cell m (cell m (fp + 2294) + 4) = cell m (fp + 2296)
    ∧ cell m (cell m (fp + 2296) + 10) = 0
    ∧ cell m (cell m (fp + 2296) + 11) = 0
    ∧ cell m (cell m (fp + 2296) + 12) = 0
    ∧ cell m (cell m (fp + 2296) + 13) = 0
    ∧ cell m (cell m (fp + 2296) + 14) = 0
    ∧ cell m (cell m (fp + 2296) + 15) = 0
    ∧ cell m (fp + 481) = cell m (fp + 2296)
    ∧ cell m (fp + 492) = cell m (fp + 2296) + 5
    ∧ cell m (fp + 2297) = fp + 2298
    ∧ ef m (fp + 2298) = ef m (cell m (fp + 481)) * ef m 32
    ∧ ef m (fp + 2303) = ef m (cell m (fp + 492)) * ef m 32
    ∧ cell m (cell m (fp + 2308) + 2) = 27
    ∧ cell m (cell m (fp + 2308) + 3) = 6
    ∧ cell m (cell m (fp + 2308) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2308))

end Rec5

namespace Rec6

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 2308) + 5) = cell m (fp + 2309)
    ∧ cell m (fp + 2310) = fp + 2311
    ∧ ef m (fp + 2311) = ef m (cell m (fp + 2255)) + ef m (cell m (fp + 2309))
    ∧ ef m (fp + 2316) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2297)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2321) = fp + 2322
    ∧ 1 = cell m (fp + 2322)
    ∧ ef m (fp + 2323) = EF.ofBase (cell m (cell m (fp + 2321))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2328) = ef m (fp + 2316) + ef m (fp + 2323)
    ∧ cell m (fp + 2333) = fp + 2334
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2328) + ef m (fp + 2334)
    ∧ ef m (fp + 2339) = ef m (cell m (fp + 2309)) * ef m (cell m (fp + 2333))
    ∧ ef m (fp + 2344) = ef m (fp + 2289) + ef m (fp + 2339)
    ∧ cell m (cell m (fp + 2349) + 2) = cell m (fp + 2295)
    ∧ Received permute m 1 (cell m (cell m (fp + 2349) + 2)) (cell m (cell m (fp + 2349) + 3)) (cell m (cell m (fp + 2349) + 4))
    ∧ cell m (cell m (fp + 2349) + 3) = cell m (fp + 2350)
    ∧ cell m (cell m (fp + 2349) + 4) = cell m (fp + 2351)
    ∧ cell m (cell m (fp + 2351) + 5) = 0
    ∧ cell m (cell m (fp + 2351) + 6) = 0
    ∧ cell m (cell m (fp + 2351) + 7) = 0
    ∧ cell m (fp + 493) = cell m (fp + 2351)
    ∧ cell m (fp + 2352) = fp + 2353
    ∧ cell m (fp + 2363) = fp + 2364
    ∧ cell m (fp + 2369) = fp + 2370
    ∧ 1 = cell m (fp + 2370)
    ∧ ef m (fp + 2364) = EF.ofBase (cell m (cell m (fp + 2369))) + ef m (cell m (fp + 481))
    ∧ ef m (fp + 2353) = ef m (cell m (fp + 2363)) * ef m 32
    ∧ ef m (fp + 2358) = ef m (cell m (fp + 493)) * ef m 32
    ∧ cell m (cell m (fp + 2371) + 2) = 28
    ∧ cell m (cell m (fp + 2371) + 3) = 6
    ∧ cell m (cell m (fp + 2371) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2371))
    ∧ cell m (cell m (fp + 2371) + 5) = cell m (fp + 2372)
    ∧ cell m (fp + 2373) = fp + 2374
    ∧ ef m (fp + 2374) = ef m (cell m (fp + 2310)) + ef m (cell m (fp + 2372))
    ∧ ef m (fp + 2379) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2352)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2384) = fp + 2385
    ∧ 1 = cell m (fp + 2385)
    ∧ ef m (fp + 2386) = EF.ofBase (cell m (cell m (fp + 2384))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2391) = ef m (fp + 2379) + ef m (fp + 2386)
    ∧ cell m (fp + 2396) = fp + 2397
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2391) + ef m (fp + 2397)
    ∧ ef m (fp + 2402) = ef m (cell m (fp + 2372)) * ef m (cell m (fp + 2396))
    ∧ ef m (fp + 2407) = ef m (fp + 2344) + ef m (fp + 2402)
    ∧ cell m (cell m (fp + 2412) + 2) = cell m (fp + 2350)
    ∧ Received permute m 1 (cell m (cell m (fp + 2412) + 2)) (cell m (cell m (fp + 2412) + 3)) (cell m (cell m (fp + 2412) + 4))
    ∧ cell m (cell m (fp + 2412) + 3) = cell m (fp + 2413)
    ∧ cell m (cell m (fp + 2412) + 4) = cell m (fp + 2414)
    ∧ cell m (cell m (fp + 2414) + 5) = 0
    ∧ cell m (cell m (fp + 2414) + 6) = 0
    ∧ cell m (cell m (fp + 2414) + 7) = 0
    ∧ cell m (fp + 494) = cell m (fp + 2414)
    ∧ cell m (fp + 2415) = fp + 2416
    ∧ cell m (fp + 2426) = fp + 2427
    ∧ cell m (fp + 2432) = fp + 2433
    ∧ 2 = cell m (fp + 2433)
    ∧ ef m (fp + 2427) = EF.ofBase (cell m (cell m (fp + 2432))) + ef m (cell m (fp + 481))
    ∧ ef m (fp + 2416) = ef m (cell m (fp + 2426)) * ef m 32
    ∧ ef m (fp + 2421) = ef m (cell m (fp + 494)) * ef m 32
    ∧ cell m (cell m (fp + 2434) + 2) = 29
    ∧ cell m (cell m (fp + 2434) + 3) = 6
    ∧ cell m (cell m (fp + 2434) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2434))
    ∧ cell m (cell m (fp + 2434) + 5) = cell m (fp + 2435)
    ∧ cell m (fp + 2436) = fp + 2437
    ∧ ef m (fp + 2437) = ef m (cell m (fp + 2373)) + ef m (cell m (fp + 2435))
    ∧ ef m (fp + 2442) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2415)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2447) = fp + 2448
    ∧ 1 = cell m (fp + 2448)
    ∧ ef m (fp + 2449) = EF.ofBase (cell m (cell m (fp + 2447))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2454) = ef m (fp + 2442) + ef m (fp + 2449)
    ∧ cell m (fp + 2459) = fp + 2460
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2454) + ef m (fp + 2460)
    ∧ ef m (fp + 2465) = ef m (cell m (fp + 2435)) * ef m (cell m (fp + 2459))
    ∧ ef m (fp + 2470) = ef m (fp + 2407) + ef m (fp + 2465)
    ∧ cell m (cell m (fp + 2475) + 2) = cell m (fp + 2413)
    ∧ Received permute m 1 (cell m (cell m (fp + 2475) + 2)) (cell m (cell m (fp + 2475) + 3)) (cell m (cell m (fp + 2475) + 4))
    ∧ cell m (cell m (fp + 2475) + 3) = cell m (fp + 2476)
    ∧ cell m (cell m (fp + 2475) + 4) = cell m (fp + 2477)
    ∧ cell m (cell m (fp + 2477) + 5) = 0
    ∧ cell m (cell m (fp + 2477) + 6) = 0
    ∧ cell m (cell m (fp + 2477) + 7) = 0
    ∧ cell m (fp + 495) = cell m (fp + 2477)
    ∧ cell m (fp + 2478) = fp + 2479
    ∧ cell m (fp + 2489) = fp + 2490
    ∧ cell m (fp + 2495) = fp + 2496
    ∧ 3 = cell m (fp + 2496)
    ∧ ef m (fp + 2490) = EF.ofBase (cell m (cell m (fp + 2495))) + ef m (cell m (fp + 481))
    ∧ ef m (fp + 2479) = ef m (cell m (fp + 2489)) * ef m 32
    ∧ ef m (fp + 2484) = ef m (cell m (fp + 495)) * ef m 32
    ∧ cell m (cell m (fp + 2497) + 2) = 30
    ∧ cell m (cell m (fp + 2497) + 3) = 6
    ∧ cell m (cell m (fp + 2497) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2497))
    ∧ cell m (cell m (fp + 2497) + 5) = cell m (fp + 2498)
    ∧ cell m (fp + 2499) = fp + 2500
    ∧ ef m (fp + 2500) = ef m (cell m (fp + 2436)) + ef m (cell m (fp + 2498))
    ∧ ef m (fp + 2505) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2478)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2510) = fp + 2511
    ∧ 1 = cell m (fp + 2511)
    ∧ ef m (fp + 2512) = EF.ofBase (cell m (cell m (fp + 2510))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2517) = ef m (fp + 2505) + ef m (fp + 2512)
    ∧ cell m (fp + 2522) = fp + 2523
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2517) + ef m (fp + 2523)
    ∧ ef m (fp + 2528) = ef m (cell m (fp + 2498)) * ef m (cell m (fp + 2522))
    ∧ ef m (fp + 2533) = ef m (fp + 2470) + ef m (fp + 2528)
    ∧ cell m (cell m (fp + 2538) + 2) = cell m (fp + 2476)
    ∧ Received permute m 1 (cell m (cell m (fp + 2538) + 2)) (cell m (cell m (fp + 2538) + 3)) (cell m (cell m (fp + 2538) + 4))
    ∧ cell m (cell m (fp + 2538) + 3) = cell m (fp + 2539)
    ∧ cell m (cell m (fp + 2538) + 4) = cell m (fp + 2540)
    ∧ cell m (cell m (fp + 2540) + 5) = 0
    ∧ cell m (cell m (fp + 2540) + 6) = 0
    ∧ cell m (cell m (fp + 2540) + 7) = 0
    ∧ cell m (fp + 496) = cell m (fp + 2540)
    ∧ cell m (fp + 2541) = fp + 2542
    ∧ cell m (fp + 2552) = fp + 2553
    ∧ cell m (fp + 2558) = fp + 2559
    ∧ 4 = cell m (fp + 2559)
    ∧ ef m (fp + 2553) = EF.ofBase (cell m (cell m (fp + 2558))) + ef m (cell m (fp + 481))
    ∧ ef m (fp + 2542) = ef m (cell m (fp + 2552)) * ef m 32
    ∧ ef m (fp + 2547) = ef m (cell m (fp + 496)) * ef m 32
    ∧ cell m (cell m (fp + 2560) + 2) = 31
    ∧ cell m (cell m (fp + 2560) + 3) = 6
    ∧ cell m (cell m (fp + 2560) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2560))
    ∧ cell m (cell m (fp + 2560) + 5) = cell m (fp + 2561)
    ∧ ef m (fp + 2562) = ef m (cell m (fp + 2499)) + ef m (cell m (fp + 2561))
    ∧ ef m (fp + 2567) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2541)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2572) = fp + 2573
    ∧ 1 = cell m (fp + 2573)
    ∧ ef m (fp + 2574) = EF.ofBase (cell m (cell m (fp + 2572))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2579) = ef m (fp + 2567) + ef m (fp + 2574)
    ∧ cell m (fp + 2584) = fp + 2585
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2579) + ef m (fp + 2585)
    ∧ ef m (fp + 2590) = ef m (cell m (fp + 2561)) * ef m (cell m (fp + 2584))
    ∧ ef m (fp + 2595) = ef m (fp + 2533) + ef m (fp + 2590)
    ∧ cell m (fp + 2600) = cell m (fp + 73) + 45
    ∧ cell m (fp + 357) = cell m (fp + 2600)
    ∧ cell m (cell m (fp + 2601) + 2) = 256
    ∧ cell m (cell m (fp + 2601) + 3) = 9
    ∧ cell m (cell m (fp + 2601) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2601))

end Rec6

namespace Rec7

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 2601) + 5) = cell m (fp + 2602)
    ∧ cell m (cell m (fp + 2603) + 2) = cell m (fp + 2539)
    ∧ Received permute m 1 (cell m (cell m (fp + 2603) + 2)) (cell m (cell m (fp + 2603) + 3)) (cell m (cell m (fp + 2603) + 4))
    ∧ cell m (cell m (fp + 2603) + 3) = cell m (fp + 2604)
    ∧ cell m (cell m (fp + 2603) + 4) = cell m (fp + 2605)
    ∧ cell m (cell m (fp + 2605) + 5) = 0
    ∧ cell m (cell m (fp + 2605) + 6) = 0
    ∧ cell m (cell m (fp + 2605) + 7) = 0
    ∧ ef m (fp + 2606) = ef m (cell m (fp + 2602)) * ef m (cell m (fp + 2605))
    ∧ cell m (fp + 2611) = fp + 2612
    ∧ ef m (fp + 2612) = ef m (fp + 2562) + ef m (fp + 2606)
    ∧ cell m (cell m (fp + 2617) + 2) = cell m (fp + 2604)
    ∧ Received permute m 1 (cell m (cell m (fp + 2617) + 2)) (cell m (cell m (fp + 2617) + 3)) (cell m (cell m (fp + 2617) + 4))
    ∧ cell m (cell m (fp + 2617) + 3) = cell m (fp + 2618)
    ∧ cell m (cell m (fp + 2617) + 4) = cell m (fp + 2619)
    ∧ cell m (cell m (fp + 2619) + 5) = 0
    ∧ cell m (cell m (fp + 2619) + 6) = 0
    ∧ cell m (cell m (fp + 2619) + 7) = 0
    ∧ ef m (fp + 2620) = ef m (cell m (fp + 2602)) * ef m (cell m (fp + 2619))
    ∧ ef m (fp + 2625) = ef m (fp + 2595) + ef m (fp + 2620)
    ∧ ef m (fp + 335) = ef m (cell m (fp + 2605)) * ef m 32
    ∧ ef m (fp + 350) = ef m (cell m (fp + 2619)) * ef m 32
    ∧ cell m (cell m (fp + 2630) + 2) = cell m (fp + 2618)
    ∧ Received permute m 2 (cell m (cell m (fp + 2630) + 2)) (cell m (cell m (fp + 2630) + 3)) (cell m (cell m (fp + 2630) + 4))
    ∧ cell m (cell m (fp + 2630) + 3) = cell m (fp + 2631)
    ∧ cell m (cell m (fp + 2630) + 4) = cell m (fp + 2632)
    ∧ cell m (cell m (fp + 2632) + 10) = 0
    ∧ cell m (cell m (fp + 2632) + 11) = 0
    ∧ cell m (cell m (fp + 2632) + 12) = 0
    ∧ cell m (cell m (fp + 2632) + 13) = 0
    ∧ cell m (cell m (fp + 2632) + 14) = 0
    ∧ cell m (cell m (fp + 2632) + 15) = 0
    ∧ cell m (fp + 585) = cell m (fp + 2632)
    ∧ cell m (fp + 588) = cell m (fp + 2632) + 5
    ∧ cell m (fp + 2633) = fp + 2634
    ∧ ef m (fp + 2634) = ef m (cell m (fp + 585)) * ef m 32
    ∧ ef m (fp + 2639) = ef m (cell m (fp + 588)) * ef m 32
    ∧ cell m (cell m (fp + 2644) + 2) = 257
    ∧ cell m (cell m (fp + 2644) + 3) = 9
    ∧ cell m (cell m (fp + 2644) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2644))
    ∧ cell m (cell m (fp + 2644) + 5) = cell m (fp + 2645)
    ∧ cell m (fp + 2646) = fp + 2647
    ∧ ef m (fp + 2647) = ef m (cell m (fp + 2611)) + ef m (cell m (fp + 2645))
    ∧ ef m (fp + 2652) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2633)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2657) = fp + 2658
    ∧ 1 = cell m (fp + 2658)
    ∧ ef m (fp + 2659) = EF.ofBase (cell m (cell m (fp + 2657))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2664) = ef m (fp + 2652) + ef m (fp + 2659)
    ∧ cell m (fp + 2669) = fp + 2670
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2664) + ef m (fp + 2670)
    ∧ ef m (fp + 2675) = ef m (cell m (fp + 2645)) * ef m (cell m (fp + 2669))
    ∧ ef m (fp + 2680) = ef m (fp + 2625) + ef m (fp + 2675)
    ∧ cell m (cell m (fp + 2685) + 2) = cell m (fp + 2631)
    ∧ Received permute m 1 (cell m (cell m (fp + 2685) + 2)) (cell m (cell m (fp + 2685) + 3)) (cell m (cell m (fp + 2685) + 4))
    ∧ cell m (cell m (fp + 2685) + 3) = cell m (fp + 2686)
    ∧ cell m (cell m (fp + 2685) + 4) = cell m (fp + 2687)
    ∧ cell m (cell m (fp + 2687) + 5) = 0
    ∧ cell m (cell m (fp + 2687) + 6) = 0
    ∧ cell m (cell m (fp + 2687) + 7) = 0
    ∧ cell m (fp + 589) = cell m (fp + 2687)
    ∧ cell m (fp + 2688) = fp + 2689
    ∧ cell m (fp + 2699) = fp + 2700
    ∧ cell m (fp + 2705) = fp + 2706
    ∧ 1 = cell m (fp + 2706)
    ∧ ef m (fp + 2700) = EF.ofBase (cell m (cell m (fp + 2705))) + ef m (cell m (fp + 585))
    ∧ ef m (fp + 2689) = ef m (cell m (fp + 2699)) * ef m 32
    ∧ ef m (fp + 2694) = ef m (cell m (fp + 589)) * ef m 32
    ∧ cell m (cell m (fp + 2707) + 2) = 258
    ∧ cell m (cell m (fp + 2707) + 3) = 9
    ∧ cell m (cell m (fp + 2707) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2707))
    ∧ cell m (cell m (fp + 2707) + 5) = cell m (fp + 2708)
    ∧ cell m (fp + 2709) = fp + 2710
    ∧ ef m (fp + 2710) = ef m (cell m (fp + 2646)) + ef m (cell m (fp + 2708))
    ∧ ef m (fp + 2715) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2688)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2720) = fp + 2721
    ∧ 1 = cell m (fp + 2721)
    ∧ ef m (fp + 2722) = EF.ofBase (cell m (cell m (fp + 2720))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2727) = ef m (fp + 2715) + ef m (fp + 2722)
    ∧ cell m (fp + 2732) = fp + 2733
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2727) + ef m (fp + 2733)
    ∧ ef m (fp + 2738) = ef m (cell m (fp + 2708)) * ef m (cell m (fp + 2732))
    ∧ ef m (fp + 2743) = ef m (fp + 2680) + ef m (fp + 2738)
    ∧ cell m (cell m (fp + 2748) + 2) = cell m (fp + 2686)
    ∧ Received permute m 1 (cell m (cell m (fp + 2748) + 2)) (cell m (cell m (fp + 2748) + 3)) (cell m (cell m (fp + 2748) + 4))
    ∧ cell m (cell m (fp + 2748) + 3) = cell m (fp + 2749)
    ∧ cell m (cell m (fp + 2748) + 4) = cell m (fp + 2750)
    ∧ cell m (cell m (fp + 2750) + 5) = 0
    ∧ cell m (cell m (fp + 2750) + 6) = 0
    ∧ cell m (cell m (fp + 2750) + 7) = 0
    ∧ cell m (fp + 590) = cell m (fp + 2750)
    ∧ cell m (fp + 2751) = fp + 2752
    ∧ cell m (fp + 2762) = fp + 2763
    ∧ cell m (fp + 2768) = fp + 2769
    ∧ 2 = cell m (fp + 2769)
    ∧ ef m (fp + 2763) = EF.ofBase (cell m (cell m (fp + 2768))) + ef m (cell m (fp + 585))
    ∧ ef m (fp + 2752) = ef m (cell m (fp + 2762)) * ef m 32
    ∧ ef m (fp + 2757) = ef m (cell m (fp + 590)) * ef m 32
    ∧ cell m (cell m (fp + 2770) + 2) = 259
    ∧ cell m (cell m (fp + 2770) + 3) = 9
    ∧ cell m (cell m (fp + 2770) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2770))
    ∧ cell m (cell m (fp + 2770) + 5) = cell m (fp + 2771)
    ∧ cell m (fp + 2772) = fp + 2773
    ∧ ef m (fp + 2773) = ef m (cell m (fp + 2709)) + ef m (cell m (fp + 2771))
    ∧ ef m (fp + 2778) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2751)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2783) = fp + 2784
    ∧ 1 = cell m (fp + 2784)
    ∧ ef m (fp + 2785) = EF.ofBase (cell m (cell m (fp + 2783))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2790) = ef m (fp + 2778) + ef m (fp + 2785)
    ∧ cell m (fp + 2795) = fp + 2796
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2790) + ef m (fp + 2796)
    ∧ ef m (fp + 2801) = ef m (cell m (fp + 2771)) * ef m (cell m (fp + 2795))
    ∧ ef m (fp + 2806) = ef m (fp + 2743) + ef m (fp + 2801)
    ∧ cell m (cell m (fp + 2811) + 2) = cell m (fp + 2749)
    ∧ Received permute m 1 (cell m (cell m (fp + 2811) + 2)) (cell m (cell m (fp + 2811) + 3)) (cell m (cell m (fp + 2811) + 4))
    ∧ cell m (cell m (fp + 2811) + 3) = cell m (fp + 2812)
    ∧ cell m (cell m (fp + 2811) + 4) = cell m (fp + 2813)
    ∧ cell m (cell m (fp + 2813) + 5) = 0
    ∧ cell m (cell m (fp + 2813) + 6) = 0
    ∧ cell m (cell m (fp + 2813) + 7) = 0
    ∧ cell m (fp + 591) = cell m (fp + 2813)
    ∧ cell m (fp + 2814) = fp + 2815
    ∧ cell m (fp + 2825) = fp + 2826
    ∧ cell m (fp + 2831) = fp + 2832
    ∧ 3 = cell m (fp + 2832)
    ∧ ef m (fp + 2826) = EF.ofBase (cell m (cell m (fp + 2831))) + ef m (cell m (fp + 585))
    ∧ ef m (fp + 2815) = ef m (cell m (fp + 2825)) * ef m 32
    ∧ ef m (fp + 2820) = ef m (cell m (fp + 591)) * ef m 32
    ∧ cell m (cell m (fp + 2833) + 2) = 260
    ∧ cell m (cell m (fp + 2833) + 3) = 9
    ∧ cell m (cell m (fp + 2833) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2833))

end Rec7

namespace Rec8

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 2833) + 5) = cell m (fp + 2834)
    ∧ cell m (fp + 2835) = fp + 2836
    ∧ ef m (fp + 2836) = ef m (cell m (fp + 2772)) + ef m (cell m (fp + 2834))
    ∧ ef m (fp + 2841) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2814)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2846) = fp + 2847
    ∧ 1 = cell m (fp + 2847)
    ∧ ef m (fp + 2848) = EF.ofBase (cell m (cell m (fp + 2846))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2853) = ef m (fp + 2841) + ef m (fp + 2848)
    ∧ cell m (fp + 2858) = fp + 2859
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2853) + ef m (fp + 2859)
    ∧ ef m (fp + 2864) = ef m (cell m (fp + 2834)) * ef m (cell m (fp + 2858))
    ∧ ef m (fp + 2869) = ef m (fp + 2806) + ef m (fp + 2864)
    ∧ cell m (cell m (fp + 2874) + 2) = cell m (fp + 2812)
    ∧ Received permute m 2 (cell m (cell m (fp + 2874) + 2)) (cell m (cell m (fp + 2874) + 3)) (cell m (cell m (fp + 2874) + 4))
    ∧ cell m (cell m (fp + 2874) + 3) = cell m (fp + 2875)
    ∧ cell m (cell m (fp + 2874) + 4) = cell m (fp + 2876)
    ∧ cell m (cell m (fp + 2876) + 10) = 0
    ∧ cell m (cell m (fp + 2876) + 11) = 0
    ∧ cell m (cell m (fp + 2876) + 12) = 0
    ∧ cell m (cell m (fp + 2876) + 13) = 0
    ∧ cell m (cell m (fp + 2876) + 14) = 0
    ∧ cell m (cell m (fp + 2876) + 15) = 0
    ∧ cell m (fp + 586) = cell m (fp + 2876)
    ∧ cell m (fp + 592) = cell m (fp + 2876) + 5
    ∧ cell m (fp + 2877) = fp + 2878
    ∧ ef m (fp + 2878) = ef m (cell m (fp + 586)) * ef m 32
    ∧ ef m (fp + 2883) = ef m (cell m (fp + 592)) * ef m 32
    ∧ cell m (cell m (fp + 2888) + 2) = 261
    ∧ cell m (cell m (fp + 2888) + 3) = 9
    ∧ cell m (cell m (fp + 2888) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2888))
    ∧ cell m (cell m (fp + 2888) + 5) = cell m (fp + 2889)
    ∧ cell m (fp + 2890) = fp + 2891
    ∧ ef m (fp + 2891) = ef m (cell m (fp + 2835)) + ef m (cell m (fp + 2889))
    ∧ ef m (fp + 2896) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2877)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2901) = fp + 2902
    ∧ 1 = cell m (fp + 2902)
    ∧ ef m (fp + 2903) = EF.ofBase (cell m (cell m (fp + 2901))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2908) = ef m (fp + 2896) + ef m (fp + 2903)
    ∧ cell m (fp + 2913) = fp + 2914
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2908) + ef m (fp + 2914)
    ∧ ef m (fp + 2919) = ef m (cell m (fp + 2889)) * ef m (cell m (fp + 2913))
    ∧ ef m (fp + 2924) = ef m (fp + 2869) + ef m (fp + 2919)
    ∧ cell m (cell m (fp + 2929) + 2) = cell m (fp + 2875)
    ∧ Received permute m 1 (cell m (cell m (fp + 2929) + 2)) (cell m (cell m (fp + 2929) + 3)) (cell m (cell m (fp + 2929) + 4))
    ∧ cell m (cell m (fp + 2929) + 3) = cell m (fp + 2930)
    ∧ cell m (cell m (fp + 2929) + 4) = cell m (fp + 2931)
    ∧ cell m (cell m (fp + 2931) + 5) = 0
    ∧ cell m (cell m (fp + 2931) + 6) = 0
    ∧ cell m (cell m (fp + 2931) + 7) = 0
    ∧ cell m (fp + 593) = cell m (fp + 2931)
    ∧ cell m (fp + 2932) = fp + 2933
    ∧ cell m (fp + 2943) = fp + 2944
    ∧ cell m (fp + 2949) = fp + 2950
    ∧ 1 = cell m (fp + 2950)
    ∧ ef m (fp + 2944) = EF.ofBase (cell m (cell m (fp + 2949))) + ef m (cell m (fp + 586))
    ∧ ef m (fp + 2933) = ef m (cell m (fp + 2943)) * ef m 32
    ∧ ef m (fp + 2938) = ef m (cell m (fp + 593)) * ef m 32
    ∧ cell m (cell m (fp + 2951) + 2) = 262
    ∧ cell m (cell m (fp + 2951) + 3) = 9
    ∧ cell m (cell m (fp + 2951) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 2951))
    ∧ cell m (cell m (fp + 2951) + 5) = cell m (fp + 2952)
    ∧ cell m (fp + 2953) = fp + 2954
    ∧ ef m (fp + 2954) = ef m (cell m (fp + 2890)) + ef m (cell m (fp + 2952))
    ∧ ef m (fp + 2959) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2932)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 2964) = fp + 2965
    ∧ 1 = cell m (fp + 2965)
    ∧ ef m (fp + 2966) = EF.ofBase (cell m (cell m (fp + 2964))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 2971) = ef m (fp + 2959) + ef m (fp + 2966)
    ∧ cell m (fp + 2976) = fp + 2977
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 2971) + ef m (fp + 2977)
    ∧ ef m (fp + 2982) = ef m (cell m (fp + 2952)) * ef m (cell m (fp + 2976))
    ∧ ef m (fp + 2987) = ef m (fp + 2924) + ef m (fp + 2982)
    ∧ cell m (cell m (fp + 2992) + 2) = cell m (fp + 2930)
    ∧ Received permute m 1 (cell m (cell m (fp + 2992) + 2)) (cell m (cell m (fp + 2992) + 3)) (cell m (cell m (fp + 2992) + 4))
    ∧ cell m (cell m (fp + 2992) + 3) = cell m (fp + 2993)
    ∧ cell m (cell m (fp + 2992) + 4) = cell m (fp + 2994)
    ∧ cell m (cell m (fp + 2994) + 5) = 0
    ∧ cell m (cell m (fp + 2994) + 6) = 0
    ∧ cell m (cell m (fp + 2994) + 7) = 0
    ∧ cell m (fp + 594) = cell m (fp + 2994)
    ∧ cell m (fp + 2995) = fp + 2996
    ∧ cell m (fp + 3006) = fp + 3007
    ∧ cell m (fp + 3012) = fp + 3013
    ∧ 2 = cell m (fp + 3013)
    ∧ ef m (fp + 3007) = EF.ofBase (cell m (cell m (fp + 3012))) + ef m (cell m (fp + 586))
    ∧ ef m (fp + 2996) = ef m (cell m (fp + 3006)) * ef m 32
    ∧ ef m (fp + 3001) = ef m (cell m (fp + 594)) * ef m 32
    ∧ cell m (cell m (fp + 3014) + 2) = 263
    ∧ cell m (cell m (fp + 3014) + 3) = 9
    ∧ cell m (cell m (fp + 3014) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3014))
    ∧ cell m (cell m (fp + 3014) + 5) = cell m (fp + 3015)
    ∧ cell m (fp + 3016) = fp + 3017
    ∧ ef m (fp + 3017) = ef m (cell m (fp + 2953)) + ef m (cell m (fp + 3015))
    ∧ ef m (fp + 3022) = extVal m ExtensionOp.dotProduct false (cell m (fp + 2995)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3027) = fp + 3028
    ∧ 1 = cell m (fp + 3028)
    ∧ ef m (fp + 3029) = EF.ofBase (cell m (cell m (fp + 3027))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3034) = ef m (fp + 3022) + ef m (fp + 3029)
    ∧ cell m (fp + 3039) = fp + 3040
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3034) + ef m (fp + 3040)
    ∧ ef m (fp + 3045) = ef m (cell m (fp + 3015)) * ef m (cell m (fp + 3039))
    ∧ ef m (fp + 3050) = ef m (fp + 2987) + ef m (fp + 3045)
    ∧ cell m (cell m (fp + 3055) + 2) = cell m (fp + 2993)
    ∧ Received permute m 1 (cell m (cell m (fp + 3055) + 2)) (cell m (cell m (fp + 3055) + 3)) (cell m (cell m (fp + 3055) + 4))
    ∧ cell m (cell m (fp + 3055) + 3) = cell m (fp + 3056)
    ∧ cell m (cell m (fp + 3055) + 4) = cell m (fp + 3057)
    ∧ cell m (cell m (fp + 3057) + 5) = 0
    ∧ cell m (cell m (fp + 3057) + 6) = 0
    ∧ cell m (cell m (fp + 3057) + 7) = 0
    ∧ cell m (fp + 595) = cell m (fp + 3057)
    ∧ cell m (fp + 3058) = fp + 3059
    ∧ cell m (fp + 3069) = fp + 3070
    ∧ cell m (fp + 3075) = fp + 3076
    ∧ 3 = cell m (fp + 3076)
    ∧ ef m (fp + 3070) = EF.ofBase (cell m (cell m (fp + 3075))) + ef m (cell m (fp + 586))
    ∧ ef m (fp + 3059) = ef m (cell m (fp + 3069)) * ef m 32
    ∧ ef m (fp + 3064) = ef m (cell m (fp + 595)) * ef m 32
    ∧ cell m (cell m (fp + 3077) + 2) = 264
    ∧ cell m (cell m (fp + 3077) + 3) = 9
    ∧ cell m (cell m (fp + 3077) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3077))
    ∧ cell m (cell m (fp + 3077) + 5) = cell m (fp + 3078)
    ∧ cell m (fp + 3079) = fp + 3080
    ∧ ef m (fp + 3080) = ef m (cell m (fp + 3016)) + ef m (cell m (fp + 3078))
    ∧ ef m (fp + 3085) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3058)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3090) = fp + 3091
    ∧ 1 = cell m (fp + 3091)
    ∧ ef m (fp + 3092) = EF.ofBase (cell m (cell m (fp + 3090))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3097) = ef m (fp + 3085) + ef m (fp + 3092)
    ∧ cell m (fp + 3102) = fp + 3103
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3097) + ef m (fp + 3103)
    ∧ ef m (fp + 3108) = ef m (cell m (fp + 3078)) * ef m (cell m (fp + 3102))
    ∧ ef m (fp + 3113) = ef m (fp + 3050) + ef m (fp + 3108)
    ∧ cell m (cell m (fp + 3118) + 2) = cell m (fp + 3056)
    ∧ Received permute m 2 (cell m (cell m (fp + 3118) + 2)) (cell m (cell m (fp + 3118) + 3)) (cell m (cell m (fp + 3118) + 4))

end Rec8

namespace Rec9

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 3118) + 3) = cell m (fp + 3119)
    ∧ cell m (cell m (fp + 3118) + 4) = cell m (fp + 3120)
    ∧ cell m (cell m (fp + 3120) + 10) = 0
    ∧ cell m (cell m (fp + 3120) + 11) = 0
    ∧ cell m (cell m (fp + 3120) + 12) = 0
    ∧ cell m (cell m (fp + 3120) + 13) = 0
    ∧ cell m (cell m (fp + 3120) + 14) = 0
    ∧ cell m (cell m (fp + 3120) + 15) = 0
    ∧ cell m (fp + 579) = cell m (fp + 3120)
    ∧ cell m (fp + 596) = cell m (fp + 3120) + 5
    ∧ cell m (fp + 3121) = fp + 3122
    ∧ ef m (fp + 3122) = ef m (cell m (fp + 579)) * ef m 32
    ∧ ef m (fp + 3127) = ef m (cell m (fp + 596)) * ef m 32
    ∧ cell m (cell m (fp + 3132) + 2) = 265
    ∧ cell m (cell m (fp + 3132) + 3) = 9
    ∧ cell m (cell m (fp + 3132) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3132))
    ∧ cell m (cell m (fp + 3132) + 5) = cell m (fp + 3133)
    ∧ cell m (fp + 3134) = fp + 3135
    ∧ ef m (fp + 3135) = ef m (cell m (fp + 3079)) + ef m (cell m (fp + 3133))
    ∧ ef m (fp + 3140) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3121)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3145) = fp + 3146
    ∧ 1 = cell m (fp + 3146)
    ∧ ef m (fp + 3147) = EF.ofBase (cell m (cell m (fp + 3145))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3152) = ef m (fp + 3140) + ef m (fp + 3147)
    ∧ cell m (fp + 3157) = fp + 3158
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3152) + ef m (fp + 3158)
    ∧ ef m (fp + 3163) = ef m (cell m (fp + 3133)) * ef m (cell m (fp + 3157))
    ∧ ef m (fp + 3168) = ef m (fp + 3113) + ef m (fp + 3163)
    ∧ cell m (cell m (fp + 3173) + 2) = cell m (fp + 3119)
    ∧ Received permute m 1 (cell m (cell m (fp + 3173) + 2)) (cell m (cell m (fp + 3173) + 3)) (cell m (cell m (fp + 3173) + 4))
    ∧ cell m (cell m (fp + 3173) + 3) = cell m (fp + 3174)
    ∧ cell m (cell m (fp + 3173) + 4) = cell m (fp + 3175)
    ∧ cell m (cell m (fp + 3175) + 5) = 0
    ∧ cell m (cell m (fp + 3175) + 6) = 0
    ∧ cell m (cell m (fp + 3175) + 7) = 0
    ∧ cell m (fp + 597) = cell m (fp + 3175)
    ∧ cell m (fp + 3176) = fp + 3177
    ∧ cell m (fp + 3187) = fp + 3188
    ∧ cell m (fp + 3193) = fp + 3194
    ∧ 1 = cell m (fp + 3194)
    ∧ ef m (fp + 3188) = EF.ofBase (cell m (cell m (fp + 3193))) + ef m (cell m (fp + 579))
    ∧ ef m (fp + 3177) = ef m (cell m (fp + 3187)) * ef m 32
    ∧ ef m (fp + 3182) = ef m (cell m (fp + 597)) * ef m 32
    ∧ cell m (cell m (fp + 3195) + 2) = 266
    ∧ cell m (cell m (fp + 3195) + 3) = 9
    ∧ cell m (cell m (fp + 3195) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3195))
    ∧ cell m (cell m (fp + 3195) + 5) = cell m (fp + 3196)
    ∧ cell m (fp + 3197) = fp + 3198
    ∧ ef m (fp + 3198) = ef m (cell m (fp + 3134)) + ef m (cell m (fp + 3196))
    ∧ ef m (fp + 3203) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3176)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3208) = fp + 3209
    ∧ 1 = cell m (fp + 3209)
    ∧ ef m (fp + 3210) = EF.ofBase (cell m (cell m (fp + 3208))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3215) = ef m (fp + 3203) + ef m (fp + 3210)
    ∧ cell m (fp + 3220) = fp + 3221
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3215) + ef m (fp + 3221)
    ∧ ef m (fp + 3226) = ef m (cell m (fp + 3196)) * ef m (cell m (fp + 3220))
    ∧ ef m (fp + 3231) = ef m (fp + 3168) + ef m (fp + 3226)
    ∧ cell m (cell m (fp + 3236) + 2) = cell m (fp + 3174)
    ∧ Received permute m 1 (cell m (cell m (fp + 3236) + 2)) (cell m (cell m (fp + 3236) + 3)) (cell m (cell m (fp + 3236) + 4))
    ∧ cell m (cell m (fp + 3236) + 3) = cell m (fp + 3237)
    ∧ cell m (cell m (fp + 3236) + 4) = cell m (fp + 3238)
    ∧ cell m (cell m (fp + 3238) + 5) = 0
    ∧ cell m (cell m (fp + 3238) + 6) = 0
    ∧ cell m (cell m (fp + 3238) + 7) = 0
    ∧ cell m (fp + 598) = cell m (fp + 3238)
    ∧ cell m (fp + 3239) = fp + 3240
    ∧ cell m (fp + 3250) = fp + 3251
    ∧ cell m (fp + 3256) = fp + 3257
    ∧ 2 = cell m (fp + 3257)
    ∧ ef m (fp + 3251) = EF.ofBase (cell m (cell m (fp + 3256))) + ef m (cell m (fp + 579))
    ∧ ef m (fp + 3240) = ef m (cell m (fp + 3250)) * ef m 32
    ∧ ef m (fp + 3245) = ef m (cell m (fp + 598)) * ef m 32
    ∧ cell m (cell m (fp + 3258) + 2) = 267
    ∧ cell m (cell m (fp + 3258) + 3) = 9
    ∧ cell m (cell m (fp + 3258) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3258))
    ∧ cell m (cell m (fp + 3258) + 5) = cell m (fp + 3259)
    ∧ cell m (fp + 3260) = fp + 3261
    ∧ ef m (fp + 3261) = ef m (cell m (fp + 3197)) + ef m (cell m (fp + 3259))
    ∧ ef m (fp + 3266) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3239)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3271) = fp + 3272
    ∧ 1 = cell m (fp + 3272)
    ∧ ef m (fp + 3273) = EF.ofBase (cell m (cell m (fp + 3271))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3278) = ef m (fp + 3266) + ef m (fp + 3273)
    ∧ cell m (fp + 3283) = fp + 3284
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3278) + ef m (fp + 3284)
    ∧ ef m (fp + 3289) = ef m (cell m (fp + 3259)) * ef m (cell m (fp + 3283))
    ∧ ef m (fp + 3294) = ef m (fp + 3231) + ef m (fp + 3289)
    ∧ cell m (cell m (fp + 3299) + 2) = cell m (fp + 3237)
    ∧ Received permute m 1 (cell m (cell m (fp + 3299) + 2)) (cell m (cell m (fp + 3299) + 3)) (cell m (cell m (fp + 3299) + 4))
    ∧ cell m (cell m (fp + 3299) + 3) = cell m (fp + 3300)
    ∧ cell m (cell m (fp + 3299) + 4) = cell m (fp + 3301)
    ∧ cell m (cell m (fp + 3301) + 5) = 0
    ∧ cell m (cell m (fp + 3301) + 6) = 0
    ∧ cell m (cell m (fp + 3301) + 7) = 0
    ∧ cell m (fp + 599) = cell m (fp + 3301)
    ∧ cell m (fp + 3302) = fp + 3303
    ∧ cell m (fp + 3313) = fp + 3314
    ∧ cell m (fp + 3319) = fp + 3320
    ∧ 3 = cell m (fp + 3320)
    ∧ ef m (fp + 3314) = EF.ofBase (cell m (cell m (fp + 3319))) + ef m (cell m (fp + 579))
    ∧ ef m (fp + 3303) = ef m (cell m (fp + 3313)) * ef m 32
    ∧ ef m (fp + 3308) = ef m (cell m (fp + 599)) * ef m 32
    ∧ cell m (cell m (fp + 3321) + 2) = 268
    ∧ cell m (cell m (fp + 3321) + 3) = 9
    ∧ cell m (cell m (fp + 3321) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3321))
    ∧ cell m (cell m (fp + 3321) + 5) = cell m (fp + 3322)
    ∧ cell m (fp + 3323) = fp + 3324
    ∧ ef m (fp + 3324) = ef m (cell m (fp + 3260)) + ef m (cell m (fp + 3322))
    ∧ ef m (fp + 3329) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3302)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3334) = fp + 3335
    ∧ 1 = cell m (fp + 3335)
    ∧ ef m (fp + 3336) = EF.ofBase (cell m (cell m (fp + 3334))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3341) = ef m (fp + 3329) + ef m (fp + 3336)
    ∧ cell m (fp + 3346) = fp + 3347
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3341) + ef m (fp + 3347)
    ∧ ef m (fp + 3352) = ef m (cell m (fp + 3322)) * ef m (cell m (fp + 3346))
    ∧ ef m (fp + 3357) = ef m (fp + 3294) + ef m (fp + 3352)
    ∧ cell m (cell m (fp + 3362) + 2) = cell m (fp + 3300)
    ∧ Received permute m 1 (cell m (cell m (fp + 3362) + 2)) (cell m (cell m (fp + 3362) + 3)) (cell m (cell m (fp + 3362) + 4))
    ∧ cell m (cell m (fp + 3362) + 3) = cell m (fp + 3363)
    ∧ cell m (cell m (fp + 3362) + 4) = cell m (fp + 3364)
    ∧ cell m (cell m (fp + 3364) + 5) = 0
    ∧ cell m (cell m (fp + 3364) + 6) = 0
    ∧ cell m (cell m (fp + 3364) + 7) = 0
    ∧ cell m (fp + 600) = cell m (fp + 3364)
    ∧ cell m (fp + 3365) = fp + 3366
    ∧ cell m (fp + 3376) = fp + 3377
    ∧ cell m (fp + 3382) = fp + 3383
    ∧ 4 = cell m (fp + 3383)
    ∧ ef m (fp + 3377) = EF.ofBase (cell m (cell m (fp + 3382))) + ef m (cell m (fp + 579))
    ∧ ef m (fp + 3366) = ef m (cell m (fp + 3376)) * ef m 32
    ∧ ef m (fp + 3371) = ef m (cell m (fp + 600)) * ef m 32
    ∧ cell m (cell m (fp + 3384) + 2) = 269
    ∧ cell m (cell m (fp + 3384) + 3) = 9
    ∧ cell m (cell m (fp + 3384) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3384))

end Rec9

namespace Rec10

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 3384) + 5) = cell m (fp + 3385)
    ∧ cell m (fp + 3386) = fp + 3387
    ∧ ef m (fp + 3387) = ef m (cell m (fp + 3323)) + ef m (cell m (fp + 3385))
    ∧ ef m (fp + 3392) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3365)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3397) = fp + 3398
    ∧ 1 = cell m (fp + 3398)
    ∧ ef m (fp + 3399) = EF.ofBase (cell m (cell m (fp + 3397))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3404) = ef m (fp + 3392) + ef m (fp + 3399)
    ∧ cell m (fp + 3409) = fp + 3410
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3404) + ef m (fp + 3410)
    ∧ ef m (fp + 3415) = ef m (cell m (fp + 3385)) * ef m (cell m (fp + 3409))
    ∧ ef m (fp + 3420) = ef m (fp + 3357) + ef m (fp + 3415)
    ∧ cell m (cell m (fp + 3425) + 2) = cell m (fp + 3363)
    ∧ Received permute m 1 (cell m (cell m (fp + 3425) + 2)) (cell m (cell m (fp + 3425) + 3)) (cell m (cell m (fp + 3425) + 4))
    ∧ cell m (cell m (fp + 3425) + 3) = cell m (fp + 3426)
    ∧ cell m (cell m (fp + 3425) + 4) = cell m (fp + 3427)
    ∧ cell m (cell m (fp + 3427) + 5) = 0
    ∧ cell m (cell m (fp + 3427) + 6) = 0
    ∧ cell m (cell m (fp + 3427) + 7) = 0
    ∧ cell m (fp + 601) = cell m (fp + 3427)
    ∧ cell m (fp + 3428) = fp + 3429
    ∧ cell m (fp + 3439) = fp + 3440
    ∧ cell m (fp + 3445) = fp + 3446
    ∧ 5 = cell m (fp + 3446)
    ∧ ef m (fp + 3440) = EF.ofBase (cell m (cell m (fp + 3445))) + ef m (cell m (fp + 579))
    ∧ ef m (fp + 3429) = ef m (cell m (fp + 3439)) * ef m 32
    ∧ ef m (fp + 3434) = ef m (cell m (fp + 601)) * ef m 32
    ∧ cell m (cell m (fp + 3447) + 2) = 270
    ∧ cell m (cell m (fp + 3447) + 3) = 9
    ∧ cell m (cell m (fp + 3447) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3447))
    ∧ cell m (cell m (fp + 3447) + 5) = cell m (fp + 3448)
    ∧ cell m (fp + 3449) = fp + 3450
    ∧ ef m (fp + 3450) = ef m (cell m (fp + 3386)) + ef m (cell m (fp + 3448))
    ∧ ef m (fp + 3455) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3428)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3460) = fp + 3461
    ∧ 1 = cell m (fp + 3461)
    ∧ ef m (fp + 3462) = EF.ofBase (cell m (cell m (fp + 3460))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3467) = ef m (fp + 3455) + ef m (fp + 3462)
    ∧ cell m (fp + 3472) = fp + 3473
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3467) + ef m (fp + 3473)
    ∧ ef m (fp + 3478) = ef m (cell m (fp + 3448)) * ef m (cell m (fp + 3472))
    ∧ ef m (fp + 3483) = ef m (fp + 3420) + ef m (fp + 3478)
    ∧ cell m (cell m (fp + 3488) + 2) = cell m (fp + 3426)
    ∧ Received permute m 1 (cell m (cell m (fp + 3488) + 2)) (cell m (cell m (fp + 3488) + 3)) (cell m (cell m (fp + 3488) + 4))
    ∧ cell m (cell m (fp + 3488) + 3) = cell m (fp + 3489)
    ∧ cell m (cell m (fp + 3488) + 4) = cell m (fp + 3490)
    ∧ cell m (cell m (fp + 3490) + 5) = 0
    ∧ cell m (cell m (fp + 3490) + 6) = 0
    ∧ cell m (cell m (fp + 3490) + 7) = 0
    ∧ cell m (fp + 602) = cell m (fp + 3490)
    ∧ cell m (fp + 3491) = fp + 3492
    ∧ cell m (fp + 3502) = fp + 3503
    ∧ cell m (fp + 3508) = fp + 3509
    ∧ 6 = cell m (fp + 3509)
    ∧ ef m (fp + 3503) = EF.ofBase (cell m (cell m (fp + 3508))) + ef m (cell m (fp + 579))
    ∧ ef m (fp + 3492) = ef m (cell m (fp + 3502)) * ef m 32
    ∧ ef m (fp + 3497) = ef m (cell m (fp + 602)) * ef m 32
    ∧ cell m (cell m (fp + 3510) + 2) = 271
    ∧ cell m (cell m (fp + 3510) + 3) = 9
    ∧ cell m (cell m (fp + 3510) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3510))
    ∧ cell m (cell m (fp + 3510) + 5) = cell m (fp + 3511)
    ∧ cell m (fp + 3512) = fp + 3513
    ∧ ef m (fp + 3513) = ef m (cell m (fp + 3449)) + ef m (cell m (fp + 3511))
    ∧ ef m (fp + 3518) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3491)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3523) = fp + 3524
    ∧ 1 = cell m (fp + 3524)
    ∧ ef m (fp + 3525) = EF.ofBase (cell m (cell m (fp + 3523))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3530) = ef m (fp + 3518) + ef m (fp + 3525)
    ∧ cell m (fp + 3535) = fp + 3536
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3530) + ef m (fp + 3536)
    ∧ ef m (fp + 3541) = ef m (cell m (fp + 3511)) * ef m (cell m (fp + 3535))
    ∧ ef m (fp + 3546) = ef m (fp + 3483) + ef m (fp + 3541)
    ∧ cell m (cell m (fp + 3551) + 2) = cell m (fp + 3489)
    ∧ Received permute m 1 (cell m (cell m (fp + 3551) + 2)) (cell m (cell m (fp + 3551) + 3)) (cell m (cell m (fp + 3551) + 4))
    ∧ cell m (cell m (fp + 3551) + 3) = cell m (fp + 3552)
    ∧ cell m (cell m (fp + 3551) + 4) = cell m (fp + 3553)
    ∧ cell m (cell m (fp + 3553) + 5) = 0
    ∧ cell m (cell m (fp + 3553) + 6) = 0
    ∧ cell m (cell m (fp + 3553) + 7) = 0
    ∧ cell m (fp + 603) = cell m (fp + 3553)
    ∧ cell m (fp + 3554) = fp + 3555
    ∧ cell m (fp + 3565) = fp + 3566
    ∧ cell m (fp + 3571) = fp + 3572
    ∧ 7 = cell m (fp + 3572)
    ∧ ef m (fp + 3566) = EF.ofBase (cell m (cell m (fp + 3571))) + ef m (cell m (fp + 579))
    ∧ ef m (fp + 3555) = ef m (cell m (fp + 3565)) * ef m 32
    ∧ ef m (fp + 3560) = ef m (cell m (fp + 603)) * ef m 32
    ∧ cell m (cell m (fp + 3573) + 2) = 272
    ∧ cell m (cell m (fp + 3573) + 3) = 9
    ∧ cell m (cell m (fp + 3573) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3573))
    ∧ cell m (cell m (fp + 3573) + 5) = cell m (fp + 3574)
    ∧ cell m (fp + 3575) = fp + 3576
    ∧ ef m (fp + 3576) = ef m (cell m (fp + 3512)) + ef m (cell m (fp + 3574))
    ∧ ef m (fp + 3581) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3554)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3586) = fp + 3587
    ∧ 1 = cell m (fp + 3587)
    ∧ ef m (fp + 3588) = EF.ofBase (cell m (cell m (fp + 3586))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3593) = ef m (fp + 3581) + ef m (fp + 3588)
    ∧ cell m (fp + 3598) = fp + 3599
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3593) + ef m (fp + 3599)
    ∧ ef m (fp + 3604) = ef m (cell m (fp + 3574)) * ef m (cell m (fp + 3598))
    ∧ ef m (fp + 3609) = ef m (fp + 3546) + ef m (fp + 3604)
    ∧ cell m (cell m (fp + 3614) + 2) = cell m (fp + 3552)
    ∧ Received permute m 2 (cell m (cell m (fp + 3614) + 2)) (cell m (cell m (fp + 3614) + 3)) (cell m (cell m (fp + 3614) + 4))
    ∧ cell m (cell m (fp + 3614) + 3) = cell m (fp + 3615)
    ∧ cell m (cell m (fp + 3614) + 4) = cell m (fp + 3616)
    ∧ cell m (cell m (fp + 3616) + 10) = 0
    ∧ cell m (cell m (fp + 3616) + 11) = 0
    ∧ cell m (cell m (fp + 3616) + 12) = 0
    ∧ cell m (cell m (fp + 3616) + 13) = 0
    ∧ cell m (cell m (fp + 3616) + 14) = 0
    ∧ cell m (cell m (fp + 3616) + 15) = 0
    ∧ cell m (fp + 580) = cell m (fp + 3616)
    ∧ cell m (fp + 672) = cell m (fp + 3616) + 5
    ∧ cell m (fp + 3617) = fp + 3618
    ∧ ef m (fp + 3618) = ef m (cell m (fp + 580)) * ef m 32
    ∧ ef m (fp + 3623) = ef m (cell m (fp + 672)) * ef m 32
    ∧ cell m (cell m (fp + 3628) + 2) = 273
    ∧ cell m (cell m (fp + 3628) + 3) = 9
    ∧ cell m (cell m (fp + 3628) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3628))
    ∧ cell m (cell m (fp + 3628) + 5) = cell m (fp + 3629)
    ∧ cell m (fp + 3630) = fp + 3631
    ∧ ef m (fp + 3631) = ef m (cell m (fp + 3575)) + ef m (cell m (fp + 3629))
    ∧ ef m (fp + 3636) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3617)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3641) = fp + 3642
    ∧ 1 = cell m (fp + 3642)
    ∧ ef m (fp + 3643) = EF.ofBase (cell m (cell m (fp + 3641))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3648) = ef m (fp + 3636) + ef m (fp + 3643)
    ∧ cell m (fp + 3653) = fp + 3654
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3648) + ef m (fp + 3654)
    ∧ ef m (fp + 3659) = ef m (cell m (fp + 3629)) * ef m (cell m (fp + 3653))
    ∧ ef m (fp + 3664) = ef m (fp + 3609) + ef m (fp + 3659)
    ∧ cell m (cell m (fp + 3669) + 2) = cell m (fp + 3615)
    ∧ Received permute m 1 (cell m (cell m (fp + 3669) + 2)) (cell m (cell m (fp + 3669) + 3)) (cell m (cell m (fp + 3669) + 4))

end Rec10

namespace Rec11

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 3669) + 3) = cell m (fp + 3670)
    ∧ cell m (cell m (fp + 3669) + 4) = cell m (fp + 3671)
    ∧ cell m (cell m (fp + 3671) + 5) = 0
    ∧ cell m (cell m (fp + 3671) + 6) = 0
    ∧ cell m (cell m (fp + 3671) + 7) = 0
    ∧ cell m (fp + 673) = cell m (fp + 3671)
    ∧ cell m (fp + 3672) = fp + 3673
    ∧ cell m (fp + 3683) = fp + 3684
    ∧ cell m (fp + 3689) = fp + 3690
    ∧ 1 = cell m (fp + 3690)
    ∧ ef m (fp + 3684) = EF.ofBase (cell m (cell m (fp + 3689))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 3673) = ef m (cell m (fp + 3683)) * ef m 32
    ∧ ef m (fp + 3678) = ef m (cell m (fp + 673)) * ef m 32
    ∧ cell m (cell m (fp + 3691) + 2) = 274
    ∧ cell m (cell m (fp + 3691) + 3) = 9
    ∧ cell m (cell m (fp + 3691) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3691))
    ∧ cell m (cell m (fp + 3691) + 5) = cell m (fp + 3692)
    ∧ cell m (fp + 3693) = fp + 3694
    ∧ ef m (fp + 3694) = ef m (cell m (fp + 3630)) + ef m (cell m (fp + 3692))
    ∧ ef m (fp + 3699) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3672)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3704) = fp + 3705
    ∧ 1 = cell m (fp + 3705)
    ∧ ef m (fp + 3706) = EF.ofBase (cell m (cell m (fp + 3704))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3711) = ef m (fp + 3699) + ef m (fp + 3706)
    ∧ cell m (fp + 3716) = fp + 3717
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3711) + ef m (fp + 3717)
    ∧ ef m (fp + 3722) = ef m (cell m (fp + 3692)) * ef m (cell m (fp + 3716))
    ∧ ef m (fp + 3727) = ef m (fp + 3664) + ef m (fp + 3722)
    ∧ cell m (cell m (fp + 3732) + 2) = cell m (fp + 3670)
    ∧ Received permute m 1 (cell m (cell m (fp + 3732) + 2)) (cell m (cell m (fp + 3732) + 3)) (cell m (cell m (fp + 3732) + 4))
    ∧ cell m (cell m (fp + 3732) + 3) = cell m (fp + 3733)
    ∧ cell m (cell m (fp + 3732) + 4) = cell m (fp + 3734)
    ∧ cell m (cell m (fp + 3734) + 5) = 0
    ∧ cell m (cell m (fp + 3734) + 6) = 0
    ∧ cell m (cell m (fp + 3734) + 7) = 0
    ∧ cell m (fp + 674) = cell m (fp + 3734)
    ∧ cell m (fp + 3735) = fp + 3736
    ∧ cell m (fp + 3746) = fp + 3747
    ∧ cell m (fp + 3752) = fp + 3753
    ∧ 2 = cell m (fp + 3753)
    ∧ ef m (fp + 3747) = EF.ofBase (cell m (cell m (fp + 3752))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 3736) = ef m (cell m (fp + 3746)) * ef m 32
    ∧ ef m (fp + 3741) = ef m (cell m (fp + 674)) * ef m 32
    ∧ cell m (cell m (fp + 3754) + 2) = 275
    ∧ cell m (cell m (fp + 3754) + 3) = 9
    ∧ cell m (cell m (fp + 3754) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3754))
    ∧ cell m (cell m (fp + 3754) + 5) = cell m (fp + 3755)
    ∧ cell m (fp + 3756) = fp + 3757
    ∧ ef m (fp + 3757) = ef m (cell m (fp + 3693)) + ef m (cell m (fp + 3755))
    ∧ ef m (fp + 3762) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3735)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3767) = fp + 3768
    ∧ 1 = cell m (fp + 3768)
    ∧ ef m (fp + 3769) = EF.ofBase (cell m (cell m (fp + 3767))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3774) = ef m (fp + 3762) + ef m (fp + 3769)
    ∧ cell m (fp + 3779) = fp + 3780
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3774) + ef m (fp + 3780)
    ∧ ef m (fp + 3785) = ef m (cell m (fp + 3755)) * ef m (cell m (fp + 3779))
    ∧ ef m (fp + 3790) = ef m (fp + 3727) + ef m (fp + 3785)
    ∧ cell m (cell m (fp + 3795) + 2) = cell m (fp + 3733)
    ∧ Received permute m 1 (cell m (cell m (fp + 3795) + 2)) (cell m (cell m (fp + 3795) + 3)) (cell m (cell m (fp + 3795) + 4))
    ∧ cell m (cell m (fp + 3795) + 3) = cell m (fp + 3796)
    ∧ cell m (cell m (fp + 3795) + 4) = cell m (fp + 3797)
    ∧ cell m (cell m (fp + 3797) + 5) = 0
    ∧ cell m (cell m (fp + 3797) + 6) = 0
    ∧ cell m (cell m (fp + 3797) + 7) = 0
    ∧ cell m (fp + 675) = cell m (fp + 3797)
    ∧ cell m (fp + 3798) = fp + 3799
    ∧ cell m (fp + 3809) = fp + 3810
    ∧ cell m (fp + 3815) = fp + 3816
    ∧ 3 = cell m (fp + 3816)
    ∧ ef m (fp + 3810) = EF.ofBase (cell m (cell m (fp + 3815))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 3799) = ef m (cell m (fp + 3809)) * ef m 32
    ∧ ef m (fp + 3804) = ef m (cell m (fp + 675)) * ef m 32
    ∧ cell m (cell m (fp + 3817) + 2) = 276
    ∧ cell m (cell m (fp + 3817) + 3) = 9
    ∧ cell m (cell m (fp + 3817) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3817))
    ∧ cell m (cell m (fp + 3817) + 5) = cell m (fp + 3818)
    ∧ cell m (fp + 3819) = fp + 3820
    ∧ ef m (fp + 3820) = ef m (cell m (fp + 3756)) + ef m (cell m (fp + 3818))
    ∧ ef m (fp + 3825) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3798)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3830) = fp + 3831
    ∧ 1 = cell m (fp + 3831)
    ∧ ef m (fp + 3832) = EF.ofBase (cell m (cell m (fp + 3830))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3837) = ef m (fp + 3825) + ef m (fp + 3832)
    ∧ cell m (fp + 3842) = fp + 3843
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3837) + ef m (fp + 3843)
    ∧ ef m (fp + 3848) = ef m (cell m (fp + 3818)) * ef m (cell m (fp + 3842))
    ∧ ef m (fp + 3853) = ef m (fp + 3790) + ef m (fp + 3848)
    ∧ cell m (cell m (fp + 3858) + 2) = cell m (fp + 3796)
    ∧ Received permute m 1 (cell m (cell m (fp + 3858) + 2)) (cell m (cell m (fp + 3858) + 3)) (cell m (cell m (fp + 3858) + 4))
    ∧ cell m (cell m (fp + 3858) + 3) = cell m (fp + 3859)
    ∧ cell m (cell m (fp + 3858) + 4) = cell m (fp + 3860)
    ∧ cell m (cell m (fp + 3860) + 5) = 0
    ∧ cell m (cell m (fp + 3860) + 6) = 0
    ∧ cell m (cell m (fp + 3860) + 7) = 0
    ∧ cell m (fp + 676) = cell m (fp + 3860)
    ∧ cell m (fp + 3861) = fp + 3862
    ∧ cell m (fp + 3872) = fp + 3873
    ∧ cell m (fp + 3878) = fp + 3879
    ∧ 4 = cell m (fp + 3879)
    ∧ ef m (fp + 3873) = EF.ofBase (cell m (cell m (fp + 3878))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 3862) = ef m (cell m (fp + 3872)) * ef m 32
    ∧ ef m (fp + 3867) = ef m (cell m (fp + 676)) * ef m 32
    ∧ cell m (cell m (fp + 3880) + 2) = 277
    ∧ cell m (cell m (fp + 3880) + 3) = 9
    ∧ cell m (cell m (fp + 3880) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3880))
    ∧ cell m (cell m (fp + 3880) + 5) = cell m (fp + 3881)
    ∧ cell m (fp + 3882) = fp + 3883
    ∧ ef m (fp + 3883) = ef m (cell m (fp + 3819)) + ef m (cell m (fp + 3881))
    ∧ ef m (fp + 3888) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3861)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3893) = fp + 3894
    ∧ 1 = cell m (fp + 3894)
    ∧ ef m (fp + 3895) = EF.ofBase (cell m (cell m (fp + 3893))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3900) = ef m (fp + 3888) + ef m (fp + 3895)
    ∧ cell m (fp + 3905) = fp + 3906
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3900) + ef m (fp + 3906)
    ∧ ef m (fp + 3911) = ef m (cell m (fp + 3881)) * ef m (cell m (fp + 3905))
    ∧ ef m (fp + 3916) = ef m (fp + 3853) + ef m (fp + 3911)
    ∧ cell m (cell m (fp + 3921) + 2) = cell m (fp + 3859)
    ∧ Received permute m 1 (cell m (cell m (fp + 3921) + 2)) (cell m (cell m (fp + 3921) + 3)) (cell m (cell m (fp + 3921) + 4))
    ∧ cell m (cell m (fp + 3921) + 3) = cell m (fp + 3922)
    ∧ cell m (cell m (fp + 3921) + 4) = cell m (fp + 3923)
    ∧ cell m (cell m (fp + 3923) + 5) = 0
    ∧ cell m (cell m (fp + 3923) + 6) = 0
    ∧ cell m (cell m (fp + 3923) + 7) = 0
    ∧ cell m (fp + 677) = cell m (fp + 3923)
    ∧ cell m (fp + 3924) = fp + 3925
    ∧ cell m (fp + 3935) = fp + 3936
    ∧ cell m (fp + 3941) = fp + 3942
    ∧ 5 = cell m (fp + 3942)
    ∧ ef m (fp + 3936) = EF.ofBase (cell m (cell m (fp + 3941))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 3925) = ef m (cell m (fp + 3935)) * ef m 32
    ∧ ef m (fp + 3930) = ef m (cell m (fp + 677)) * ef m 32
    ∧ cell m (cell m (fp + 3943) + 2) = 278
    ∧ cell m (cell m (fp + 3943) + 3) = 9
    ∧ cell m (cell m (fp + 3943) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 3943))

end Rec11

namespace Rec12

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 3943) + 5) = cell m (fp + 3944)
    ∧ cell m (fp + 3945) = fp + 3946
    ∧ ef m (fp + 3946) = ef m (cell m (fp + 3882)) + ef m (cell m (fp + 3944))
    ∧ ef m (fp + 3951) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3924)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 3956) = fp + 3957
    ∧ 1 = cell m (fp + 3957)
    ∧ ef m (fp + 3958) = EF.ofBase (cell m (cell m (fp + 3956))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 3963) = ef m (fp + 3951) + ef m (fp + 3958)
    ∧ cell m (fp + 3968) = fp + 3969
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 3963) + ef m (fp + 3969)
    ∧ ef m (fp + 3974) = ef m (cell m (fp + 3944)) * ef m (cell m (fp + 3968))
    ∧ ef m (fp + 3979) = ef m (fp + 3916) + ef m (fp + 3974)
    ∧ cell m (cell m (fp + 3984) + 2) = cell m (fp + 3922)
    ∧ Received permute m 1 (cell m (cell m (fp + 3984) + 2)) (cell m (cell m (fp + 3984) + 3)) (cell m (cell m (fp + 3984) + 4))
    ∧ cell m (cell m (fp + 3984) + 3) = cell m (fp + 3985)
    ∧ cell m (cell m (fp + 3984) + 4) = cell m (fp + 3986)
    ∧ cell m (cell m (fp + 3986) + 5) = 0
    ∧ cell m (cell m (fp + 3986) + 6) = 0
    ∧ cell m (cell m (fp + 3986) + 7) = 0
    ∧ cell m (fp + 678) = cell m (fp + 3986)
    ∧ cell m (fp + 3987) = fp + 3988
    ∧ cell m (fp + 3998) = fp + 3999
    ∧ cell m (fp + 4004) = fp + 4005
    ∧ 6 = cell m (fp + 4005)
    ∧ ef m (fp + 3999) = EF.ofBase (cell m (cell m (fp + 4004))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 3988) = ef m (cell m (fp + 3998)) * ef m 32
    ∧ ef m (fp + 3993) = ef m (cell m (fp + 678)) * ef m 32
    ∧ cell m (cell m (fp + 4006) + 2) = 279
    ∧ cell m (cell m (fp + 4006) + 3) = 9
    ∧ cell m (cell m (fp + 4006) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4006))
    ∧ cell m (cell m (fp + 4006) + 5) = cell m (fp + 4007)
    ∧ cell m (fp + 4008) = fp + 4009
    ∧ ef m (fp + 4009) = ef m (cell m (fp + 3945)) + ef m (cell m (fp + 4007))
    ∧ ef m (fp + 4014) = extVal m ExtensionOp.dotProduct false (cell m (fp + 3987)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4019) = fp + 4020
    ∧ 1 = cell m (fp + 4020)
    ∧ ef m (fp + 4021) = EF.ofBase (cell m (cell m (fp + 4019))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4026) = ef m (fp + 4014) + ef m (fp + 4021)
    ∧ cell m (fp + 4031) = fp + 4032
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4026) + ef m (fp + 4032)
    ∧ ef m (fp + 4037) = ef m (cell m (fp + 4007)) * ef m (cell m (fp + 4031))
    ∧ ef m (fp + 4042) = ef m (fp + 3979) + ef m (fp + 4037)
    ∧ cell m (cell m (fp + 4047) + 2) = cell m (fp + 3985)
    ∧ Received permute m 1 (cell m (cell m (fp + 4047) + 2)) (cell m (cell m (fp + 4047) + 3)) (cell m (cell m (fp + 4047) + 4))
    ∧ cell m (cell m (fp + 4047) + 3) = cell m (fp + 4048)
    ∧ cell m (cell m (fp + 4047) + 4) = cell m (fp + 4049)
    ∧ cell m (cell m (fp + 4049) + 5) = 0
    ∧ cell m (cell m (fp + 4049) + 6) = 0
    ∧ cell m (cell m (fp + 4049) + 7) = 0
    ∧ cell m (fp + 679) = cell m (fp + 4049)
    ∧ cell m (fp + 4050) = fp + 4051
    ∧ cell m (fp + 4061) = fp + 4062
    ∧ cell m (fp + 4067) = fp + 4068
    ∧ 7 = cell m (fp + 4068)
    ∧ ef m (fp + 4062) = EF.ofBase (cell m (cell m (fp + 4067))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 4051) = ef m (cell m (fp + 4061)) * ef m 32
    ∧ ef m (fp + 4056) = ef m (cell m (fp + 679)) * ef m 32
    ∧ cell m (cell m (fp + 4069) + 2) = 280
    ∧ cell m (cell m (fp + 4069) + 3) = 9
    ∧ cell m (cell m (fp + 4069) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4069))
    ∧ cell m (cell m (fp + 4069) + 5) = cell m (fp + 4070)
    ∧ cell m (fp + 4071) = fp + 4072
    ∧ ef m (fp + 4072) = ef m (cell m (fp + 4008)) + ef m (cell m (fp + 4070))
    ∧ ef m (fp + 4077) = extVal m ExtensionOp.dotProduct false (cell m (fp + 4050)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4082) = fp + 4083
    ∧ 1 = cell m (fp + 4083)
    ∧ ef m (fp + 4084) = EF.ofBase (cell m (cell m (fp + 4082))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4089) = ef m (fp + 4077) + ef m (fp + 4084)
    ∧ cell m (fp + 4094) = fp + 4095
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4089) + ef m (fp + 4095)
    ∧ ef m (fp + 4100) = ef m (cell m (fp + 4070)) * ef m (cell m (fp + 4094))
    ∧ ef m (fp + 4105) = ef m (fp + 4042) + ef m (fp + 4100)
    ∧ cell m (cell m (fp + 4110) + 2) = cell m (fp + 4048)
    ∧ Received permute m 1 (cell m (cell m (fp + 4110) + 2)) (cell m (cell m (fp + 4110) + 3)) (cell m (cell m (fp + 4110) + 4))
    ∧ cell m (cell m (fp + 4110) + 3) = cell m (fp + 4111)
    ∧ cell m (cell m (fp + 4110) + 4) = cell m (fp + 4112)
    ∧ cell m (cell m (fp + 4112) + 5) = 0
    ∧ cell m (cell m (fp + 4112) + 6) = 0
    ∧ cell m (cell m (fp + 4112) + 7) = 0
    ∧ cell m (fp + 680) = cell m (fp + 4112)
    ∧ cell m (fp + 4113) = fp + 4114
    ∧ cell m (fp + 4124) = fp + 4125
    ∧ cell m (fp + 4130) = fp + 4131
    ∧ 8 = cell m (fp + 4131)
    ∧ ef m (fp + 4125) = EF.ofBase (cell m (cell m (fp + 4130))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 4114) = ef m (cell m (fp + 4124)) * ef m 32
    ∧ ef m (fp + 4119) = ef m (cell m (fp + 680)) * ef m 32
    ∧ cell m (cell m (fp + 4132) + 2) = 281
    ∧ cell m (cell m (fp + 4132) + 3) = 9
    ∧ cell m (cell m (fp + 4132) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4132))
    ∧ cell m (cell m (fp + 4132) + 5) = cell m (fp + 4133)
    ∧ cell m (fp + 4134) = fp + 4135
    ∧ ef m (fp + 4135) = ef m (cell m (fp + 4071)) + ef m (cell m (fp + 4133))
    ∧ ef m (fp + 4140) = extVal m ExtensionOp.dotProduct false (cell m (fp + 4113)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4145) = fp + 4146
    ∧ 1 = cell m (fp + 4146)
    ∧ ef m (fp + 4147) = EF.ofBase (cell m (cell m (fp + 4145))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4152) = ef m (fp + 4140) + ef m (fp + 4147)
    ∧ cell m (fp + 4157) = fp + 4158
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4152) + ef m (fp + 4158)
    ∧ ef m (fp + 4163) = ef m (cell m (fp + 4133)) * ef m (cell m (fp + 4157))
    ∧ ef m (fp + 4168) = ef m (fp + 4105) + ef m (fp + 4163)
    ∧ cell m (cell m (fp + 4173) + 2) = cell m (fp + 4111)
    ∧ Received permute m 1 (cell m (cell m (fp + 4173) + 2)) (cell m (cell m (fp + 4173) + 3)) (cell m (cell m (fp + 4173) + 4))
    ∧ cell m (cell m (fp + 4173) + 3) = cell m (fp + 4174)
    ∧ cell m (cell m (fp + 4173) + 4) = cell m (fp + 4175)
    ∧ cell m (cell m (fp + 4175) + 5) = 0
    ∧ cell m (cell m (fp + 4175) + 6) = 0
    ∧ cell m (cell m (fp + 4175) + 7) = 0
    ∧ cell m (fp + 681) = cell m (fp + 4175)
    ∧ cell m (fp + 4176) = fp + 4177
    ∧ cell m (fp + 4187) = fp + 4188
    ∧ cell m (fp + 4193) = fp + 4194
    ∧ 9 = cell m (fp + 4194)
    ∧ ef m (fp + 4188) = EF.ofBase (cell m (cell m (fp + 4193))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 4177) = ef m (cell m (fp + 4187)) * ef m 32
    ∧ ef m (fp + 4182) = ef m (cell m (fp + 681)) * ef m 32
    ∧ cell m (cell m (fp + 4195) + 2) = 282
    ∧ cell m (cell m (fp + 4195) + 3) = 9
    ∧ cell m (cell m (fp + 4195) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4195))
    ∧ cell m (cell m (fp + 4195) + 5) = cell m (fp + 4196)
    ∧ cell m (fp + 4197) = fp + 4198
    ∧ ef m (fp + 4198) = ef m (cell m (fp + 4134)) + ef m (cell m (fp + 4196))
    ∧ ef m (fp + 4203) = extVal m ExtensionOp.dotProduct false (cell m (fp + 4176)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4208) = fp + 4209
    ∧ 1 = cell m (fp + 4209)
    ∧ ef m (fp + 4210) = EF.ofBase (cell m (cell m (fp + 4208))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4215) = ef m (fp + 4203) + ef m (fp + 4210)
    ∧ cell m (fp + 4220) = fp + 4221
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4215) + ef m (fp + 4221)
    ∧ ef m (fp + 4226) = ef m (cell m (fp + 4196)) * ef m (cell m (fp + 4220))
    ∧ ef m (fp + 4231) = ef m (fp + 4168) + ef m (fp + 4226)
    ∧ cell m (cell m (fp + 4236) + 2) = cell m (fp + 4174)
    ∧ Received permute m 1 (cell m (cell m (fp + 4236) + 2)) (cell m (cell m (fp + 4236) + 3)) (cell m (cell m (fp + 4236) + 4))

end Rec12

namespace Rec13

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 4236) + 3) = cell m (fp + 4237)
    ∧ cell m (cell m (fp + 4236) + 4) = cell m (fp + 4238)
    ∧ cell m (cell m (fp + 4238) + 5) = 0
    ∧ cell m (cell m (fp + 4238) + 6) = 0
    ∧ cell m (cell m (fp + 4238) + 7) = 0
    ∧ cell m (fp + 682) = cell m (fp + 4238)
    ∧ cell m (fp + 4239) = fp + 4240
    ∧ cell m (fp + 4250) = fp + 4251
    ∧ cell m (fp + 4256) = fp + 4257
    ∧ 10 = cell m (fp + 4257)
    ∧ ef m (fp + 4251) = EF.ofBase (cell m (cell m (fp + 4256))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 4240) = ef m (cell m (fp + 4250)) * ef m 32
    ∧ ef m (fp + 4245) = ef m (cell m (fp + 682)) * ef m 32
    ∧ cell m (cell m (fp + 4258) + 2) = 283
    ∧ cell m (cell m (fp + 4258) + 3) = 9
    ∧ cell m (cell m (fp + 4258) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4258))
    ∧ cell m (cell m (fp + 4258) + 5) = cell m (fp + 4259)
    ∧ cell m (fp + 4260) = fp + 4261
    ∧ ef m (fp + 4261) = ef m (cell m (fp + 4197)) + ef m (cell m (fp + 4259))
    ∧ ef m (fp + 4266) = extVal m ExtensionOp.dotProduct false (cell m (fp + 4239)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4271) = fp + 4272
    ∧ 1 = cell m (fp + 4272)
    ∧ ef m (fp + 4273) = EF.ofBase (cell m (cell m (fp + 4271))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4278) = ef m (fp + 4266) + ef m (fp + 4273)
    ∧ cell m (fp + 4283) = fp + 4284
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4278) + ef m (fp + 4284)
    ∧ ef m (fp + 4289) = ef m (cell m (fp + 4259)) * ef m (cell m (fp + 4283))
    ∧ ef m (fp + 4294) = ef m (fp + 4231) + ef m (fp + 4289)
    ∧ cell m (cell m (fp + 4299) + 2) = cell m (fp + 4237)
    ∧ Received permute m 1 (cell m (cell m (fp + 4299) + 2)) (cell m (cell m (fp + 4299) + 3)) (cell m (cell m (fp + 4299) + 4))
    ∧ cell m (cell m (fp + 4299) + 3) = cell m (fp + 4300)
    ∧ cell m (cell m (fp + 4299) + 4) = cell m (fp + 4301)
    ∧ cell m (cell m (fp + 4301) + 5) = 0
    ∧ cell m (cell m (fp + 4301) + 6) = 0
    ∧ cell m (cell m (fp + 4301) + 7) = 0
    ∧ cell m (fp + 683) = cell m (fp + 4301)
    ∧ cell m (fp + 4302) = fp + 4303
    ∧ cell m (fp + 4313) = fp + 4314
    ∧ cell m (fp + 4319) = fp + 4320
    ∧ 11 = cell m (fp + 4320)
    ∧ ef m (fp + 4314) = EF.ofBase (cell m (cell m (fp + 4319))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 4303) = ef m (cell m (fp + 4313)) * ef m 32
    ∧ ef m (fp + 4308) = ef m (cell m (fp + 683)) * ef m 32
    ∧ cell m (cell m (fp + 4321) + 2) = 284
    ∧ cell m (cell m (fp + 4321) + 3) = 9
    ∧ cell m (cell m (fp + 4321) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4321))
    ∧ cell m (cell m (fp + 4321) + 5) = cell m (fp + 4322)
    ∧ cell m (fp + 4323) = fp + 4324
    ∧ ef m (fp + 4324) = ef m (cell m (fp + 4260)) + ef m (cell m (fp + 4322))
    ∧ ef m (fp + 4329) = extVal m ExtensionOp.dotProduct false (cell m (fp + 4302)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4334) = fp + 4335
    ∧ 1 = cell m (fp + 4335)
    ∧ ef m (fp + 4336) = EF.ofBase (cell m (cell m (fp + 4334))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4341) = ef m (fp + 4329) + ef m (fp + 4336)
    ∧ cell m (fp + 4346) = fp + 4347
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4341) + ef m (fp + 4347)
    ∧ ef m (fp + 4352) = ef m (cell m (fp + 4322)) * ef m (cell m (fp + 4346))
    ∧ ef m (fp + 4357) = ef m (fp + 4294) + ef m (fp + 4352)
    ∧ cell m (cell m (fp + 4362) + 2) = cell m (fp + 4300)
    ∧ Received permute m 1 (cell m (cell m (fp + 4362) + 2)) (cell m (cell m (fp + 4362) + 3)) (cell m (cell m (fp + 4362) + 4))
    ∧ cell m (cell m (fp + 4362) + 3) = cell m (fp + 4363)
    ∧ cell m (cell m (fp + 4362) + 4) = cell m (fp + 4364)
    ∧ cell m (cell m (fp + 4364) + 5) = 0
    ∧ cell m (cell m (fp + 4364) + 6) = 0
    ∧ cell m (cell m (fp + 4364) + 7) = 0
    ∧ cell m (fp + 684) = cell m (fp + 4364)
    ∧ cell m (fp + 4365) = fp + 4366
    ∧ cell m (fp + 4376) = fp + 4377
    ∧ cell m (fp + 4382) = fp + 4383
    ∧ 12 = cell m (fp + 4383)
    ∧ ef m (fp + 4377) = EF.ofBase (cell m (cell m (fp + 4382))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 4366) = ef m (cell m (fp + 4376)) * ef m 32
    ∧ ef m (fp + 4371) = ef m (cell m (fp + 684)) * ef m 32
    ∧ cell m (cell m (fp + 4384) + 2) = 285
    ∧ cell m (cell m (fp + 4384) + 3) = 9
    ∧ cell m (cell m (fp + 4384) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4384))
    ∧ cell m (cell m (fp + 4384) + 5) = cell m (fp + 4385)
    ∧ cell m (fp + 4386) = fp + 4387
    ∧ ef m (fp + 4387) = ef m (cell m (fp + 4323)) + ef m (cell m (fp + 4385))
    ∧ ef m (fp + 4392) = extVal m ExtensionOp.dotProduct false (cell m (fp + 4365)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4397) = fp + 4398
    ∧ 1 = cell m (fp + 4398)
    ∧ ef m (fp + 4399) = EF.ofBase (cell m (cell m (fp + 4397))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4404) = ef m (fp + 4392) + ef m (fp + 4399)
    ∧ cell m (fp + 4409) = fp + 4410
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4404) + ef m (fp + 4410)
    ∧ ef m (fp + 4415) = ef m (cell m (fp + 4385)) * ef m (cell m (fp + 4409))
    ∧ ef m (fp + 4420) = ef m (fp + 4357) + ef m (fp + 4415)
    ∧ cell m (cell m (fp + 4425) + 2) = cell m (fp + 4363)
    ∧ Received permute m 1 (cell m (cell m (fp + 4425) + 2)) (cell m (cell m (fp + 4425) + 3)) (cell m (cell m (fp + 4425) + 4))
    ∧ cell m (cell m (fp + 4425) + 3) = cell m (fp + 4426)
    ∧ cell m (cell m (fp + 4425) + 4) = cell m (fp + 4427)
    ∧ cell m (cell m (fp + 4427) + 5) = 0
    ∧ cell m (cell m (fp + 4427) + 6) = 0
    ∧ cell m (cell m (fp + 4427) + 7) = 0
    ∧ cell m (fp + 685) = cell m (fp + 4427)
    ∧ cell m (fp + 4428) = fp + 4429
    ∧ cell m (fp + 4439) = fp + 4440
    ∧ cell m (fp + 4445) = fp + 4446
    ∧ 13 = cell m (fp + 4446)
    ∧ ef m (fp + 4440) = EF.ofBase (cell m (cell m (fp + 4445))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 4429) = ef m (cell m (fp + 4439)) * ef m 32
    ∧ ef m (fp + 4434) = ef m (cell m (fp + 685)) * ef m 32
    ∧ cell m (cell m (fp + 4447) + 2) = 286
    ∧ cell m (cell m (fp + 4447) + 3) = 9
    ∧ cell m (cell m (fp + 4447) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4447))
    ∧ cell m (cell m (fp + 4447) + 5) = cell m (fp + 4448)
    ∧ cell m (fp + 4449) = fp + 4450
    ∧ ef m (fp + 4450) = ef m (cell m (fp + 4386)) + ef m (cell m (fp + 4448))
    ∧ ef m (fp + 4455) = extVal m ExtensionOp.dotProduct false (cell m (fp + 4428)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4460) = fp + 4461
    ∧ 1 = cell m (fp + 4461)
    ∧ ef m (fp + 4462) = EF.ofBase (cell m (cell m (fp + 4460))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4467) = ef m (fp + 4455) + ef m (fp + 4462)
    ∧ cell m (fp + 4472) = fp + 4473
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4467) + ef m (fp + 4473)
    ∧ ef m (fp + 4478) = ef m (cell m (fp + 4448)) * ef m (cell m (fp + 4472))
    ∧ ef m (fp + 4483) = ef m (fp + 4420) + ef m (fp + 4478)
    ∧ cell m (cell m (fp + 4488) + 2) = cell m (fp + 4426)
    ∧ Received permute m 1 (cell m (cell m (fp + 4488) + 2)) (cell m (cell m (fp + 4488) + 3)) (cell m (cell m (fp + 4488) + 4))
    ∧ cell m (cell m (fp + 4488) + 3) = cell m (fp + 4489)
    ∧ cell m (cell m (fp + 4488) + 4) = cell m (fp + 4490)
    ∧ cell m (cell m (fp + 4490) + 5) = 0
    ∧ cell m (cell m (fp + 4490) + 6) = 0
    ∧ cell m (cell m (fp + 4490) + 7) = 0
    ∧ cell m (fp + 686) = cell m (fp + 4490)
    ∧ cell m (fp + 4491) = fp + 4492
    ∧ cell m (fp + 4502) = fp + 4503
    ∧ cell m (fp + 4508) = fp + 4509
    ∧ 14 = cell m (fp + 4509)
    ∧ ef m (fp + 4503) = EF.ofBase (cell m (cell m (fp + 4508))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 4492) = ef m (cell m (fp + 4502)) * ef m 32
    ∧ ef m (fp + 4497) = ef m (cell m (fp + 686)) * ef m 32
    ∧ cell m (cell m (fp + 4510) + 2) = 287
    ∧ cell m (cell m (fp + 4510) + 3) = 9
    ∧ cell m (cell m (fp + 4510) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4510))

end Rec13

namespace Rec14

/-- What the run knows where the part ends. -/
def Post (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
    cell m (cell m (fp + 4510) + 5) = cell m (fp + 4511)
    ∧ cell m (fp + 4512) = fp + 4513
    ∧ ef m (fp + 4513) = ef m (cell m (fp + 4449)) + ef m (cell m (fp + 4511))
    ∧ ef m (fp + 4518) = extVal m ExtensionOp.dotProduct false (cell m (fp + 4491)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4523) = fp + 4524
    ∧ 1 = cell m (fp + 4524)
    ∧ ef m (fp + 4525) = EF.ofBase (cell m (cell m (fp + 4523))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4530) = ef m (fp + 4518) + ef m (fp + 4525)
    ∧ cell m (fp + 4535) = fp + 4536
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4530) + ef m (fp + 4536)
    ∧ ef m (fp + 4541) = ef m (cell m (fp + 4511)) * ef m (cell m (fp + 4535))
    ∧ ef m (fp + 4546) = ef m (fp + 4483) + ef m (fp + 4541)
    ∧ cell m (cell m (fp + 4551) + 2) = cell m (fp + 4489)
    ∧ Received permute m 1 (cell m (cell m (fp + 4551) + 2)) (cell m (cell m (fp + 4551) + 3)) (cell m (cell m (fp + 4551) + 4))
    ∧ cell m (cell m (fp + 4551) + 3) = cell m (fp + 4552)
    ∧ cell m (cell m (fp + 4551) + 4) = cell m (fp + 4553)
    ∧ cell m (cell m (fp + 4553) + 5) = 0
    ∧ cell m (cell m (fp + 4553) + 6) = 0
    ∧ cell m (cell m (fp + 4553) + 7) = 0
    ∧ cell m (fp + 687) = cell m (fp + 4553)
    ∧ cell m (fp + 4554) = fp + 4555
    ∧ cell m (fp + 4565) = fp + 4566
    ∧ cell m (fp + 4571) = fp + 4572
    ∧ 15 = cell m (fp + 4572)
    ∧ ef m (fp + 4566) = EF.ofBase (cell m (cell m (fp + 4571))) + ef m (cell m (fp + 580))
    ∧ ef m (fp + 4555) = ef m (cell m (fp + 4565)) * ef m 32
    ∧ ef m (fp + 4560) = ef m (cell m (fp + 687)) * ef m 32
    ∧ cell m (cell m (fp + 4573) + 2) = 288
    ∧ cell m (cell m (fp + 4573) + 3) = 9
    ∧ cell m (cell m (fp + 4573) + 4) = cell m (fp + 73)
    ∧ Prefix.Spec m (cell m (fp + 4573))
    ∧ cell m (cell m (fp + 4573) + 5) = cell m (fp + 4574)
    ∧ cell m (fp + 4575) = fp + 4576
    ∧ ef m (fp + 4576) = ef m (cell m (fp + 4512)) + ef m (cell m (fp + 4574))
    ∧ ef m (fp + 4581) = extVal m ExtensionOp.dotProduct false (cell m (fp + 4554)) (cell m (fp + 69)) 0 2
    ∧ cell m (fp + 4586) = fp + 4587
    ∧ 1 = cell m (fp + 4587)
    ∧ ef m (fp + 4588) = EF.ofBase (cell m (cell m (fp + 4586))) * ef m (cell m (fp + 277))
    ∧ ef m (fp + 4593) = ef m (fp + 4581) + ef m (fp + 4588)
    ∧ cell m (fp + 4598) = fp + 4599
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 4593) + ef m (fp + 4599)
    ∧ ef m (fp + 4604) = ef m (cell m (fp + 4574)) * ef m (cell m (fp + 4598))
    ∧ cell m (fp + 4609) = fp + 4610
    ∧ ef m (fp + 4610) = ef m (fp + 4546) + ef m (fp + 4604)
    ∧ cell m (cell m (fp + 4616) + 2) = cell m (fp + 73)
    ∧ cell m (cell m (fp + 4616) + 3) = 4734976
    ∧ cell m (cell m (fp + 4616) + 4) = 23
    ∧ Zeros.Spec m (cell m (fp + 4616))
    ∧ cell m (cell m (fp + 4616) + 5) = cell m (fp + 4615)
    ∧ cell m (fp + 4617) = fp + 4618
    ∧ ef m (fp + 4618) = ef m (cell m (fp + 4609)) + ef m (cell m (fp + 4615))
    ∧ ef m (cell m (fp + 74)) = ef m (cell m (fp + 4575)) * ef m 32
    ∧ ef m (cell m (fp + 75)) = ef m (cell m (fp + 4617)) * ef m 32
    ∧ cell m (fp + 4623) = cell m (fp + 4552) + 8
    ∧ cell m (cell m (fp + 4624) + 2) = cell m (fp + 4623)
    ∧ Powers m 145 (cell m (cell m (fp + 4624) + 2)) (cell m (cell m (fp + 4624) + 3))
    ∧ cell m (cell m (fp + 4624) + 3) = cell m (fp + 4625)
    ∧ ef m (fp + 4626) = ef m (cell m (fp + 4625)) * ef m (cell m (fp + 324))
    ∧ cell m (fp + 4631) = fp + 4632
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 340) + ef m (fp + 4632)
    ∧ cell m (fp + 4637) = cell m (fp + 4625) + 5
    ∧ ef m (fp + 4638) = ef m (cell m (fp + 4637)) * ef m (cell m (fp + 4631))
    ∧ cell m (fp + 4643) = fp + 4644
    ∧ ef m (fp + 4644) = ef m (fp + 4626) + ef m (fp + 4638)
    ∧ ef m (fp + 4649) = ef m (cell m (fp + 28)) + ef m (cell m (fp + 4643))
    ∧ cell m (fp + 4654) = fp + 4655
    ∧ 8 = cell m (fp + 4660)
    ∧ ef m (cell m (fp + 4660)) = ef m (fp + 330) + ef m (fp + 4655)
    ∧ cell m (fp + 4661) = cell m (fp + 4625) + 70
    ∧ ef m (fp + 4662) = ef m (cell m (fp + 4661)) * ef m (cell m (fp + 4654))
    ∧ cell m (fp + 4667) = fp + 4668
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 345) + ef m (fp + 4668)
    ∧ cell m (fp + 4673) = cell m (fp + 4625) + 75
    ∧ ef m (fp + 4674) = ef m (cell m (fp + 4673)) * ef m (cell m (fp + 4667))
    ∧ ef m (fp + 4679) = ef m (fp + 4662) + ef m (fp + 4674)
    ∧ ef m (fp + 4684) = ef m (fp + 4649) + ef m (fp + 4679)
    ∧ cell m (fp + 4689) = fp + 4690
    ∧ 8 = cell m (fp + 4695)
    ∧ ef m (cell m (fp + 4695)) = ef m (fp + 335) + ef m (fp + 4690)
    ∧ cell m (fp + 4696) = cell m (fp + 4625) + 245
    ∧ ef m (fp + 4697) = ef m (cell m (fp + 4696)) * ef m (cell m (fp + 4689))
    ∧ cell m (fp + 4702) = fp + 4703
    ∧ ef m (cell m (fp + 45)) = ef m (fp + 350) + ef m (fp + 4703)
    ∧ cell m (fp + 4708) = cell m (fp + 4625) + 250
    ∧ ef m (fp + 4709) = ef m (cell m (fp + 4708)) * ef m (cell m (fp + 4702))
    ∧ ef m (fp + 4714) = ef m (fp + 4697) + ef m (fp + 4709)
    ∧ cell m (fp + 4719) = fp + 4720
    ∧ ef m (fp + 4720) = ef m (fp + 4684) + ef m (fp + 4714)
    ∧ cell m (cell m (fp + 4726) + 2) = cell m (fp + 4552)
    ∧ cell m (cell m (fp + 4726) + 3) = 18
    ∧ cell m (cell m (fp + 4726) + 4) = cell m (fp + 4719)
    ∧ Sumcheck11.Spec permute m (cell m (fp + 4726))
    ∧ cell m (cell m (fp + 4726) + 5) = cell m (fp + 4725)
    ∧ cell m (cell m (fp + 4726) + 6) = cell m (fp + 4727)
    ∧ cell m (cell m (fp + 4726) + 7) = cell m (fp + 4728)
    ∧ cell m (cell m (fp + 4729) + 2) = cell m (fp + 4725)
    ∧ Received permute m 14 (cell m (cell m (fp + 4729) + 2)) (cell m (cell m (fp + 4729) + 3)) (cell m (cell m (fp + 4729) + 4))

end Rec14

end ZkGuest
