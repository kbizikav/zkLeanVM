module

public import ZkGuest.ReaderPadding
public import ZkGuest.ReaderColumns
public import ZkGuest.Recursion
public import ZkGuest.Resume

@[expose] public section

/-! Contiguous transcript reads at the LogUp call sites of the unmasked recursion program. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

/-- Each entry identifies the frame cell containing a pointer and the unpadded width. -/
def gathered (m : Memory) (fp : F) : List (ℕ × ℕ) → List EF
  | [] => []
  | (atCell, k) :: rest =>
    efs m (cell m (fp + natToF atCell)) k ++ gathered m fp rest

def initialSites : List (ℕ × ℕ) :=
  [(81, 1), (84, 1), (258, 1)]

def executionSites : List (ℕ × ℕ) :=
  [(1352, 1), (1366, 1), (1379, 13), (1489, 2), (1544, 2), (1599, 2)]

def extensionSites : List (ℕ × ℕ) :=
  [(1655, 1), (1669, 1), (1682, 2), (1737, 1), (1800, 1), (1863, 1), (1926, 1),
   (1989, 2), (2044, 1), (2107, 1), (2170, 1), (2233, 1), (2296, 2), (2351, 1),
   (2414, 1), (2477, 1), (2540, 1)]

def inputSites : List (ℕ × ℕ) :=
  [(2605, 1), (2619, 1), (2632, 2), (2687, 1), (2750, 1), (2813, 1), (2876, 2),
   (2931, 1), (2994, 1), (3057, 1), (3120, 2), (3175, 1), (3238, 1), (3301, 1),
   (3364, 1), (3427, 1), (3490, 1), (3553, 1)]

def outputSites : List (ℕ × ℕ) :=
  [(3616, 2), (3671, 1), (3734, 1), (3797, 1), (3860, 1), (3923, 1), (3986, 1),
   (4049, 1), (4112, 1), (4175, 1), (4238, 1), (4301, 1), (4364, 1), (4427, 1),
   (4490, 1), (4553, 1)]

def columnValues (m : Memory) (fp : F) : List EF :=
  (((gathered m fp initialSites ++ gathered m fp executionSites) ++
    gathered m fp extensionSites) ++ gathered m fp inputSites) ++ gathered m fp outputSites

variable {m : Memory} {fp : F}

/-- Each index counts conjunctions in the corresponding compiled frame postcondition. -/
scoped macro "afterFacts " h:ident n:num : term => do
  let mut e : Lean.Term := h
  for _ in [:n.getNat] do
    e ← `(($e).2)
  return e

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem memoryCode
    (p1 : Rec1.Post Poseidon.permute m fp)
    (p2 : Rec2.Post Poseidon.permute m fp) :
    Feed m (initialSites.map Prod.snd)
      (cell m (fp + 70)) (cell m (fp + 257)) false true 24 (gathered m fp initialSites) := by
  have r79 := afterFacts p1 68
  refine Feed.take1 (r := 16) r79.1 r79.2.1 r79.2.2 ?_
  have r82 := afterFacts p1 75
  refine Feed.take1 (r := 8) r82.1 r82.2.1 r82.2.2 ?_
  have r256 := afterFacts p1 159
  refine Feed.take1 (r := 0) r256.1 r256.2 p2 ?_
  exact Feed.nil

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem executionReads
    (p2 : Rec2.Post Poseidon.permute m fp)
    (p3 : Rec3.Post Poseidon.permute m fp) :
    Feed m (executionSites.map Prod.snd)
      (cell m (fp + 257)) (cell m (fp + 1598)) true true 136 (gathered m fp executionSites) := by
  have r1350 := afterFacts p2 37
  refine Feed.take1 (r := 128) r1350.1 r1350.2.1 r1350.2.2 ?_
  have r1364 := afterFacts p2 47
  refine Feed.take1 (r := 120) r1364.1 r1364.2.1 r1364.2.2 ?_
  have r1377 := afterFacts p2 58
  refine Feed.take13 (r := 48) r1377.1 r1377.2.1 r1377.2.2 ?_
  have r1487 := afterFacts p2 112
  refine Feed.take2 (r := 32) r1487.1 r1487.2.1 r1487.2.2 ?_
  have r1542 := afterFacts p2 143
  refine Feed.take2 (r := 16) r1542.1 r1542.2 p3 ?_
  have r1597 := afterFacts p3 29
  refine Feed.take2 (r := 0) r1597.1 r1597.2.1 r1597.2.2 ?_
  exact Feed.nil

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem extensionReads
    (p3 : Rec3.Post Poseidon.permute m fp)
    (p4 : Rec4.Post Poseidon.permute m fp)
    (p5 : Rec5.Post Poseidon.permute m fp)
    (p6 : Rec6.Post Poseidon.permute m fp) :
    Feed m (extensionSites.map Prod.snd)
      (cell m (fp + 1598)) (cell m (fp + 2539)) true true 160 (gathered m fp extensionSites) := by
  have r1653 := afterFacts p3 65
  refine Feed.take1 (r := 152) r1653.1 r1653.2.1 r1653.2.2 ?_
  have r1667 := afterFacts p3 75
  refine Feed.take1 (r := 144) r1667.1 r1667.2.1 r1667.2.2 ?_
  have r1680 := afterFacts p3 86
  refine Feed.take2 (r := 128) r1680.1 r1680.2.1 r1680.2.2 ?_
  have r1735 := afterFacts p3 117
  refine Feed.take1 (r := 120) r1735.1 r1735.2.1 r1735.2.2 ?_
  have r1798 := afterFacts p4 12
  refine Feed.take1 (r := 112) r1798.1 r1798.2.1 r1798.2.2 ?_
  have r1861 := afterFacts p4 43
  refine Feed.take1 (r := 104) r1861.1 r1861.2.1 r1861.2.2 ?_
  have r1924 := afterFacts p4 74
  refine Feed.take1 (r := 96) r1924.1 r1924.2.1 r1924.2.2 ?_
  have r1987 := afterFacts p4 105
  refine Feed.take2 (r := 80) r1987.1 r1987.2.1 r1987.2.2 ?_
  have r2042 := afterFacts p4 136
  refine Feed.take1 (r := 72) r2042.1 r2042.2 p5 ?_
  have r2105 := afterFacts p5 29
  refine Feed.take1 (r := 64) r2105.1 r2105.2.1 r2105.2.2 ?_
  have r2168 := afterFacts p5 60
  refine Feed.take1 (r := 56) r2168.1 r2168.2.1 r2168.2.2 ?_
  have r2231 := afterFacts p5 91
  refine Feed.take1 (r := 48) r2231.1 r2231.2.1 r2231.2.2 ?_
  have r2294 := afterFacts p5 122
  refine Feed.take2 (r := 32) r2294.1 r2294.2.1 r2294.2.2 ?_
  have r2349 := afterFacts p6 12
  refine Feed.take1 (r := 24) r2349.1 r2349.2.1 r2349.2.2 ?_
  have r2412 := afterFacts p6 43
  refine Feed.take1 (r := 16) r2412.1 r2412.2.1 r2412.2.2 ?_
  have r2475 := afterFacts p6 74
  refine Feed.take1 (r := 8) r2475.1 r2475.2.1 r2475.2.2 ?_
  have r2538 := afterFacts p6 105
  refine Feed.take1 (r := 0) r2538.1 r2538.2.1 r2538.2.2 ?_
  exact Feed.nil

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem poseidonInputs
    (p7 : Rec7.Post Poseidon.permute m fp)
    (p8 : Rec8.Post Poseidon.permute m fp)
    (p9 : Rec9.Post Poseidon.permute m fp)
    (p10 : Rec10.Post Poseidon.permute m fp) :
    Feed m (inputSites.map Prod.snd)
      (cell m (fp + 2539)) (cell m (fp + 3552)) true true 168 (gathered m fp inputSites) := by
  have r2603 := afterFacts p7 1
  refine Feed.take1 (r := 160) r2603.1 r2603.2.1 r2603.2.2 ?_
  have r2617 := afterFacts p7 11
  refine Feed.take1 (r := 152) r2617.1 r2617.2.1 r2617.2.2 ?_
  have r2630 := afterFacts p7 22
  refine Feed.take2 (r := 136) r2630.1 r2630.2.1 r2630.2.2 ?_
  have r2685 := afterFacts p7 53
  refine Feed.take1 (r := 128) r2685.1 r2685.2.1 r2685.2.2 ?_
  have r2748 := afterFacts p7 84
  refine Feed.take1 (r := 120) r2748.1 r2748.2.1 r2748.2.2 ?_
  have r2811 := afterFacts p7 115
  refine Feed.take1 (r := 112) r2811.1 r2811.2.1 r2811.2.2 ?_
  have r2874 := afterFacts p8 12
  refine Feed.take2 (r := 96) r2874.1 r2874.2.1 r2874.2.2 ?_
  have r2929 := afterFacts p8 43
  refine Feed.take1 (r := 88) r2929.1 r2929.2.1 r2929.2.2 ?_
  have r2992 := afterFacts p8 74
  refine Feed.take1 (r := 80) r2992.1 r2992.2.1 r2992.2.2 ?_
  have r3055 := afterFacts p8 105
  refine Feed.take1 (r := 72) r3055.1 r3055.2.1 r3055.2.2 ?_
  have r3118 := afterFacts p8 136
  refine Feed.take2 (r := 56) r3118.1 r3118.2 p9 ?_
  have r3173 := afterFacts p9 29
  refine Feed.take1 (r := 48) r3173.1 r3173.2.1 r3173.2.2 ?_
  have r3236 := afterFacts p9 60
  refine Feed.take1 (r := 40) r3236.1 r3236.2.1 r3236.2.2 ?_
  have r3299 := afterFacts p9 91
  refine Feed.take1 (r := 32) r3299.1 r3299.2.1 r3299.2.2 ?_
  have r3362 := afterFacts p9 122
  refine Feed.take1 (r := 24) r3362.1 r3362.2.1 r3362.2.2 ?_
  have r3425 := afterFacts p10 12
  refine Feed.take1 (r := 16) r3425.1 r3425.2.1 r3425.2.2 ?_
  have r3488 := afterFacts p10 43
  refine Feed.take1 (r := 8) r3488.1 r3488.2.1 r3488.2.2 ?_
  have r3551 := afterFacts p10 74
  refine Feed.take1 (r := 0) r3551.1 r3551.2.1 r3551.2.2 ?_
  exact Feed.nil

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem poseidonOutputs
    (p10 : Rec10.Post Poseidon.permute m fp)
    (p11 : Rec11.Post Poseidon.permute m fp)
    (p12 : Rec12.Post Poseidon.permute m fp)
    (p13 : Rec13.Post Poseidon.permute m fp)
    (p14 : Rec14.Post Poseidon.permute m fp) :
    Feed m (outputSites.map Prod.snd)
      (cell m (fp + 3552)) (cell m (fp + 4552)) true true 136 (gathered m fp outputSites) := by
  have r3614 := afterFacts p10 105
  refine Feed.take2 (r := 120) r3614.1 r3614.2.1 r3614.2.2 ?_
  have r3669 := afterFacts p10 136
  refine Feed.take1 (r := 112) r3669.1 r3669.2 p11 ?_
  have r3732 := afterFacts p11 29
  refine Feed.take1 (r := 104) r3732.1 r3732.2.1 r3732.2.2 ?_
  have r3795 := afterFacts p11 60
  refine Feed.take1 (r := 96) r3795.1 r3795.2.1 r3795.2.2 ?_
  have r3858 := afterFacts p11 91
  refine Feed.take1 (r := 88) r3858.1 r3858.2.1 r3858.2.2 ?_
  have r3921 := afterFacts p11 122
  refine Feed.take1 (r := 80) r3921.1 r3921.2.1 r3921.2.2 ?_
  have r3984 := afterFacts p12 12
  refine Feed.take1 (r := 72) r3984.1 r3984.2.1 r3984.2.2 ?_
  have r4047 := afterFacts p12 43
  refine Feed.take1 (r := 64) r4047.1 r4047.2.1 r4047.2.2 ?_
  have r4110 := afterFacts p12 74
  refine Feed.take1 (r := 56) r4110.1 r4110.2.1 r4110.2.2 ?_
  have r4173 := afterFacts p12 105
  refine Feed.take1 (r := 48) r4173.1 r4173.2.1 r4173.2.2 ?_
  have r4236 := afterFacts p12 136
  refine Feed.take1 (r := 40) r4236.1 r4236.2 p13 ?_
  have r4299 := afterFacts p13 29
  refine Feed.take1 (r := 32) r4299.1 r4299.2.1 r4299.2.2 ?_
  have r4362 := afterFacts p13 60
  refine Feed.take1 (r := 24) r4362.1 r4362.2.1 r4362.2.2 ?_
  have r4425 := afterFacts p13 91
  refine Feed.take1 (r := 16) r4425.1 r4425.2.1 r4425.2.2 ?_
  have r4488 := afterFacts p13 122
  refine Feed.take1 (r := 8) r4488.1 r4488.2.1 r4488.2.2 ?_
  have r4551 := afterFacts p14 12
  refine Feed.take1 (r := 0) r4551.1 r4551.2.1 r4551.2.2 ?_
  exact Feed.nil

def columnCells : ℕ := 624

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem column_feed {opened : F → Prop} (h : Rec.Spec Poseidon.permute m opened fp) :
    Feed m (claimReads liftTables) (cell m (fp + 70)) (cell m (fp + 4552)) false true columnCells
      (columnValues m fp) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, _⟩ := h
  have ns : claimReads liftTables =
      initialSites.map Prod.snd ++
      executionSites.map Prod.snd ++
      extensionSites.map Prod.snd ++
      inputSites.map Prod.snd ++
      outputSites.map Prod.snd := by decide +kernel
  rw [ns]
  have a := (memoryCode p1 p2).append (executionReads p2 p3)
  have b := a.append (extensionReads p3 p4 p5 p6)
  have c := b.append (poseidonInputs p7 p8 p9 p10)
  exact c.append (poseidonOutputs p10 p11 p12 p13 p14)

end ZkGuest.Reader
