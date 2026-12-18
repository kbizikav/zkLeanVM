module

public import ZkGuest.ReaderRow

@[expose] public section

/-! Frame facts for the execution, extension and permutation lookups. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def executionRows (m : Memory) (fp : F) : List Item :=
  [(2, rowCells m fp 1379 13), (1, rowCells m fp 1489 2),
    (1, rowCells m fp 1544 2), (1, rowCells m fp 1599 2)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem execution_rows (w : Weights m fp)
    (p2 : Rec2.Post Poseidon.permute m fp)
    (p3 : Rec3.Post Poseidon.permute m fp) :
    tally m fp 1613 1646 = tally m fp 1359 1372 +
      subtotal m fp 18 (4 * 2 ^ 18) (executionRows m fp) := by
  have r0 := rowSum w 2 13 (rowWeight 18 4 p2 96 (afterFacts p2 100).1)
      (afterFacts p2 45).1 (code_values w p2)
      p2 102 (afterFacts p2 111).1
  have r1 := rowSum w 1 2 (rowWeight 18 5 p2 127 (afterFacts p2 131).1)
      (afterFacts p2 101).1 (plainPair w p2 122)
      p2 133 (afterFacts p2 142).1
  have r2 := rowSum w 1 2 (rowWeight 18 6 p3 13 (afterFacts p3 17).1)
      (afterFacts p2 132).1 (plainPair w p3 8)
      p3 19 (afterFacts p3 28).1
  have r3 := rowSum w 1 2 (rowWeight 18 7 p3 44 (afterFacts p3 48).1)
      (afterFacts p3 18).1 (plainPair w p3 39)
      p3 49 (afterFacts p3 58).1
  refine accum_cons r0 ?_
  refine accum_cons r1 ?_
  refine accum_cons r2 ?_
  refine accum_cons r3 ?_
  exact accum_nil _ _ _

def leftRows (m : Memory) (fp : F) : List Item :=
  memoryRows m fp 1682 [1737, 1800, 1863, 1926]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem left_rows (w : Weights m fp)
    (p3 : Rec3.Post Poseidon.permute m fp)
    (p4 : Rec4.Post Poseidon.permute m fp) :
    tally m fp 1949 1982 = tally m fp 1662 1675 +
      subtotal m fp 17 (17 * 2 ^ 17) (leftRows m fp) := by
  have r0 := rowSum w 1 2 (rowWeight 17 17 p3 101 (afterFacts p3 105).1)
      (afterFacts p3 73).1 (plainPair w p3 96)
      p3 107 (afterFacts p3 116).1
  have r1 := rowSum w 1 2 (rowWeight 17 18 p3 132 (afterFacts p4 0).1)
      (afterFacts p3 106).1 (offsetPair w 1 (afterFacts p3 96).1 p3 124)
      p4 2 (afterFacts p4 11).1
  have r2 := rowSum w 1 2 (rowWeight 17 19 p4 27 (afterFacts p4 31).1)
      (afterFacts p4 1).1 (offsetPair w 2 (afterFacts p3 96).1 p4 19)
      p4 33 (afterFacts p4 42).1
  have r3 := rowSum w 1 2 (rowWeight 17 20 p4 58 (afterFacts p4 62).1)
      (afterFacts p4 32).1 (offsetPair w 3 (afterFacts p3 96).1 p4 50)
      p4 64 (afterFacts p4 73).1
  have r4 := rowSum w 1 2 (rowWeight 17 21 p4 89 (afterFacts p4 93).1)
      (afterFacts p4 63).1 (offsetPair w 4 (afterFacts p3 96).1 p4 81)
      p4 95 (afterFacts p4 104).1
  refine accum_cons r0 ?_
  refine accum_cons r1 ?_
  refine accum_cons r2 ?_
  refine accum_cons r3 ?_
  refine accum_cons r4 ?_
  exact accum_nil _ _ _

def rightRows (m : Memory) (fp : F) : List Item :=
  memoryRows m fp 1989 [2044, 2107, 2170, 2233]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem right_rows (w : Weights m fp)
    (p4 : Rec4.Post Poseidon.permute m fp)
    (p5 : Rec5.Post Poseidon.permute m fp) :
    tally m fp 2256 2289 = tally m fp 1949 1982 +
      subtotal m fp 17 (22 * 2 ^ 17) (rightRows m fp) := by
  have r0 := rowSum w 1 2 (rowWeight 17 22 p4 120 (afterFacts p4 124).1)
      (afterFacts p4 94).1 (plainPair w p4 115)
      p4 126 (afterFacts p4 135).1
  have r1 := rowSum w 1 2 (rowWeight 17 23 p5 13 (afterFacts p5 17).1)
      (afterFacts p4 125).1 (offsetPair w 1 (afterFacts p4 115).1 p5 5)
      p5 19 (afterFacts p5 28).1
  have r2 := rowSum w 1 2 (rowWeight 17 24 p5 44 (afterFacts p5 48).1)
      (afterFacts p5 18).1 (offsetPair w 2 (afterFacts p4 115).1 p5 36)
      p5 50 (afterFacts p5 59).1
  have r3 := rowSum w 1 2 (rowWeight 17 25 p5 75 (afterFacts p5 79).1)
      (afterFacts p5 49).1 (offsetPair w 3 (afterFacts p4 115).1 p5 67)
      p5 81 (afterFacts p5 90).1
  have r4 := rowSum w 1 2 (rowWeight 17 26 p5 106 (afterFacts p5 110).1)
      (afterFacts p5 80).1 (offsetPair w 4 (afterFacts p4 115).1 p5 98)
      p5 112 (afterFacts p5 121).1
  refine accum_cons r0 ?_
  refine accum_cons r1 ?_
  refine accum_cons r2 ?_
  refine accum_cons r3 ?_
  refine accum_cons r4 ?_
  exact accum_nil _ _ _

def resultRows (m : Memory) (fp : F) : List Item :=
  memoryRows m fp 2296 [2351, 2414, 2477, 2540]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem result_rows (w : Weights m fp)
    (p5 : Rec5.Post Poseidon.permute m fp)
    (p6 : Rec6.Post Poseidon.permute m fp) :
    tally m fp 2562 2595 = tally m fp 2256 2289 +
      subtotal m fp 17 (27 * 2 ^ 17) (resultRows m fp) := by
  have r0 := rowSum w 1 2 (rowWeight 17 27 p5 137 (afterFacts p6 0).1)
      (afterFacts p5 111).1 (plainPair w p5 132)
      p6 2 (afterFacts p6 11).1
  have r1 := rowSum w 1 2 (rowWeight 17 28 p6 27 (afterFacts p6 31).1)
      (afterFacts p6 1).1 (offsetPair w 1 (afterFacts p5 132).1 p6 19)
      p6 33 (afterFacts p6 42).1
  have r2 := rowSum w 1 2 (rowWeight 17 29 p6 58 (afterFacts p6 62).1)
      (afterFacts p6 32).1 (offsetPair w 2 (afterFacts p5 132).1 p6 50)
      p6 64 (afterFacts p6 73).1
  have r3 := rowSum w 1 2 (rowWeight 17 30 p6 89 (afterFacts p6 93).1)
      (afterFacts p6 63).1 (offsetPair w 3 (afterFacts p5 132).1 p6 81)
      p6 95 (afterFacts p6 104).1
  have r4 := rowSum w 1 2 (rowWeight 17 31 p6 120 (afterFacts p6 124).1)
      (afterFacts p6 94).1 (offsetPair w 4 (afterFacts p5 132).1 p6 112)
      p6 125 (afterFacts p6 134).1
  refine accum_cons r0 ?_
  refine accum_cons r1 ?_
  refine accum_cons r2 ?_
  refine accum_cons r3 ?_
  refine accum_cons r4 ?_
  exact accum_nil _ _ _

def firstInputRows (m : Memory) (fp : F) : List Item :=
  memoryRows m fp 2632 [2687, 2750, 2813]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem firstInput_rows (w : Weights m fp)
    (p7 : Rec7.Post Poseidon.permute m fp)
    (p8 : Rec8.Post Poseidon.permute m fp) :
    tally m fp 2836 2869 = tally m fp 2612 2625 +
      subtotal m fp 14 (257 * 2 ^ 14) (firstInputRows m fp) := by
  have r0 := rowSum w 1 2 (rowWeight 14 257 p7 37 (afterFacts p7 41).1)
      (afterFacts p7 9).1 (plainPair w p7 32)
      p7 43 (afterFacts p7 52).1
  have r1 := rowSum w 1 2 (rowWeight 14 258 p7 68 (afterFacts p7 72).1)
      (afterFacts p7 42).1 (offsetPair w 1 (afterFacts p7 32).1 p7 60)
      p7 74 (afterFacts p7 83).1
  have r2 := rowSum w 1 2 (rowWeight 14 259 p7 99 (afterFacts p7 103).1)
      (afterFacts p7 73).1 (offsetPair w 2 (afterFacts p7 32).1 p7 91)
      p7 105 (afterFacts p7 114).1
  have r3 := rowSum w 1 2 (rowWeight 14 260 p7 130 (afterFacts p8 0).1)
      (afterFacts p7 104).1 (offsetPair w 3 (afterFacts p7 32).1 p7 122)
      p8 2 (afterFacts p8 11).1
  refine accum_cons r0 ?_
  refine accum_cons r1 ?_
  refine accum_cons r2 ?_
  refine accum_cons r3 ?_
  exact accum_nil _ _ _

def secondInputRows (m : Memory) (fp : F) : List Item :=
  memoryRows m fp 2876 [2931, 2994, 3057]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem secondInput_rows (w : Weights m fp)
    (p8 : Rec8.Post Poseidon.permute m fp) :
    tally m fp 3080 3113 = tally m fp 2836 2869 +
      subtotal m fp 14 (261 * 2 ^ 14) (secondInputRows m fp) := by
  have r0 := rowSum w 1 2 (rowWeight 14 261 p8 27 (afterFacts p8 31).1)
      (afterFacts p8 1).1 (plainPair w p8 22)
      p8 33 (afterFacts p8 42).1
  have r1 := rowSum w 1 2 (rowWeight 14 262 p8 58 (afterFacts p8 62).1)
      (afterFacts p8 32).1 (offsetPair w 1 (afterFacts p8 22).1 p8 50)
      p8 64 (afterFacts p8 73).1
  have r2 := rowSum w 1 2 (rowWeight 14 263 p8 89 (afterFacts p8 93).1)
      (afterFacts p8 63).1 (offsetPair w 2 (afterFacts p8 22).1 p8 81)
      p8 95 (afterFacts p8 104).1
  have r3 := rowSum w 1 2 (rowWeight 14 264 p8 120 (afterFacts p8 124).1)
      (afterFacts p8 94).1 (offsetPair w 3 (afterFacts p8 22).1 p8 112)
      p8 126 (afterFacts p8 135).1
  refine accum_cons r0 ?_
  refine accum_cons r1 ?_
  refine accum_cons r2 ?_
  refine accum_cons r3 ?_
  exact accum_nil _ _ _

def capacityRows (m : Memory) (fp : F) : List Item :=
  memoryRows m fp 3120 [3175, 3238, 3301, 3364, 3427, 3490, 3553]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem capacity_rows (w : Weights m fp)
    (p8 : Rec8.Post Poseidon.permute m fp)
    (p9 : Rec9.Post Poseidon.permute m fp)
    (p10 : Rec10.Post Poseidon.permute m fp) :
    tally m fp 3576 3609 = tally m fp 3080 3113 +
      subtotal m fp 14 (265 * 2 ^ 14) (capacityRows m fp) := by
  have r0 := rowSum w 1 2 (rowWeight 14 265 p9 13 (afterFacts p9 17).1)
      (afterFacts p8 125).1 (plainPair w p9 8)
      p9 19 (afterFacts p9 28).1
  have r1 := rowSum w 1 2 (rowWeight 14 266 p9 44 (afterFacts p9 48).1)
      (afterFacts p9 18).1 (offsetPair w 1 (afterFacts p9 8).1 p9 36)
      p9 50 (afterFacts p9 59).1
  have r2 := rowSum w 1 2 (rowWeight 14 267 p9 75 (afterFacts p9 79).1)
      (afterFacts p9 49).1 (offsetPair w 2 (afterFacts p9 8).1 p9 67)
      p9 81 (afterFacts p9 90).1
  have r3 := rowSum w 1 2 (rowWeight 14 268 p9 106 (afterFacts p9 110).1)
      (afterFacts p9 80).1 (offsetPair w 3 (afterFacts p9 8).1 p9 98)
      p9 112 (afterFacts p9 121).1
  have r4 := rowSum w 1 2 (rowWeight 14 269 p9 137 (afterFacts p10 0).1)
      (afterFacts p9 111).1 (offsetPair w 4 (afterFacts p9 8).1 p9 129)
      p10 2 (afterFacts p10 11).1
  have r5 := rowSum w 1 2 (rowWeight 14 270 p10 27 (afterFacts p10 31).1)
      (afterFacts p10 1).1 (offsetPair w 5 (afterFacts p9 8).1 p10 19)
      p10 33 (afterFacts p10 42).1
  have r6 := rowSum w 1 2 (rowWeight 14 271 p10 58 (afterFacts p10 62).1)
      (afterFacts p10 32).1 (offsetPair w 6 (afterFacts p9 8).1 p10 50)
      p10 64 (afterFacts p10 73).1
  have r7 := rowSum w 1 2 (rowWeight 14 272 p10 89 (afterFacts p10 93).1)
      (afterFacts p10 63).1 (offsetPair w 7 (afterFacts p9 8).1 p10 81)
      p10 95 (afterFacts p10 104).1
  refine accum_cons r0 ?_
  refine accum_cons r1 ?_
  refine accum_cons r2 ?_
  refine accum_cons r3 ?_
  refine accum_cons r4 ?_
  refine accum_cons r5 ?_
  refine accum_cons r6 ?_
  refine accum_cons r7 ?_
  exact accum_nil _ _ _

def outFirstRows (m : Memory) (fp : F) : List Item :=
  memoryRows m fp 3616 [3671, 3734, 3797, 3860, 3923, 3986, 4049]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem outFirst_rows (w : Weights m fp)
    (p10 : Rec10.Post Poseidon.permute m fp)
    (p11 : Rec11.Post Poseidon.permute m fp)
    (p12 : Rec12.Post Poseidon.permute m fp) :
    tally m fp 4072 4105 = tally m fp 3576 3609 +
      subtotal m fp 14 (273 * 2 ^ 14) (outFirstRows m fp) := by
  have r0 := rowSum w 1 2 (rowWeight 14 273 p10 120 (afterFacts p10 124).1)
      (afterFacts p10 94).1 (plainPair w p10 115)
      p10 126 (afterFacts p10 135).1
  have r1 := rowSum w 1 2 (rowWeight 14 274 p11 13 (afterFacts p11 17).1)
      (afterFacts p10 125).1 (offsetPair w 1 (afterFacts p10 115).1 p11 5)
      p11 19 (afterFacts p11 28).1
  have r2 := rowSum w 1 2 (rowWeight 14 275 p11 44 (afterFacts p11 48).1)
      (afterFacts p11 18).1 (offsetPair w 2 (afterFacts p10 115).1 p11 36)
      p11 50 (afterFacts p11 59).1
  have r3 := rowSum w 1 2 (rowWeight 14 276 p11 75 (afterFacts p11 79).1)
      (afterFacts p11 49).1 (offsetPair w 3 (afterFacts p10 115).1 p11 67)
      p11 81 (afterFacts p11 90).1
  have r4 := rowSum w 1 2 (rowWeight 14 277 p11 106 (afterFacts p11 110).1)
      (afterFacts p11 80).1 (offsetPair w 4 (afterFacts p10 115).1 p11 98)
      p11 112 (afterFacts p11 121).1
  have r5 := rowSum w 1 2 (rowWeight 14 278 p11 137 (afterFacts p12 0).1)
      (afterFacts p11 111).1 (offsetPair w 5 (afterFacts p10 115).1 p11 129)
      p12 2 (afterFacts p12 11).1
  have r6 := rowSum w 1 2 (rowWeight 14 279 p12 27 (afterFacts p12 31).1)
      (afterFacts p12 1).1 (offsetPair w 6 (afterFacts p10 115).1 p12 19)
      p12 33 (afterFacts p12 42).1
  have r7 := rowSum w 1 2 (rowWeight 14 280 p12 58 (afterFacts p12 62).1)
      (afterFacts p12 32).1 (offsetPair w 7 (afterFacts p10 115).1 p12 50)
      p12 64 (afterFacts p12 73).1
  refine accum_cons r0 ?_
  refine accum_cons r1 ?_
  refine accum_cons r2 ?_
  refine accum_cons r3 ?_
  refine accum_cons r4 ?_
  refine accum_cons r5 ?_
  refine accum_cons r6 ?_
  refine accum_cons r7 ?_
  exact accum_nil _ _ _

def outLastRows (m : Memory) (fp : F) : List Item :=
  following m fp 3616 8 [4112, 4175, 4238, 4301, 4364, 4427, 4490, 4553]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem outLast_rows (w : Weights m fp)
    (p10 : Rec10.Post Poseidon.permute m fp)
    (p12 : Rec12.Post Poseidon.permute m fp)
    (p13 : Rec13.Post Poseidon.permute m fp)
    (p14 : Rec14.Post Poseidon.permute m fp) :
    tally m fp 4576 4610 = tally m fp 4072 4105 +
      subtotal m fp 14 (281 * 2 ^ 14) (outLastRows m fp) := by
  have r0 := rowSum w 1 2 (rowWeight 14 281 p12 89 (afterFacts p12 93).1)
      (afterFacts p12 63).1 (offsetPair w 8 (afterFacts p10 115).1 p12 81)
      p12 95 (afterFacts p12 104).1
  have r1 := rowSum w 1 2 (rowWeight 14 282 p12 120 (afterFacts p12 124).1)
      (afterFacts p12 94).1 (offsetPair w 9 (afterFacts p10 115).1 p12 112)
      p12 126 (afterFacts p12 135).1
  have r2 := rowSum w 1 2 (rowWeight 14 283 p13 13 (afterFacts p13 17).1)
      (afterFacts p12 125).1 (offsetPair w 10 (afterFacts p10 115).1 p13 5)
      p13 19 (afterFacts p13 28).1
  have r3 := rowSum w 1 2 (rowWeight 14 284 p13 44 (afterFacts p13 48).1)
      (afterFacts p13 18).1 (offsetPair w 11 (afterFacts p10 115).1 p13 36)
      p13 50 (afterFacts p13 59).1
  have r4 := rowSum w 1 2 (rowWeight 14 285 p13 75 (afterFacts p13 79).1)
      (afterFacts p13 49).1 (offsetPair w 12 (afterFacts p10 115).1 p13 67)
      p13 81 (afterFacts p13 90).1
  have r5 := rowSum w 1 2 (rowWeight 14 286 p13 106 (afterFacts p13 110).1)
      (afterFacts p13 80).1 (offsetPair w 13 (afterFacts p10 115).1 p13 98)
      p13 112 (afterFacts p13 121).1
  have r6 := rowSum w 1 2 (rowWeight 14 287 p13 137 (afterFacts p14 0).1)
      (afterFacts p13 111).1 (offsetPair w 14 (afterFacts p10 115).1 p13 129)
      p14 2 (afterFacts p14 11).1
  have r7 := rowSum w 1 2 (rowWeight 14 288 p14 27 (afterFacts p14 31).1)
      (afterFacts p14 1).1 (offsetPair w 15 (afterFacts p10 115).1 p14 19)
      p14 33 (afterFacts p14 43).1
  refine accum_cons r0 ?_
  refine accum_cons r1 ?_
  refine accum_cons r2 ?_
  refine accum_cons r3 ?_
  refine accum_cons r4 ?_
  refine accum_cons r5 ?_
  refine accum_cons r6 ?_
  refine accum_cons r7 ?_
  exact accum_nil _ _ _

end ZkGuest.Reader
