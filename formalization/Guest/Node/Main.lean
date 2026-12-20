module

public import Guest.Node.Start
public import Guest.Records

@[expose] public section

/-!
# Terminal Node entry point

`node_spec` follows the compiled `binary_node.py` instructions. The Node
reads two Lift proofs under one Lift capacity. Each leaf also carries the
capacity of the Step program on its own side.

This proof locates both reader calls and the two reductions. The return
conditions used here are proved in `Guest/Programs.lean` for these calls.
-/

namespace Guest.Node

open LeanVMStatement LeanVM LeanVM.Guest LeanVM.Chain

variable (permute : List F → List F) (m : Memory) {k : Caps}

/-- Both Lift readers start with `EXPECTED_CHILD_CAP`. -/
def liftCap : List F :=
  [142211736, 770525730, 253392737, 96253948, 1797626550, 1665390201, 1402530115, 1582385335]

/-- The pair reduction has a separate domain (`ORIGINAL_REDUCTION_CAP`), `k`'s. -/
def pairCap (k : Caps) : List F :=
  [k.pair 0, k.pair 1, k.pair 2, k.pair 3, k.pair 4, k.pair 5, k.pair 6, k.pair 7]

/-- `HALF_CAPACITIES` selects the Step program for each side, `k`'s. -/
def halfCap (k : Caps) (i : Fin 2) : List F :=
  [k.half i 0, k.half i 1, k.half i 2, k.half i 3, k.half i 4, k.half i 5, k.half i 6, k.half i 7]

/-- The reader frame associates this call with a specific side of the Node. -/
def Verified (k : Caps) (e : Execution) (i : Fin 2) : List F → List F → BClaim → Prop :=
  ReaderFrame permute (program k) 40198 e (reader e i)

def ReducedLift (k : Caps) (e : Execution) : List BClaim → BClaim → Prop :=
  ReductionFrame permute (program k) 40216 21 e (cell e.memory (e.fp + 636)) liftCap

def ReducedPair (k : Caps) (e : Execution) : List BClaim → BClaim → Prop :=
  ReductionFrame permute (program k) 40254 22 e (cell e.memory (e.fp + 647)) (pairCap k)

/-- The public region starts at 4096 and carries the Lift and paired Step claims. -/
def nodeLift (e : Execution) : BClaim := claimAt e.memory 4104 21

def nodePair (e : Execution) : BClaim := claimAt e.memory 4224 22

/-!
## Embedding claims and checking statements
-/

/-- `claim_of_half` checks the Step capacity before embedding the claim in
the selected half of the paired table. -/
def HalfSpec (k : Caps) (fp : F) (i : Fin 2) : Prop :=
  cells m (cell m (fp + 2) + 120) 8 = halfCap k i
    ∧ cell m (cell m (fp + 2) + 118) = 0 ∧ cell m (cell m (fp + 2) + 119) = 0
    ∧ cell m (fp + 3) = fp + 4
    ∧ claimAt m (fp + 4) 22 = halfClaim i (claimAt m (cell m (fp + 2) + 8) 21)

set_option maxRecDepth 8192 in
theorem claim_of_half0_spec (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (h : After permute (program k) m n d ⟨9194, fp⟩) :
    After permute (program k) m n (d + 66) ⟨cell m fp, cell m (fp + 1)⟩ ∧ HalfSpec m k fp 0 := by
  have s := sem_of_after' permute (program k) m size_le h 66
  sem_simp at s
  sem_split s
  simp only [h32, mul_one, e16, e18, e20, e22, e24, e26, e28, e30, e32, e34, e36, e38, e40, e42,
    e44, e46, e48, e50, e52, e54, e56, e58, guest_code]
    at e17 e19 e21 e23 e25 e27 e29 e31 e33 e35 e37 e39 e41 e43 e45 e47 e49 e51 e53 e55 e57 e59
  refine ⟨s, ?_, e8, e9, e10, claimAt_half m 0 ?_ fun j hj => ?_⟩
  · rw [cells_eight]
    simp only [guest_code, e0, e1, e2, e3, e4, e5, e6, e7]
    rfl
  · simp only [ef, guest_code, ← e11, ← e12, ← e13, ← e14, ← e15]
    rfl
  · interval_cases j <;> simp only [guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero] <;>
      with_reducible assumption

set_option maxRecDepth 8192 in
theorem claim_of_half1_spec (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (h : After permute (program k) m n d ⟨9260, fp⟩) :
    After permute (program k) m n (d + 66) ⟨cell m fp, cell m (fp + 1)⟩ ∧ HalfSpec m k fp 1 := by
  have s := sem_of_after' permute (program k) m size_le h 66
  sem_simp at s
  sem_split s
  simp only [h32, mul_one, e16, e18, e20, e22, e24, e26, e28, e30, e32, e34, e36, e38, e40, e42,
    e44, e46, e48, e50, e52, e54, e56, e58, guest_code]
    at e17 e19 e21 e23 e25 e27 e29 e31 e33 e35 e37 e39 e41 e43 e45 e47 e49 e51 e53 e55 e57 e59
  refine ⟨s, ?_, e8, e9, e10, claimAt_half m 1 ?_ fun j hj => ?_⟩
  · rw [cells_eight]
    simp only [guest_code, e0, e1, e2, e3, e4, e5, e6, e7]
    rfl
  · simp only [ef, guest_code, ← e11, ← e12, ← e13, ← e14, ← e15]
    rfl
  · interval_cases j <;> simp only [guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero] <;>
      with_reducible assumption

/-- Both Lift statements must agree before the Node can publish either one. -/
theorem lifted_statement_spec (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (h : After permute (program k) m n d ⟨30754, fp⟩) :
    After permute (program k) m n (d + 8) ⟨cell m fp, cell m (fp + 1)⟩
      ∧ cells m (cell m (fp + 4)) 8 = cells m (cell m (fp + 2)) 8
      ∧ cells m (cell m (fp + 4)) 8 = cells m (cell m (fp + 3)) 8 := by
  have s := sem_of_after' permute (program k) m size_le h 8
  sem_simp at s
  sem_split s
  simp only [h32, mul_one, e2, e5] at e1 e3 e4 e6
  rw [e0]
  exact ⟨s, cells_eight_of_ef m (by simp only [guest_code]) rfl e1 e3,
    cells_eight_of_ef m (by simp only [guest_code]) rfl e4 e6⟩

set_option maxRecDepth 8192 in
theorem seg1 (h8 : ef m 8 = 0) (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (h4096 : cell m (cell m (fp + 6) + 2) = 4096)
    (h : After permute (program k) m n d ⟨45289, fp⟩) :
    After permute (program k) m n (d + 63) ⟨9194, cell m (fp + 324)⟩
      ∧ cell m (fp + 7) = 4096 ∧ cell m (fp + 10) = 4216 ∧ cells m 4216 8 = liftCap
      ∧ cell m (fp + 15) = fp + 16 ∧ cell m (fp + 18) = fp + 19
      ∧ cell m (fp + 11) = fp + 22 ∧ cell m (fp + 160) = fp + 161
      ∧ InN m (fp + 22) 136
      ∧ (cell m (fp + 140) = 0 → cell m (fp + 141) = 0 →
        cells m (fp + 161) 8 = hashLeaf permute (infoAt m (fp + 22)))
      ∧ cell m (cell m (fp + 324)) = 45352 ∧ cell m (cell m (fp + 324) + 1) = fp
      ∧ cell m (cell m (fp + 324) + 2) = fp + 22 := by
  have s := sem_of_after' permute (program k) m size_le h 63
  sem_simp at s
  sem_split s
  have e7' : cell m (fp + 7) = 4096 := e0.symm.trans h4096
  simp only [e7', guest_code] at e9
  simp only [e9, guest_code] at e10 e11 e12 e13 e14 e15 e16 e17
  have hcap : cells m 4216 8 = liftCap := by
    rw [cells_eight]
    simp only [guest_code, e10, e11, e12, e13, e14, e15, e16, e17]
    rfl
  simp only [e20, ← e24, h8, h32, mul_one, guest_code] at e23 e25 e26
  simp only [e23, guest_code] at e25 e26
  have hhead := cells_header m e21.symm (by simpa only [guest_code] using e22.symm)
    (by simpa only [guest_code] using e25.symm) (by simpa only [guest_code] using e26)
  have hiv : cells m (fp + 169) 8 = [136, 0, 0, 0, 0, 0, 0, 0] := by
    rw [cells_eight]
    simp only [guest_code, ← e28, ← e29, ← e30, ← e31, ← e32, ← e33, ← e34, ← e35]
  have hpos : ∀ j < 16, Pos permute m (fp + 169 + natToF (8 * j)) (fp + 22 + natToF (8 * j))
      (fp + 169 + natToF (8 * (j + 1))) true none true := fun j hj => by
    interval_cases j <;> simp only [guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero] <;>
      with_reducible assumption
  have hl : Pos permute m (fp + 169 + natToF (8 * 16)) (fp + 22 + natToF (8 * 16)) (fp + 306)
      false none true := by simpa only [guest_code, Nat.reduceMul] using e53
  simp only [e52, e54, e56, h32, mul_one, guest_code] at e55 e57
  have hcopy := cells_eight_of_ef m (by simp only [guest_code]) (by simp only [guest_code])
    e55 e57
  rw [e20] at e58 e61
  refine ⟨s, e7', e9, hcap, e18, e19, e58, e27, info_in_memory permute m hpos hl,
    fun h118 h119 => hcopy.trans ?_, e59, e60, e61⟩
  simpa only [guest_code, hashLeaf, leafHead] using hashInfo_infoAt permute m hhead
    (by simpa only [guest_code] using h118) (by simpa only [guest_code] using h119) hiv hpos hl

set_option maxRecDepth 8192 in
theorem seg3 (h8 : ef m 8 = 0) (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (h : After permute (program k) m n d ⟨45360, fp⟩) :
    After permute (program k) m n (d + 45) ⟨9260, cell m (fp + 631)⟩
      ∧ cell m (fp + 16) = cell m (cell m (fp + 326) + 4)
      ∧ cell m (fp + 12) = fp + 329 ∧ cell m (fp + 467) = fp + 468
      ∧ InN m (fp + 329) 136
      ∧ (cell m (fp + 447) = 0 → cell m (fp + 448) = 0 →
        cells m (fp + 468) 8 = hashLeaf permute (infoAt m (fp + 329)))
      ∧ cell m (cell m (fp + 631)) = 45405 ∧ cell m (cell m (fp + 631) + 1) = fp
      ∧ cell m (cell m (fp + 631) + 2) = fp + 329 := by
  have s := sem_of_after' permute (program k) m size_le h 45
  sem_simp at s
  sem_split s
  simp only [e2, ← e6, h8, h32, mul_one, guest_code] at e5 e7 e8
  simp only [e5, guest_code] at e7 e8
  have hhead := cells_header m e3.symm (by simpa only [guest_code] using e4.symm)
    (by simpa only [guest_code] using e7.symm) (by simpa only [guest_code] using e8)
  have hiv : cells m (fp + 476) 8 = [136, 0, 0, 0, 0, 0, 0, 0] := by
    rw [cells_eight]
    simp only [guest_code, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17]
  have hpos : ∀ j < 16, Pos permute m (fp + 476 + natToF (8 * j)) (fp + 329 + natToF (8 * j))
      (fp + 476 + natToF (8 * (j + 1))) true none true := fun j hj => by
    interval_cases j <;> simp only [guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero] <;>
      with_reducible assumption
  have hl : Pos permute m (fp + 476 + natToF (8 * 16)) (fp + 329 + natToF (8 * 16)) (fp + 613)
      false none true := by simpa only [guest_code, Nat.reduceMul] using e35
  simp only [e34, e36, e38, h32, mul_one, guest_code] at e37 e39
  have hcopy := cells_eight_of_ef m (by simp only [guest_code]) (by simp only [guest_code])
    e37 e39
  rw [e2] at e40 e43
  refine ⟨s, e1.trans e0.symm, e40, e9, info_in_memory permute m hpos hl,
    fun h118 h119 => hcopy.trans ?_, e41, e42, e43⟩
  simpa only [guest_code, hashLeaf, leafHead] using hashInfo_infoAt permute m hhead
    (by simpa only [guest_code] using h118) (by simpa only [guest_code] using h119) hiv hpos hl

theorem seg2 {n d : ℕ} {fp : F} (h : After permute (program k) m n d ⟨45352, fp⟩) :
    After permute (program k) m n (d + 8) ⟨40198, cell m (fp + 326)⟩
      ∧ cell m (fp + 19) = cell m (cell m (fp + 324) + 3)
      ∧ cell m (cell m (fp + 326)) = 45360 ∧ cell m (cell m (fp + 326) + 1) = fp
      ∧ cell m (cell m (fp + 326) + 2) = cell m (fp + 160)
      ∧ cell m (cell m (fp + 326) + 3) = cell m (fp + 10) := by
  have s := sem_of_after' permute (program k) m size_le h 8
  sem_simp at s
  sem_split s
  exact ⟨s, e1.trans e0.symm, e3, e4, e5, e6⟩

theorem seg4 {n d : ℕ} {fp : F} (h : After permute (program k) m n d ⟨45405, fp⟩) :
    After permute (program k) m n (d + 8) ⟨40198, cell m (fp + 633)⟩
      ∧ cell m (fp + 20) = cell m (cell m (fp + 631) + 3)
      ∧ cell m (cell m (fp + 633)) = 45413 ∧ cell m (cell m (fp + 633) + 1) = fp
      ∧ cell m (cell m (fp + 633) + 2) = cell m (fp + 467)
      ∧ cell m (cell m (fp + 633) + 3) = cell m (fp + 10) := by
  have s := sem_of_after' permute (program k) m size_le h 8
  sem_simp at s
  sem_split s
  exact ⟨s, e1.trans e0.symm, e3, e4, e5, e6⟩

theorem seg5 {n d : ℕ} {fp : F} (h : After permute (program k) m n d ⟨45413, fp⟩) :
    After permute (program k) m n (d + 10) ⟨40216, cell m (fp + 636)⟩
      ∧ cell m (fp + 17) = cell m (cell m (fp + 633) + 4)
      ∧ cell m (cell m (fp + 636)) = 45423 ∧ cell m (cell m (fp + 636) + 1) = fp
      ∧ cell m (cell m (fp + 636) + 2) = cell m (fp + 15) ∧ cell m (cell m (fp + 636) + 3) = 2
      ∧ cell m (cell m (fp + 636) + 4) = cell m (fp + 7) + 8
      ∧ cell m (cell m (fp + 636) + 5) = cell m (fp + 10) := by
  have s := sem_of_after' permute (program k) m size_le h 10
  sem_simp at s
  sem_split s
  exact ⟨s, e1.trans e0.symm, e3, e4, e5, e6, e7.trans e2, e8⟩

theorem seg6 {n d : ℕ} {fp : F} (h : After permute (program k) m n d ⟨45423, fp⟩) :
    After permute (program k) m n (d + 22) ⟨40254, cell m (fp + 647)⟩
      ∧ cell m (cell m (fp + 647)) = 45445 ∧ cell m (cell m (fp + 647) + 1) = fp
      ∧ cell m (cell m (fp + 647) + 2) = cell m (fp + 18) ∧ cell m (cell m (fp + 647) + 3) = 2
      ∧ cell m (cell m (fp + 647) + 4) = cell m (fp + 7) + 128
      ∧ cells m (cell m (cell m (fp + 647) + 5)) 8 = pairCap k := by
  have s := sem_of_after' permute (program k) m size_le h 22
  sem_simp at s
  sem_split s
  refine ⟨s, e15, e16, e17, e18, e19.trans e14, ?_⟩
  rw [e20, e0, cells_eight]
  simp only [guest_code, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]
  rfl

theorem seg7 {n d : ℕ} {fp : F} (h : After permute (program k) m n d ⟨45445, fp⟩) :
    After permute (program k) m n (d + 20) ⟨30754, cell m (fp + 679)⟩
      ∧ cell m (cell m (fp + 679)) = 45465 ∧ cell m (cell m (fp + 679) + 1) = fp
      ∧ cell m (cell m (fp + 679) + 2) = cell m (fp + 11) + 128
      ∧ cell m (cell m (fp + 679) + 3) = cell m (fp + 12) + 128 := by
  have s := sem_of_after' permute (program k) m size_le h 20
  sem_simp at s
  sem_split s
  exact ⟨s, e15, e16, e17.trans e7, e18.trans e11⟩

/-- The eight public cells contain the statement shared by the two Lifts. -/
theorem seg8 (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (h : After permute (program k) m n d ⟨45465, fp⟩) :
    cells m 0 8 = cells m (cell m (cell m (fp + 679) + 4)) 8 := by
  have s := sem_of_after' permute (program k) m size_le h 10
  sem_simp at s
  sem_split s
  simp only [← e6, ← e8, e3, ← e0, h32, mul_one] at e7 e9
  exact cells_eight_of_ef m (by simp only [guest_code]) rfl e7 e9

/-! ## `main` -/

/-- The two Lift proofs leave claims about the Lift program. The leaves
carry claims about the individual Step programs. Separate reductions bind
these two pairs to the public region of the same execution. -/
theorem node_spec {st : List F} {e : Execution}
    (hrec : Returns permute (program k) e.memory e.steps 40198)
    (hred : ∀ d fp, After permute (program k) e.memory e.steps d ⟨40216, fp⟩ →
      cell e.memory (fp + 3) = 2 →
      ∃ d', After permute (program k) e.memory e.steps d' ⟨cell e.memory fp, cell e.memory (fp + 1)⟩)
    (hredo : ∀ d fp, After permute (program k) e.memory e.steps d ⟨40254, fp⟩ →
      cell e.memory (fp + 3) = 2 →
      ∃ d', After permute (program k) e.memory e.steps d' ⟨cell e.memory fp, cell e.memory (fp + 1)⟩)
    (h : e.Valid permute (program k) st) :
    let l := leaves e
    let c := claims e
    (∀ i, (l i).cap = halfCap k i ∧ (l i).statement = st ∧ ReadsInfo e (l i)
        ∧ Verified permute k e i liftCap (hashLeaf permute (l i)) (c i))
      ∧ ReducedLift permute k e [c 0, c 1] (nodeLift e)
      ∧ ReducedPair permute k e [halfClaim 0 (l 0).claim, halfClaim 1 (l 1).claim] (nodePair e) := by
  obtain ⟨⟨d0, s⟩, h4096, h8, h32, -⟩ := start permute h
  have hst := cells_publicInput permute _ h
  -- the first lift
  obtain ⟨s, h7, h10, hcap, h15, h18, h11, h160, hin0, hh0, a0, a1, a2⟩ :=
    seg1 permute e.memory h8 h32 h4096 s
  obtain ⟨s, H0⟩ := claim_of_half0_spec permute e.memory h32 s
  rw [a0, a1] at s
  rw [HalfSpec, a2] at H0
  obtain ⟨hc0, z0, z0', hp0, hk0⟩ := H0
  obtain ⟨s2, h19, b0, b1, b2, b3⟩ := seg2 permute e.memory s
  obtain ⟨d2, s⟩ := hrec _ _ s2
  rw [b0, b1] at s
  -- the second lift
  obtain ⟨s, h16, h12, h467, hin1, hh1, a0, a1, a2⟩ := seg3 permute e.memory h8 h32 s
  obtain ⟨s, H1⟩ := claim_of_half1_spec permute e.memory h32 s
  rw [a0, a1] at s
  rw [HalfSpec, a2] at H1
  obtain ⟨hc1, z1, z1', hp1, hk1⟩ := H1
  obtain ⟨s4, h20, c0, c1, c2, c3⟩ := seg4 permute e.memory s
  obtain ⟨d4, s⟩ := hrec _ _ s4
  rw [c0, c1] at s
  -- the reductions
  obtain ⟨s5, h17, r0, r1, r2, r3, r4, r5⟩ := seg5 permute e.memory s
  obtain ⟨d5, s⟩ := hred _ _ s5 r3
  rw [r0, r1] at s
  obtain ⟨s6, q0, q1, q2, q3, q4, q5⟩ := seg6 permute e.memory s
  obtain ⟨d6, s⟩ := hredo _ _ s6 q3
  rw [q0, q1] at s
  -- what the lifts state
  obtain ⟨s, t0, t1, t2, t3⟩ := seg7 permute e.memory s
  obtain ⟨s, hl0, hl1⟩ := lifted_statement_spec permute e.memory h32 s
  rw [t0, t1] at s
  have hroot := seg8 permute e.memory h32 s
  rw [t2, h11] at hl0
  rw [t3, h12] at hl1
  dsimp only [leaves, claims, Verified, ReaderFrame, reader, readerClaim]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨hc0, hl0.symm.trans (hroot.symm.trans hst), ⟨e.fp + 22, hin0, rfl⟩, _, s2, ?_, ?_,
        rfl⟩,
      ⟨hc1, hl1.symm.trans (hroot.symm.trans hst), ⟨e.fp + 329, hin1, rfl⟩, _, s4, ?_, ?_,
        rfl⟩⟩
    · rw [b2, h160]
      exact hh0 (by simpa only [guest_code] using z0) (by simpa only [guest_code] using z0')
    · rw [b3, h10]
      exact hcap
    · rw [c2, h467]
      exact hh1 (by simpa only [guest_code] using z1) (by simpa only [guest_code] using z1')
    · rw [c3, h10]
      exact hcap
  · refine ⟨_, s5, ?_, ?_, ?_⟩
    · simp only [ClaimReduction.inputs, r2, r3, h15, guest_code, List.range_succ, List.range_zero,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil, h16, h17, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · simp only [r4, h7, guest_code]
      rfl
    · rw [r5, h10, hcap]
  · refine ⟨_, s6, ?_, ?_, q5⟩
    · simp only [ClaimReduction.inputs, q2, q3, h18, guest_code, List.range_succ, List.range_zero,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil, h19, h20, hp0, hp1, hk0, hk1, infoAt,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp only [q4, h7, guest_code]
      rfl

end Guest.Node
