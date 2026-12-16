module

public import ZkGuest.Lift.Code
public import ZkGuest.Records

@[expose] public section

/-!
# The lift's program: `main`

What the lift's `main` does (`rec_aggregation/zkdsl_implem/lift_step.py`), read off its
instructions: it hashes a step's info with its own capacity, reads a proof of the step
(`zk_recursion`) under that capacity, reduces the claim the step passes on and the one its
proof leaves into its own info, takes what the step states, and hashes its info into its public
input (`lift_spec`). This is what `Chain.Programs.Spec.lift` asks, of a run's calls
(`ZkGuest/Chain.lean`).

Of the two functions `main` calls only that they return to their caller in the run is used,
and it is a hypothesis (`Guest.Returns`): it is not proved here.
-/

namespace ZkGuest.Lift

open ZkStatement ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

variable (permute : List F → List F) (m : Memory)

theorem size_le : program.code.size ≤ P := by
  rw [size_eq]
  decide

/-- The run read a proof (`zk_recursion`). -/
def Verified (e : Execution) : List F → List F → BClaim → Prop :=
  ReaderFrame permute program 41421 e (reader e)

/-- The run reduced claims (`reduce_bytecode_claims`). -/
def Reduced (e : Execution) : List BClaim → BClaim → Prop :=
  ReductionFrame permute program 40862 21 e (cell e.memory (e.fp + 455)) (leaf e).cap

/-- **`main`'s first frame**: the constants, of which zero and one as extension elements at `8`
and `32`, and thirty-two ones from `37`. -/
theorem start {publicInput : List F} {e : Execution} (h : e.Valid permute program publicInput) :
    After permute program e.memory e.steps 66 ⟨66, e.fp⟩ ∧ ef e.memory 8 = 0
      ∧ ef e.memory 32 = 1 ∧ ∀ i < 32, cell e.memory (37 + natToF i) = 1 := by
  have s := sem_of_after permute program e.memory size_le _ 66 _ _ _
    (after_of_valid permute program h)
  sem_simp at s
  sem_split s
  rw [← e1] at e2 e3 e4 e5 e6
  rw [← e27] at e28 e29 e30 e31 e32
  rw [← e33] at e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 e54 e55 e56 e57 e58 e59 e60 e61 e62 e63 e64 e65
  refine ⟨s, ?_, ?_, ?_⟩
  · simp only [ef, e2, e3, e4, e5, e6]
    rfl
  · simp only [ef, e28, e29, e30, e31, e32]
    rfl
  · intro i hi
    interval_cases i
    exacts [e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e62, e63, e64, e65]

set_option maxRecDepth 8192 in
/-- The two infos, the step's hash, and the call that reads the step's proof. -/
theorem seg1 (h8 : ef m 8 = 0) (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (h : After permute program m n d ⟨66, fp⟩) :
    After permute program m n (d + 63) ⟨41421, cell m (fp + 452)⟩
      ∧ cells m (fp + 7) 8 = leafHead ∧ cell m (fp + 125) = 0 ∧ cell m (fp + 126) = 0
      ∧ cells m (fp + 267) 8 = cells m (fp + 127) 8
      ∧ InN m (fp + 147) 136
      ∧ cells m (fp + 285) 8 = hashStep permute (infoAt m (fp + 147))
      ∧ cell m (fp + 6) = fp + 7 ∧ cell m (fp + 145) = fp + 127 ∧ cell m (fp + 429) = fp + 275
      ∧ cell m (fp + 449) = fp + 450 ∧ cell m (fp + 450) = fp + 155
      ∧ cell m (cell m (fp + 452)) = 48879 ∧ cell m (cell m (fp + 452) + 1) = fp
      ∧ cell m (cell m (fp + 452) + 2) = fp + 285
      ∧ cell m (cell m (fp + 452) + 3) = fp + 127 := by
  have s := sem_of_after' permute program m size_le h 63
  sem_simp at s
  sem_split s
  simp only [e0, guest_code] at e3 e9
  simp only [e3, ← e4, h8, h32, mul_one, guest_code] at e5 e6
  have hhead : cells m (fp + 7) 8 = leafHead :=
    cells_header m e1.symm (by simpa only [guest_code] using e2.symm)
      (by simpa only [guest_code] using e5.symm) (by simpa only [guest_code] using e6)
  simp only [e10, guest_code] at e49 e57
  have hstep : cells m (fp + 147) 8 = stepHead := by
    rw [cells_eight]
    simp only [guest_code, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17, ← e18]
    rfl
  simp only [e9, e22, h32, mul_one, guest_code] at e21 e23
  have hcap := cells_eight_of_ef m (by simp only [guest_code]) (by simp only [guest_code])
    e21 e23
  have hiv : cells m (fp + 293) 8 = [136, 0, 0, 0, 0, 0, 0, 0] := by
    rw [cells_eight]
    simp only [guest_code, ← e25, ← e26, ← e27, ← e28, ← e29, ← e30, ← e31, ← e32]
  have hpos : ∀ j < 16, Pos permute m (fp + 293 + natToF (8 * j)) (fp + 147 + natToF (8 * j))
      (fp + 293 + natToF (8 * (j + 1))) true none true := fun j hj => by
    interval_cases j <;> simp only [guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero] <;>
      with_reducible assumption
  have hl : Pos permute m (fp + 293 + natToF (8 * 16)) (fp + 147 + natToF (8 * 16)) (fp + 431)
      false none true := by simpa only [guest_code, Nat.reduceMul] using e51
  simp only [e50, e52, e54, h32, mul_one, guest_code] at e53 e55
  have hcopy := cells_eight_of_ef m (by simp only [guest_code]) (by simp only [guest_code])
    e53 e55
  have hhash : cells m (fp + 285) 8 = hashStep permute (infoAt m (fp + 147)) := hcopy.trans (by
    simpa only [guest_code, hashStep] using hashInfo_infoAt permute m hstep
      (by simpa only [guest_code] using e19.symm) (by simpa only [guest_code] using e20.symm)
      hiv hpos hl)
  rw [e24] at e60
  rw [e9] at e61
  exact ⟨s, hhead, e7.symm, e8.symm, hcap, info_in_memory permute m hpos hl, hhash,
    e0, e9, e49, e56, e57, e58, e59, e60, e61⟩

theorem seg2 {n d : ℕ} {fp : F} (h : After permute program m n d ⟨48879, fp⟩) :
    After permute program m n (d + 10) ⟨40862, cell m (fp + 455)⟩
      ∧ cell m (fp + 451) = cell m (cell m (fp + 452) + 4)
      ∧ cell m (cell m (fp + 455)) = 48889 ∧ cell m (cell m (fp + 455) + 1) = fp
      ∧ cell m (cell m (fp + 455) + 2) = cell m (fp + 449) ∧ cell m (cell m (fp + 455) + 3) = 2
      ∧ cell m (cell m (fp + 455) + 4) = cell m (fp + 6) + 8
      ∧ cell m (cell m (fp + 455) + 5) = cell m (fp + 145) := by
  have s := sem_of_after' permute program m size_le h 10
  sem_simp at s
  sem_split s
  exact ⟨s, e1.trans e0.symm, e3, e4, e5, e6, e7.trans e2, e8⟩

set_option maxRecDepth 8192 in
/-- What the step states is taken, and the lift's info is hashed into the public input. -/
theorem seg3 (h32 : ef m 32 = 1) {n d : ℕ} {fp : F} (hhead : cells m (fp + 7) 8 = leafHead)
    (z125 : cell m (fp + 125) = 0) (z126 : cell m (fp + 126) = 0)
    (h429 : cell m (fp + 429) = fp + 275) (h : After permute program m n d ⟨48889, fp⟩) :
    cells m (fp + 135) 8 = cells m (fp + 275) 8
      ∧ InN m (fp + 7) 136 ∧ cells m 0 8 = hashLeaf permute (infoAt m (fp + 7)) := by
  have s := sem_of_after' permute program m size_le h 35
  sem_simp at s
  sem_split s
  simp only [h429, e1, h32, mul_one, guest_code] at e0 e2
  have hst := cells_eight_of_ef m (by simp only [guest_code]) (by simp only [guest_code]) e0 e2
  have hiv : cells m (fp + 457) 8 = [136, 0, 0, 0, 0, 0, 0, 0] := by
    rw [cells_eight]
    simp only [guest_code, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10]
  have hpos : ∀ j < 16, Pos permute m (fp + 457 + natToF (8 * j)) (fp + 7 + natToF (8 * j))
      (fp + 457 + natToF (8 * (j + 1))) true none true := fun j hj => by
    interval_cases j <;> simp only [guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero] <;>
      with_reducible assumption
  have hl : Pos permute m (fp + 457 + natToF (8 * 16)) (fp + 7 + natToF (8 * 16)) (fp + 594)
      false none true := by simpa only [guest_code, Nat.reduceMul] using e28
  simp only [e27, e29, e32, ← e30, ← e33, h32, mul_one, guest_code] at e31 e34
  have hcopy := cells_eight_of_ef m (by simp only [guest_code]) (by simp only [guest_code])
    e31 e34
  exact ⟨hst, info_in_memory permute m hpos hl, hcopy.trans (by
    simpa only [guest_code, hashLeaf] using hashInfo_infoAt permute m hhead
      (by simpa only [guest_code] using z125) (by simpa only [guest_code] using z126)
      hiv hpos hl)⟩

/-! ## `main` -/

/-- **What the lift's `main` does**, as `Chain.Programs.Spec.lift` asks it, of a run's calls:
its public input is the hash of its info; it reads a proof of a step under its info's capacity,
the step's info having that capacity and stating what the lift's states; and it reduces the
claim the step passes on and the one the proof leaves to the one its info has. The two
functions that are not read here return to their caller in the run (`hrec`; `hred`: the
reduction, on the two claims it is given here). -/
theorem lift_spec {x : List F} {e : Execution}
    (hrec : Returns permute program e.memory e.steps 41421)
    (hred : ∀ d fp, After permute program e.memory e.steps d ⟨40862, fp⟩ →
      (∃ K, 2 ≤ K ∧ K ≤ 4 ∧ cell e.memory (fp + 3) = natToF K) →
      ∃ d', After permute program e.memory e.steps d' ⟨cell e.memory fp, cell e.memory (fp + 1)⟩)
    (h : e.Valid permute program x) :
    let leaf := Lift.leaf e
    let step := child e
    let c := childClaim e
    hashLeaf permute leaf = x
      ∧ ReadsInfo e leaf ∧ ReadsInfo e step ∧ step.cap = leaf.cap ∧ step.statement = leaf.statement
      ∧ Verified permute e leaf.cap (hashStep permute step) c
      ∧ Reduced permute e [step.claim, c] leaf.claim := by
  obtain ⟨s, h8, h32, -⟩ := start permute h
  obtain ⟨s1, hhead, z125, z126, hcap, hstep, hhash, h6, h145, h429, h449, h450, a0, a1, a2, a3⟩ :=
    seg1 permute e.memory h8 h32 s
  obtain ⟨d1, s⟩ := hrec _ _ s1
  rw [a0, a1] at s
  obtain ⟨s2, h451, b0, b1, b2, b3, b4, b5⟩ := seg2 permute e.memory s
  obtain ⟨d2, s⟩ := hred _ _ s2 ⟨2, le_rfl, by decide, b3⟩
  rw [b0, b1] at s
  obtain ⟨hst, hleaf, hpub⟩ := seg3 permute e.memory h32 hhead z125 z126 h429 s
  dsimp only [leaf, child, childClaim, Verified, ReaderFrame, reader, readerClaim]
  refine ⟨hpub.symm.trans (cells_publicInput permute _ h), ⟨_, hleaf, rfl⟩, ⟨_, hstep, rfl⟩, ?_, ?_,
    ⟨_, s1, ?_, ?_, rfl⟩,
    ⟨_, s2, ?_, ?_, ?_⟩⟩
  · simpa only [infoAt, guest_code] using hcap
  · simpa only [infoAt, guest_code] using hst.symm
  · rw [a2]
    exact hhash
  · rw [a3]
    simp only [infoAt, guest_code]
  · simp only [ClaimReduction.inputs, b2, b3, h449, guest_code, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, h450, h451, infoAt]
  · simp only [b4, h6, infoAt, guest_code]
  · simp only [b5, h145, leaf, infoAt, guest_code]

end ZkGuest.Lift
