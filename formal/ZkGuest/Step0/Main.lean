module

public import ZkGuest.Step0.Code
public import ZkGuest.Records

@[expose] public section

/-!
# A step's program: `main`

What a step's `main` does (`rec_aggregation/zkdsl_implem/pcd_step.py`), read off its
instructions: it reads at most two proofs of itself (`zk_recursion`), each of the hash of an
info with its own capacity, reduces, if it read one, the claims the children pass on and the
ones their proofs leave into its own info, and hashes its info into its public input
(`step_spec`). This is what `Chain.Programs.Spec.step` asks, of a run's calls
(`ZkGuest/Chain.lean`). The rule too is a call: `main` calls `step_statement` with the count
of the children, what they state, then zeros, and where what the step states is
(`StatedAt`). What that function asks is the application's, and is not read here: this
program's (`terminal/src/lean_vector.rs`) lets a step state anything.

The loop over the children is a function that calls itself (`children`), and that there are at
most two is a check that the count and what it lacks of two are both addresses of the memory
(`info`). Of `zk_recursion` and of the reduction only that they return to their caller in the
run is used, and it is a hypothesis (`Guest.Returns`): it is not proved here.

The second step program differs from this one by a constant its rule keeps, at one instruction:
`check-all.sh` copies this file for it.
-/

namespace ZkGuest.Step0

open ZkStatement ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

variable (permute : List F → List F) (m : Memory)

theorem size_le : program.code.size ≤ P := by
  rw [size_eq]
  decide

/-- The run read a proof (`zk_recursion`). -/
def Verified (e : Execution) (calls : List ((StepInfo BClaim × BClaim) × F))
    (cap : List F) (c : StepInfo BClaim × BClaim) : Prop :=
  ∃ fp, (c, fp) ∈ calls ∧ ReaderFrame permute program 41382 e fp cap (hashStep permute c.1) c.2

/-- The run reduced claims (`reduce_bytecode_claims`). -/
def Reduced (e : Execution) : List BClaim → BClaim → Prop :=
  ReductionFrame permute program 40819 21 e (cell e.memory (e.fp + 188)) (Step.record e).cap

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

/-- The padding, and the code that never runs: `runtime_zero` returns zero. -/
theorem head {n d : ℕ} {fp : F} (h : After permute program m n d ⟨66, fp⟩) :
    ∃ d', After permute program m n d' ⟨45809, fp⟩ := by
  have s := sem_of_after' permute program m size_le h 6
  sem_simp at s
  sem_split s
  have s2 := sem_of_after' permute program m size_le s 2
  sem_simp at s2
  sem_split s2
  have hz := e0
  rw [e3, e4] at s2
  have s3 := sem_of_after' permute program m size_le s2 7
  sem_simp at s3
  sem_split s3
  have h12 : cell m (fp + 12) ≠ 0 := fun h0 => by
    rw [← e0, ← hz, h0, zero_add] at e1
    exact zero_ne_one e1
  have h14 := (nonzero_test e2 e3 e4).2 h12
  rcases s3 with ⟨h0, -⟩ | ⟨-, s3⟩
  · rw [h14] at h0
    exact absurd h0 one_ne_zero
  · exact ⟨_, s3⟩

/-- The step's info, the count of its children, at most two, and the call of the loop over
them. -/
theorem info (hm : m.size ≤ 2 ^ 26) {n d : ℕ} {fp : F}
    (h : After permute program m n d ⟨45809, fp⟩) :
    ∃ d', After permute program m n d' ⟨120, cell m (fp + 178)⟩
      ∧ cells m (fp + 18) 8 = stepHead ∧ cell m (fp + 136) = 0 ∧ cell m (fp + 137) = 0
      ∧ cell m (fp + 17) = fp + 18 ∧ cell m (fp + 154) = fp + 138
      ∧ (cell m (fp + 155)).val ≤ 2
      ∧ cell m (cell m (fp + 178)) = 49011 ∧ cell m (cell m (fp + 178) + 1) = fp
      ∧ cell m (cell m (fp + 178) + 2) = 0
      ∧ cell m (cell m (fp + 178) + 3) = cell m (fp + 177)
      ∧ cell m (cell m (fp + 178) + 4) = fp + 138
      ∧ cell m (cell m (fp + 178) + 5) = cell m (fp + 159)
      ∧ cell m (cell m (fp + 178) + 6) = cell m (fp + 155) := by
  have s := sem_of_after' permute program m size_le h 12
  sem_simp at s
  sem_split s
  have hhead : cells m (fp + 18) 8 = stepHead := by
    rw [cells_eight]
    simp only [guest_code, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]
    rfl
  have h17 := e0
  have z136 := e9.symm
  have z137 := e10.symm
  have h154 := e11
  simp only [h17, guest_code] at h154
  have s2 := sem_of_after' permute program m size_le s 3
  sem_simp at s2
  obtain ⟨⟨-, i1, -, -⟩, ⟨-, -, r⟩, ⟨-, i2, -, -⟩, s2⟩ := s2
  have hk := le_two_of_in m hm i1 i2 r
  have s3 := sem_of_after' permute program m size_le s2 10
  sem_simp at s3
  sem_split s3
  rw [h154] at e6
  exact ⟨_, s3, hhead, z136, z137, h17, h154, hk, e2, e3, e4, e5, e6, e7, e8⟩

/-! ## The loop over the children -/

/-- The loop goes on while its counter is not the count. -/
theorem loop_head {n d : ℕ} {fp : F} (h : After permute program m n d ⟨120, fp⟩) :
    (cell m (fp + 2) = cell m (fp + 6) → After permute program m n (d + 5) ⟨125, fp⟩)
      ∧ (cell m (fp + 2) ≠ cell m (fp + 6) →
        After permute program m n (d + 5) ⟨41979, fp⟩) := by
  have s := sem_of_after' permute program m size_le h 5
  sem_simp at s
  sem_split s
  obtain ⟨hz, hnz⟩ := nonzero_test e1 e2 e3
  have h7 : cell m (fp + 7) = 0 ↔ cell m (fp + 2) = cell m (fp + 6) := by
    rw [e0]
    exact ⟨fun h => by rw [h, zero_add], fun h => add_right_cancel (h.trans (zero_add _).symm)⟩
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rcases s with ⟨-, s⟩ | ⟨h1, -⟩
    · exact s
    · rw [hz (h7.mpr hc)] at h1
      exact absurd h1 zero_ne_one
  · rcases s with ⟨h0, -⟩ | ⟨-, s⟩
    · rw [hnz (mt h7.mp hc)] at h0
      exact absurd h0 one_ne_zero
    · exact s

set_option maxRecDepth 8192 in
/-- A child: its info, with the step's capacity, the info's hash, the claim it passes on among
the claims to reduce, and the call that reads its proof. -/
theorem child (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (h : After permute program m n d ⟨41979, fp⟩) :
    After permute program m n (d + 55) ⟨41382, cell m (fp + 317)⟩
      ∧ cells m (fp + 132) 8 = cells m (cell m (fp + 4)) 8
      ∧ InN m (fp + 12) 136
      ∧ cells m (fp + 150) 8 = hashStep permute (infoAt m (fp + 12))
      ∧ cell m (fp + 316) = cell m (fp + 3) + 2 * cell m (fp + 2)
      ∧ cell m (cell m (fp + 316)) = fp + 20
      ∧ cell m (cell m (fp + 317)) = 47011 ∧ cell m (cell m (fp + 317) + 1) = fp
      ∧ cell m (cell m (fp + 317) + 2) = fp + 150
      ∧ cell m (cell m (fp + 317) + 3) = cell m (fp + 4)
      ∧ cell m (fp + 294) = fp + 140 := by
  have s := sem_of_after' permute program m size_le h 55
  sem_simp at s
  sem_split s
  have hstep : cells m (fp + 12) 8 = stepHead := by
    rw [cells_eight]
    simp only [guest_code, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]
    rfl
  simp only [e12, h32, mul_one, guest_code] at e11 e13
  have hcap := cells_eight_of_ef m (by simp only [guest_code]) rfl e11 e13
  simp only [e0, guest_code] at e39 e47
  have hiv : cells m (fp + 158) 8 = [136, 0, 0, 0, 0, 0, 0, 0] := by
    rw [cells_eight]
    simp only [guest_code, ← e15, ← e16, ← e17, ← e18, ← e19, ← e20, ← e21, ← e22]
  have hpos : ∀ j < 16, Pos permute m (fp + 158 + natToF (8 * j)) (fp + 12 + natToF (8 * j))
      (fp + 158 + natToF (8 * (j + 1))) true none true := fun j hj => by
    interval_cases j <;> simp only [guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero] <;>
      with_reducible assumption
  have hl : Pos permute m (fp + 158 + natToF (8 * 16)) (fp + 12 + natToF (8 * 16)) (fp + 296)
      false none true := by simpa only [guest_code, Nat.reduceMul] using e41
  simp only [e40, e42, e44, h32, mul_one, guest_code] at e43 e45
  have hcopy := cells_eight_of_ef m (by simp only [guest_code]) (by simp only [guest_code])
    e43 e45
  have hhash : cells m (fp + 150) 8 = hashStep permute (infoAt m (fp + 12)) := hcopy.trans (by
    simpa only [guest_code, hashStep] using hashInfo_infoAt permute m hstep
      (by simpa only [guest_code] using e9.symm) (by simpa only [guest_code] using e10.symm)
      hiv hpos hl)
  rw [e46] at e48
  rw [e47] at e49
  rw [e14] at e52
  exact ⟨s, hcap, info_in_memory permute m hpos hl, hhash, e48, e49, e50, e51, e52, e53, e39⟩

/-- After a child's proof: the claim it left is among the claims to reduce, what the child
states among what the children state, and the loop is called for the next. -/
theorem child_done (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (h : After permute program m n d ⟨47011, fp⟩) :
    After permute program m n (d + 17) ⟨120, cell m (fp + 324)⟩
      ∧ cell m (cell m (fp + 316) + 1) = cell m (cell m (fp + 317) + 4)
      ∧ cell m (cell m (fp + 324)) = cell m fp
      ∧ cell m (cell m (fp + 324) + 1) = cell m (fp + 1)
      ∧ cell m (cell m (fp + 324) + 2) = cell m (fp + 2) + 1
      ∧ cell m (cell m (fp + 324) + 3) = cell m (fp + 3)
      ∧ cell m (cell m (fp + 324) + 4) = cell m (fp + 4)
      ∧ cell m (cell m (fp + 324) + 5) = cell m (fp + 5)
      ∧ cell m (cell m (fp + 324) + 6) = cell m (fp + 6)
      ∧ cells m (cell m (fp + 5) + 8 * cell m (fp + 2)) 8 = cells m (cell m (fp + 294)) 8 := by
  have s := sem_of_after' permute program m size_le h 17
  sem_simp at s
  sem_split s
  simp only [e5, e6, h32, mul_one] at e4 e7
  have hst := cells_eight_of_ef m rfl rfl e4 e7
  rw [e3, e2] at hst
  exact ⟨s, e1.trans e0.symm, e9, e10, e11.trans e8, e12, e13, e14, e15, hst⟩

/-- **The loop over the children**, from the `j`-th with `k` left: it returns, having read `k`
proofs under the step's capacity, of the hashes of infos with that capacity; the claims they
pass on and the ones their proofs leave are, two by child, the claims to reduce, and what they
state is, one by one, what the children state. -/
theorem children (e : Execution) (hrec : Returns permute program e.memory e.steps 41382)
    (h32 : ef e.memory 32 = 1) : ∀ (k j : ℕ) {d : ℕ} {fp : F},
    After permute program e.memory e.steps d ⟨120, fp⟩ → cell e.memory (fp + 2) = natToF j →
    cell e.memory (fp + 6) = natToF (j + k) → j + k < P →
    ∃ (d' : ℕ) (ch : List (StepInfo BClaim × BClaim)),
      After permute program e.memory e.steps d' ⟨cell e.memory fp, cell e.memory (fp + 1)⟩
      ∧ ch.length = k
      ∧ ch = (Step.callsFrom e.memory k fp).map Prod.fst
      ∧ (∀ c ∈ ch, c.1.cap = cells e.memory (cell e.memory (fp + 4)) 8 ∧ ReadsInfo e c.1
        ∧ Verified permute e (Step.callsFrom e.memory k fp)
          (cells e.memory (cell e.memory (fp + 4)) 8) c)
      ∧ ∀ i (hi : i < ch.length),
        claimAt e.memory (cell e.memory (cell e.memory (fp + 3) + natToF (2 * (j + i)))) 21
            = ch[i].1.claim
          ∧ claimAt e.memory
            (cell e.memory (cell e.memory (fp + 3) + natToF (2 * (j + i) + 1))) 21 = ch[i].2
          ∧ cells e.memory (cell e.memory (fp + 5) + natToF (8 * (j + i))) 8
            = ch[i].1.statement
  | 0, j, d, fp, h, hc, hn, _ => by
    obtain ⟨hex, -⟩ := loop_head permute e.memory h
    have s := sem_of_after' permute program e.memory size_le (hex (hc.trans hn.symm)) 2
    sem_simp at s
    exact ⟨_, [], s.2, rfl, rfl, by simp, by simp⟩
  | k + 1, j, d, fp, h, hc, hn, hlt => by
    obtain ⟨-, hin⟩ := loop_head permute e.memory h
    have hne : cell e.memory (fp + 2) ≠ cell e.memory (fp + 6) := by
      rw [hc, hn]
      exact fun h => absurd (natToF_inj (by omega) hlt h) (by omega)
    obtain ⟨s1, hcap, hread, hhash, h316, hptr, a0, a1, a2, a3, h294⟩ :=
      child permute e.memory h32 (hin hne)
    obtain ⟨d1, s⟩ := hrec _ _ s1
    rw [a0, a1] at s
    obtain ⟨s2, hres, b0, b1, b2, b3, b4, b5, b6, hst⟩ := child_done permute e.memory h32 s
    obtain ⟨d', ch, s3, hlen, htail, hch, hcl⟩ := children e hrec h32 k (j + 1) s2
      (by rw [b2, hc, natToF_succ]) (by rw [b6, hn]; congr 1; omega) (by omega)
    rw [b0, b1] at s3
    rw [b4] at hch
    rw [b3, b5] at hcl
    have hkey : cell e.memory (fp + 3) + natToF (2 * j) = cell e.memory (fp + 316) := by
      rw [h316, hc, natToF_two_mul]
    refine ⟨d', (infoAt e.memory (fp + 12),
      claimAt e.memory (cell e.memory (cell e.memory (fp + 317) + 4)) 21) :: ch, s3,
      by rw [List.length_cons, hlen], by rw [htail]; rfl, ?_, ?_⟩
    · intro c hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · refine ⟨?_, ⟨_, hread, rfl⟩, cell e.memory (fp + 317), .head _, _, s1, ?_, ?_, rfl⟩
        · simpa only [infoAt, guest_code] using hcap
        · rw [a2]
          exact hhash
        · rw [a3]
      · obtain ⟨cap, read, frame, mem, call⟩ := hch c hmem
        exact ⟨cap, read, frame, .tail _ mem, call⟩
    · intro i hi
      cases i with
      | zero =>
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.add_zero, hkey, hptr]
          simp only [List.getElem_cons_zero, infoAt, guest_code]
        · rw [show 2 * (j + 0) + 1 = 2 * j + 1 from rfl, ← natToF_succ, ← add_assoc, hkey,
            hres]
          rfl
        · rw [Nat.add_zero, natToF_eight_mul, ← hc, hst, h294]
          simp only [List.getElem_cons_zero, infoAt, guest_code]
      | succ i =>
        have hi' : i < ch.length := by simpa using hi
        have e1 : j + (i + 1) = j + 1 + i := by omega
        rw [e1]
        exact hcl i hi'

/-! ## After the children -/

/-- The loop that fills what the children state with zeros goes on while its counter is not
two. -/
theorem zeros_head {n d : ℕ} {fp : F} (h : After permute program m n d ⟨126, fp⟩) :
    (cell m (fp + 2) = natToF 2 → After permute program m n (d + 5) ⟨131, fp⟩)
      ∧ (cell m (fp + 2) ≠ natToF 2 → After permute program m n (d + 5) ⟨42036, fp⟩) := by
  have s := sem_of_after' permute program m size_le h 5
  sem_simp at s
  sem_split s
  obtain ⟨hz, hnz⟩ := nonzero_test e1 e2 e3
  have h5 : cell m (fp + 5) = 0 ↔ cell m (fp + 2) = natToF 2 := by
    rw [e0]
    exact ⟨fun h => by rw [h, zero_add]; rfl,
      fun h => add_right_cancel (h.trans (zero_add _).symm)⟩
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rcases s with ⟨-, s⟩ | ⟨h1, -⟩
    · exact s
    · rw [hz (h5.mpr hc)] at h1
      exact absurd h1 zero_ne_one
  · rcases s with ⟨h0, -⟩ | ⟨-, s⟩
    · rw [hnz (mt h5.mp hc)] at h0
      exact absurd h0 one_ne_zero
    · exact s

/-- That loop, from the `j`-th child with `k` left to two: it returns, and what those state
is zeros. -/
theorem zeros (h8 : ef m 8 = 0) (h32 : ef m 32 = 1) {n : ℕ} : ∀ (k j : ℕ) {d : ℕ} {fp : F},
    After permute program m n d ⟨126, fp⟩ → cell m (fp + 2) = natToF j → j + k = 2 →
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩
      ∧ ∀ i < k, cells m (cell m (fp + 3) + natToF (8 * (j + i))) 8 = List.replicate 8 0
  | 0, j, d, fp, h, hc, hjk => by
    obtain ⟨hex, -⟩ := zeros_head permute m h
    obtain rfl : j = 2 := by omega
    have s := sem_of_after' permute program m size_le (hex hc) 2
    sem_simp at s
    exact ⟨_, s.2, by simp⟩
  | k + 1, j, d, fp, h, hc, hjk => by
    obtain ⟨-, hin⟩ := zeros_head permute m h
    have hne : cell m (fp + 2) ≠ natToF 2 := by
      rw [hc]
      exact fun h => absurd (natToF_inj (by unfold P; omega) (by unfold P; omega) h) (by omega)
    have s := sem_of_after' permute program m size_le (hin hne) 14
    sem_simp at s
    sem_split s
    simp only [← e2, ← e5, e4, h8, h32, mul_one] at e3 e6
    have hz := cells_eight_zero m e3.symm e6.symm
    rw [e1, e0, hc, ← natToF_eight_mul] at hz
    obtain ⟨d', s', hzs⟩ := zeros h8 h32 k (j + 1) s (by rw [e10, e7, hc, natToF_succ])
      (by omega)
    rw [e8, e9] at s'
    rw [e11] at hzs
    refine ⟨d', s', fun i hi => ?_⟩
    cases i with
    | zero => exact hz
    | succ i =>
      have e1 : j + (i + 1) = j + 1 + i := by omega
      rw [e1]
      exact hzs i (by omega)

/-- What the children that are not state is zeros, and the rule is asked what the step
states. -/
theorem stated (h8 : ef m 8 = 0) (h32 : ef m 32 = 1) {n d : ℕ} {fp : F}
    (hk : (cell m (fp + 155)).val ≤ 2) (h : After permute program m n d ⟨49011, fp⟩) :
    ∃ d' d'' G, After permute program m n d' ⟨49024, fp⟩
      ∧ After permute program m n d'' ⟨40902, G⟩
      ∧ cell m (G + 2) = cell m (fp + 155) ∧ cell m (G + 3) = cell m (fp + 159)
      ∧ cell m (G + 4) = cell m (fp + 17) + 128
      ∧ ∀ i < 2 - (cell m (fp + 155)).val,
        cells m (cell m (fp + 159) + natToF (8 * ((cell m (fp + 155)).val + i))) 8
          = List.replicate 8 0 := by
  have s := sem_of_after' permute program m size_le h 6
  sem_simp at s
  sem_split s
  obtain ⟨d1, s1, hz⟩ := zeros permute m h8 h32 (2 - (cell m (fp + 155)).val)
    (cell m (fp + 155)).val s (by rw [e2, natToF_val_self]) (by omega)
  rw [e0, e1] at s1
  rw [e3] at hz
  have s2 := sem_of_after' permute program m size_le s1 7
  sem_simp at s2
  sem_split s2
  have g4 := e5.trans e0
  have s3 := sem_of_after' permute program m size_le s2 2
  sem_simp at s3
  sem_split s3
  rw [e1, e2] at s3
  exact ⟨_, _, _, s3, s2, e3, e4, g4, hz⟩

/-- With a child, the claims are reduced into the step's info. -/
theorem reduce {n : ℕ}
    (hred : ∀ d fp, After permute program m n d ⟨40819, fp⟩ →
      (∃ K, 2 ≤ K ∧ K ≤ 4 ∧ cell m (fp + 3) = natToF K) →
      ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩)
    {d : ℕ} {fp : F} (hk : (cell m (fp + 155)).val ≤ 2)
    (h : After permute program m n d ⟨49024, fp⟩) :
    ∃ d', After permute program m n d' ⟨45844, fp⟩ ∧ (cell m (fp + 155) ≠ 0 →
      ∃ d'', let R := cell m (fp + 188)
        After permute program m n d'' ⟨40819, R⟩
        ∧ cell m (R + 2) = cell m (fp + 177) ∧ cell m (R + 3) = 2 * cell m (fp + 155)
        ∧ cell m (R + 4) = cell m (fp + 17) + 8 ∧ cell m (R + 5) = cell m (fp + 154)) := by
  have s := sem_of_after' permute program m size_le h 5
  sem_simp at s
  sem_split s
  obtain ⟨-, hnz⟩ := nonzero_test e1 e2 e3
  rcases s with ⟨h0, s⟩ | ⟨h1, s⟩
  · have s2 := sem_of_after' permute program m size_le s 2
    sem_simp at s2
    refine ⟨_, s2, fun hne => ?_⟩
    rw [hnz (by rwa [← e0])] at h0
    exact absurd h0 one_ne_zero
  · have hne : (cell m (fp + 155)).val ≠ 0 := fun hv =>
      zero_ne_one (α := F) (((nonzero_test e1 e2 e3).1 (by
        rw [← e0, ← natToF_val_self (cell m (fp + 155)), hv]
        rfl)).symm.trans h1)
    have s2 := sem_of_after' permute program m size_le s 9
    sem_simp at s2
    sem_split s2
    obtain ⟨d1, s3⟩ := hred _ _ s2 ⟨2 * (cell m (fp + 155)).val, by omega, by omega, by
      rw [natToF_two_mul, natToF_val_self]
      exact e5.trans e0⟩
    rw [e2, e3] at s3
    have s4 := sem_of_after' permute program m size_le s3 1
    sem_simp at s4
    exact ⟨_, s4, fun _ => ⟨_, s2, e4, e5.trans e0, e6.trans e1, e7⟩⟩

set_option maxRecDepth 8192 in
/-- The step's info is hashed into the public input. -/
theorem publish (h32 : ef m 32 = 1) {n d : ℕ} {fp : F} (hhead : cells m (fp + 18) 8 = stepHead)
    (z136 : cell m (fp + 136) = 0) (z137 : cell m (fp + 137) = 0)
    (h : After permute program m n d ⟨45844, fp⟩) :
    InN m (fp + 18) 136 ∧ cells m 0 8 = hashStep permute (infoAt m (fp + 18)) := by
  have s := sem_of_after' permute program m size_le h 32
  sem_simp at s
  sem_split s
  have hiv : cells m (fp + 189) 8 = [136, 0, 0, 0, 0, 0, 0, 0] := by
    rw [cells_eight]
    simp only [guest_code, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
  have hpos : ∀ j < 16, Pos permute m (fp + 189 + natToF (8 * j)) (fp + 18 + natToF (8 * j))
      (fp + 189 + natToF (8 * (j + 1))) true none true := fun j hj => by
    interval_cases j <;> simp only [guest_code, Nat.reduceMul, Nat.reduceAdd, add_zero] <;>
      with_reducible assumption
  have hl : Pos permute m (fp + 189 + natToF (8 * 16)) (fp + 18 + natToF (8 * 16)) (fp + 326)
      false none true := by simpa only [guest_code, Nat.reduceMul] using e25
  simp only [e24, e26, e29, ← e27, ← e30, h32, mul_one, guest_code] at e28 e31
  have hcopy := cells_eight_of_ef m (by simp only [guest_code]) (by simp only [guest_code])
    e28 e31
  refine ⟨info_in_memory permute m hpos hl, ?_⟩
  exact hcopy.trans (by
    simpa only [guest_code, hashStep] using hashInfo_infoAt permute m hhead
      (by simpa only [guest_code] using z136) (by simpa only [guest_code] using z137)
      hiv hpos hl)

/-! ## `main` -/

/-- **What a step's `main` does**, as `Chain.Programs.Spec.step` asks it, of a run's calls: its
public input is the hash of its info; it reads at most two proofs under its info's capacity, of
the hashes of infos with that capacity; it asks its rule what it states, of what the children
state; and with a child, it reduces the claims the children pass on and the ones their proofs
leave to the one its info has. The two functions that are not read here return to their
caller in the run (`hrec`; `hred`: the reduction, on the two or four claims it is given). -/
theorem step_spec {x : List F} {e : Execution}
    (hrec : Returns permute program e.memory e.steps 41382)
    (hred : ∀ d fp, After permute program e.memory e.steps d ⟨40819, fp⟩ →
      (∃ K, 2 ≤ K ∧ K ≤ 4 ∧ cell e.memory (fp + 3) = natToF K) →
      ∃ d', After permute program e.memory e.steps d' ⟨cell e.memory fp, cell e.memory (fp + 1)⟩)
    (h : e.Valid permute program x) :
    let info := Step.record e
    let children := Step.children e
    hashStep permute info = x ∧ ReadsInfo e info ∧ children.length ≤ 2
      ∧ (∀ c ∈ children, c.1.cap = info.cap ∧ ReadsInfo e c.1
        ∧ Verified permute e (Step.calls e) info.cap c)
      ∧ StatedAt permute program 40902 2 e (children.map (·.1.statement)) info.statement
      ∧ (children ≠ [] →
        Reduced permute e (children.flatMap fun c => [c.1.claim, c.2]) info.claim) := by
  obtain ⟨s, h8, h32, -⟩ := start permute h
  have hm : e.memory.size ≤ 2 ^ 26 := by
    obtain ⟨⟨κ, hκ, -, h26⟩, -⟩ := h
    rw [hκ]
    exact Nat.pow_le_pow_right (by omega) h26
  obtain ⟨d0, s⟩ := head permute e.memory s
  obtain ⟨d1, s1, hhead, z136, z137, h17, h154, hk, a0, a1, a2, a3, a4, a5, a6⟩ :=
    info permute e.memory hm s
  obtain ⟨d2, ch, s2, hlen, hchildren, hch, hcl⟩ := children permute e hrec h32
    (cell e.memory (e.fp + 155)).val 0 s1 a2 (by rw [a6, Nat.zero_add, natToF_val_self])
    (by unfold P; omega)
  rw [a0, a1] at s2
  rw [a4] at hch
  rw [a3, a5] at hcl
  obtain ⟨d3, dG, G, s3, sG, g2, g3, g4, hz⟩ := stated permute e.memory h8 h32 hk s2
  obtain ⟨d4, s4, hr⟩ := reduce permute e.memory hred hk s3
  obtain ⟨hread, hpub⟩ := publish permute e.memory h32 hhead z136 z137 s4
  have hcapeq : (infoAt e.memory (e.fp + 18)).cap = cells e.memory (e.fp + 138) 8 := by
    simp only [infoAt, guest_code]
  simp only [Step.record, Step.children, Step.calls, min_eq_left hk, ← hchildren]
  refine ⟨hpub.symm.trans (cells_publicInput permute _ h),
    ⟨_, hread, rfl⟩, by omega, fun c hc => ?_,
    ⟨dG, G, sG, ?_, fun i hi => ?_, fun i h1 h2 => ?_, ?_⟩,
    fun hne => ?_⟩
  · rw [hcapeq]
    exact hch c hc
  · rw [g2, List.length_map, hlen, natToF_val_self]
  · rw [List.length_map] at hi
    rw [g3, List.getElem_map]
    simpa only [Nat.zero_add] using (hcl i hi).2.2
  · rw [List.length_map, hlen] at h1
    have := hz (i - (cell e.memory (e.fp + 155)).val) (by omega)
    rw [show (cell e.memory (e.fp + 155)).val + (i - (cell e.memory (e.fp + 155)).val) = i
      from by omega] at this
    rw [g3]
    exact this
  · rw [g4, h17]
    rfl
  · have hn0 : cell e.memory (e.fp + 155) ≠ 0 := fun h0 =>
      hne (List.length_eq_zero_iff.mp (by rw [hlen, h0]; rfl))
    obtain ⟨d5, s5, r2, r3, r4, r5⟩ := hr hn0
    refine ⟨d5, s5, ?_, ?_, ?_⟩
    · rw [ClaimReduction.inputs, r2, r3, val_two_mul hk, ← hlen]
      exact map_range_pairs _ _ ch _ fun i hi => by
        have := hcl i hi
        rw [Nat.zero_add] at this
        exact ⟨this.1, this.2.1⟩
    · rw [r4, h17]
      rfl
    · rw [r5, h154]
      exact hcapeq.symm

end ZkGuest.Step0
