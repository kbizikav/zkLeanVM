module

public import ZkGuest.Sumloop
public import ZkGuest.Stir
public import ZkGuest.Params

@[expose] public section

/-!
# A round of the opening

`whir_round` (whir.py): the sumcheck that folds, the next commitment, the queries into the last
one, and the claim they leave (`tools/gen_guest.py`, `whir`).
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (permute : List F → List F) (m : Memory)

/-- The first powers of more are powers. -/
theorem powers_le (k : ℕ) {n : ℕ} (hk : k ≤ n) {alpha res : F} (h : Powers m n alpha res) :
    Powers m k alpha res := fun i hi => h i (by omega)

/-- A power of two below the tenth is a count the dot product takes. -/
theorem WhirRounds.pow_count {f : ℕ} (h : f < 10) :
    natToF (2 ^ f) = (512 : F) ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ natToF (2 ^ f) = natToF k := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
  · exact .inr ⟨2 ^ f, Nat.one_le_two_pow, lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ h)) (by decide), rfl⟩
  · exact .inl rfl

namespace WhirRound

/-- **What `whir_round` asks of its frame**: its counts are ones its callees' tables have, the
caller's to show (the guest only asserts them where it is debugged). -/
structure Asks (m : Memory) (bf ko bq kf nq : ℕ) (fp : F) : Prop where
  hbf : bf < 31
  bitsf : cell m (fp + 12) = natToF bf
  ko1 : 1 ≤ ko
  ko5 : ko < 5
  ood : cell m (fp + 11) = natToF ko
  hbq : bq < 31
  bitsq : cell m (fp + 10) = natToF bq
  hkf : kf < 10
  fold : cell m (fp + 4) = natToF kf
  width : cell m (fp + 5) = natToF (2 ^ kf)
  nq1 : 1 ≤ nq
  nq400 : nq < 400
  queries : cell m (fp + 7) = natToF nq

variable {m} in
theorem Asks.pow {bf ko bq kf nq : ℕ} {fp : F} (h : Asks m bf ko bq kf nq fp) :
    cell m (fp + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (fp + 5) = natToF k := by
  rw [h.width]
  exact WhirRounds.pow_count h.hkf

/-! The frame has the state at 2, the last root at 3, the count of variables folded at 4 and its
power of two at 5, whether the leaves are of base elements at 6, the count of queries at 7, the
size of the domain at 8, the claimed sum at 9, the bits of the queries' proof of work at 10, the
count of points out of the domain at 11 and the bits of the folding's proof of work at 12. -/

variable (heights : List (ℕ × ℕ × ℕ × F)) (bf ko nq : ℕ) {fp : F}

variable {m} in
/-- The counts of points out of the domain and of queries are ones the dot product takes. -/
theorem count {ko nq : ℕ} {x a b : F} (hko1 : 1 ≤ ko) (hko : ko < 5) (ha : a = natToF ko)
    (hq1 : 1 ≤ nq) (hq : nq < 400) (hb : b = natToF nq) (h : x = a ∨ x = b) :
    x = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ x = natToF k := by
  rcases h with h | h
  · exact .inr ⟨ko, hko1, by omega, h.trans ha⟩
  · exact .inr ⟨nq, hq1, hq, h.trans hb⟩

/-- The count of powers is one the table has: the guest checks it is 400 at most. -/
theorem index
    (hm : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : ℕ) (_ : ℕ) (bq : ℕ) (kf : ℕ) (_ : ℕ)
    (ha : Asks m bf ko bq kf nq fp)
    (_ : cell m (cell m (fp + 21) + 2) = cell m (fp + 2))
    (_ : In m (cell m (fp + 21) + 2))
    (_ : cell m (cell m (fp + 21) + 3) = cell m (fp + 4))
    (_ : In m (cell m (fp + 21) + 3))
    (_ : cell m (cell m (fp + 21) + 4) = cell m (fp + 9))
    (_ : In m (cell m (fp + 21) + 4))
    (_ : cell m (cell m (fp + 21) + 5) = cell m (fp + 12))
    (_ : In m (cell m (fp + 21) + 5))
    (_ : GroundSumcheck.Spec permute m bf (cell m (fp + 21)))
    (_ : cell m (cell m (fp + 21) + 6) = cell m (fp + 20))
    (_ : In m (cell m (fp + 21) + 6))
    (_ : cell m (cell m (fp + 21) + 7) = cell m (fp + 14))
    (_ : In m (cell m (fp + 21) + 7))
    (_ : cell m (cell m (fp + 21) + 8) = cell m (fp + 22))
    (_ : In m (cell m (fp + 21) + 8))
    (_ : cell m (cell m (fp + 24) + 2) = cell m (fp + 20))
    (_ : In m (cell m (fp + 24) + 2))
    (_ : cell m (cell m (fp + 24) + 3) = cell m (fp + 11))
    (_ : In m (cell m (fp + 24) + 3))
    (_ : Committed permute m ko (cell m (cell m (fp + 24) + 2)) (cell m (cell m (fp + 24) + 4)) (cell m (cell m (fp + 24) + 5)) (cell m (cell m (fp + 24) + 6)) (cell m (cell m (fp + 24) + 7)))
    (_ : cell m (cell m (fp + 24) + 4) = cell m (fp + 23))
    (_ : In m (cell m (fp + 24) + 4))
    (_ : cell m (cell m (fp + 24) + 5) = cell m (fp + 16))
    (_ : In m (cell m (fp + 24) + 5))
    (_ : cell m (cell m (fp + 24) + 6) = cell m (fp + 15))
    (_ : In m (cell m (fp + 24) + 6))
    (_ : cell m (cell m (fp + 24) + 7) = cell m (fp + 25))
    (_ : In m (cell m (fp + 24) + 7))
    (_ : cell m (cell m (fp + 27) + 2) = cell m (fp + 23))
    (_ : In m (cell m (fp + 27) + 2))
    (_ : cell m (cell m (fp + 27) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 27) + 3))
    (_ : cell m (cell m (fp + 27) + 4) = cell m (fp + 6))
    (_ : In m (cell m (fp + 27) + 4))
    (_ : cell m (cell m (fp + 27) + 5) = cell m (fp + 4))
    (_ : In m (cell m (fp + 27) + 5))
    (_ : cell m (cell m (fp + 27) + 6) = cell m (fp + 5))
    (_ : In m (cell m (fp + 27) + 6))
    (_ : cell m (cell m (fp + 27) + 7) = cell m (fp + 8))
    (_ : In m (cell m (fp + 27) + 7))
    (_ : cell m (cell m (fp + 27) + 8) = cell m (fp + 3))
    (_ : In m (cell m (fp + 27) + 8))
    (_ : cell m (cell m (fp + 27) + 9) = cell m (fp + 14))
    (_ : In m (cell m (fp + 27) + 9))
    (_ : cell m (cell m (fp + 27) + 10) = cell m (fp + 10))
    (_ : In m (cell m (fp + 27) + 10))
    (_ : Stir.Spec permute m heights (cell m (fp + 27)))
    (_ : cell m (cell m (fp + 27) + 11) = cell m (fp + 26))
    (_ : In m (cell m (fp + 27) + 11))
    (_ : cell m (cell m (fp + 27) + 12) = cell m (fp + 17))
    (_ : In m (cell m (fp + 27) + 12))
    (_ : cell m (cell m (fp + 27) + 13) = cell m (fp + 28))
    (_ : In m (cell m (fp + 27) + 13))
    (_ : cell m (fp + 13) = fp + 29)
    (_ : Pos permute m (cell m (fp + 26)) 8 (fp + 29) false none true)
    (_ : cell m (cell m (fp + 26) + 16) = cell m (fp + 46))
    (_ : In m (cell m (fp + 26) + 16))
    (_ : cell m (fp + 45) = cell m (fp + 46))
    (_ : cell m (fp + 47) = cell m (fp + 13) + 8)
    (c4x8 : cell m (fp + 48) = cell m (fp + 7) + cell m (fp + 11))
    (c4x9 : cell m (fp + 49) = cell m (fp + 48) + 1)
    (_ : cell m (cell m (fp + 49)) = cell m (fp + 50))
    (c4x10m : In m (cell m (fp + 49)))
    (c4x11 : 400 = cell m (fp + 49) + cell m (fp + 51))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (c5x0m : In m (cell m (fp + 51)))
    (_ : cell m (fp + 49) = cell m (fp + 53) + 1)
    (_ : 0 = cell m (fp + 54))
    (_ : cell m (cell m (fp + 54)) = cell m (fp + 55))
    (_ : In m (cell m (fp + 54)))
    (_ : cell m (fp + 53) = cell m (fp + 54) + cell m (fp + 56))
    (_ : cell m (cell m (fp + 56)) = cell m (fp + 57))
    (_ : In m (cell m (fp + 56)))
    (_ : cell m (fp + 60) = 4 * cell m (fp + 49)) :
    ∃ k, 1 ≤ k ∧ k < 401 ∧ cell m (fp + 49) = natToF k := by
  obtain ⟨-, -, -, hko, hood, -, -, -, -, -, -, hq, hnq⟩ := ha
  have e : cell m (fp + 49) = natToF (nq + ko + 1) := by
    rw [c4x9, c4x8, hnq, hood, natToF_add, natToF_add]
    rfl
  have v : (cell m (fp + 49)).val = nq + ko + 1 := by
    rw [e]
    exact Nat.mod_eq_of_lt (by unfold P; omega)
  have h : (cell m (fp + 49)).val < 401 :=
    lt_of_in m hm c4x10m c5x0m c4x11 (k := 401) (by decide) (by decide)
  exact ⟨nq + ko + 1, by omega, by omega, e⟩

/-- **What `whir_round` leaves**: the sumcheck's rounds, each with its proof of work, from the
state and the claimed sum, their challenges where the cell at 14 says; the next commitment, its
root at the cell at 16 and its points at the cell at 15; the queries, as their function (whose
frame is `g`) leaves them, their points at the cell at 17; the state at the cell at 13, a
duplex of the one after them; the powers of its rate, as many as queries and points and one,
the first before where the cell at 18 says; and at the cell at 19, the sumcheck's last target
and the answers and the folds, by the powers from the second. -/
def Spec (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F))
    (bf ko nq : ℕ) (fp : F) : Prop :=
  let g := cell m (fp + 27)
  ∃ s1 s2 s3 evals folds sumA pw : F,
    Summed m (GRound permute m 2 bf) (cell m (fp + 4)) (cell m (fp + 2)) (cell m (fp + 9)) s1 sumA
      (cell m (fp + 14))
    ∧ Committed permute m ko s1 s2 (cell m (fp + 16)) (cell m (fp + 15)) evals
    ∧ (Stir.Spec permute m heights g ∧ cell m (g + 2) = s2 ∧ cell m (g + 3) = cell m (fp + 7)
      ∧ cell m (g + 4) = cell m (fp + 6) ∧ cell m (g + 5) = cell m (fp + 4)
      ∧ cell m (g + 6) = cell m (fp + 5) ∧ cell m (g + 7) = cell m (fp + 8)
      ∧ cell m (g + 8) = cell m (fp + 3) ∧ cell m (g + 9) = cell m (fp + 14)
      ∧ cell m (g + 10) = cell m (fp + 10) ∧ cell m (g + 11) = s3
      ∧ cell m (g + 12) = cell m (fp + 17) ∧ cell m (g + 13) = folds)
    ∧ cells m (cell m (fp + 13)) 16 = duplex permute (cells m 8 8) (cells m s3 16)
    ∧ cell m (cell m (fp + 13) + 16) = cell m (s3 + 16)
    ∧ cell m (fp + 18) = pw + 5 ∧ Powers m (nq + ko + 1) (cell m (fp + 13) + 8) pw
    ∧ ef m (cell m (fp + 19)) = ef m sumA + (dotSum m false evals (cell m (fp + 18)) ko
      + dotSum m false folds (cell m (fp + 18) + 5 * natToF ko) nq)

theorem of
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : ℕ) (_ : ℕ) (bq : ℕ) (kf : ℕ) (_ : ℕ)
    (ha : Asks m bf ko bq kf nq fp)
    (c0x2 : cell m (cell m (fp + 21) + 2) = cell m (fp + 2))
    (_ : In m (cell m (fp + 21) + 2))
    (c0x3 : cell m (cell m (fp + 21) + 3) = cell m (fp + 4))
    (_ : In m (cell m (fp + 21) + 3))
    (c0x4 : cell m (cell m (fp + 21) + 4) = cell m (fp + 9))
    (_ : In m (cell m (fp + 21) + 4))
    (_ : cell m (cell m (fp + 21) + 5) = cell m (fp + 12))
    (_ : In m (cell m (fp + 21) + 5))
    (c0k : GroundSumcheck.Spec permute m bf (cell m (fp + 21)))
    (c1x0 : cell m (cell m (fp + 21) + 6) = cell m (fp + 20))
    (_ : In m (cell m (fp + 21) + 6))
    (c1x1 : cell m (cell m (fp + 21) + 7) = cell m (fp + 14))
    (_ : In m (cell m (fp + 21) + 7))
    (c1x2 : cell m (cell m (fp + 21) + 8) = cell m (fp + 22))
    (_ : In m (cell m (fp + 21) + 8))
    (c1x5 : cell m (cell m (fp + 24) + 2) = cell m (fp + 20))
    (_ : In m (cell m (fp + 24) + 2))
    (_ : cell m (cell m (fp + 24) + 3) = cell m (fp + 11))
    (_ : In m (cell m (fp + 24) + 3))
    (c1k : Committed permute m ko (cell m (cell m (fp + 24) + 2)) (cell m (cell m (fp + 24) + 4)) (cell m (cell m (fp + 24) + 5)) (cell m (cell m (fp + 24) + 6)) (cell m (cell m (fp + 24) + 7)))
    (c2x0 : cell m (cell m (fp + 24) + 4) = cell m (fp + 23))
    (_ : In m (cell m (fp + 24) + 4))
    (c2x1 : cell m (cell m (fp + 24) + 5) = cell m (fp + 16))
    (_ : In m (cell m (fp + 24) + 5))
    (c2x2 : cell m (cell m (fp + 24) + 6) = cell m (fp + 15))
    (_ : In m (cell m (fp + 24) + 6))
    (c2x3 : cell m (cell m (fp + 24) + 7) = cell m (fp + 25))
    (_ : In m (cell m (fp + 24) + 7))
    (c2x6 : cell m (cell m (fp + 27) + 2) = cell m (fp + 23))
    (_ : In m (cell m (fp + 27) + 2))
    (c2x7 : cell m (cell m (fp + 27) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 27) + 3))
    (c2x8 : cell m (cell m (fp + 27) + 4) = cell m (fp + 6))
    (_ : In m (cell m (fp + 27) + 4))
    (c2x9 : cell m (cell m (fp + 27) + 5) = cell m (fp + 4))
    (_ : In m (cell m (fp + 27) + 5))
    (c2x10 : cell m (cell m (fp + 27) + 6) = cell m (fp + 5))
    (_ : In m (cell m (fp + 27) + 6))
    (c2x11 : cell m (cell m (fp + 27) + 7) = cell m (fp + 8))
    (_ : In m (cell m (fp + 27) + 7))
    (c3x0 : cell m (cell m (fp + 27) + 8) = cell m (fp + 3))
    (_ : In m (cell m (fp + 27) + 8))
    (c3x1 : cell m (cell m (fp + 27) + 9) = cell m (fp + 14))
    (_ : In m (cell m (fp + 27) + 9))
    (c3x2 : cell m (cell m (fp + 27) + 10) = cell m (fp + 10))
    (_ : In m (cell m (fp + 27) + 10))
    (c3k : Stir.Spec permute m heights (cell m (fp + 27)))
    (c4x0 : cell m (cell m (fp + 27) + 11) = cell m (fp + 26))
    (_ : In m (cell m (fp + 27) + 11))
    (c4x1 : cell m (cell m (fp + 27) + 12) = cell m (fp + 17))
    (_ : In m (cell m (fp + 27) + 12))
    (c4x2 : cell m (cell m (fp + 27) + 13) = cell m (fp + 28))
    (_ : In m (cell m (fp + 27) + 13))
    (c4x3 : cell m (fp + 13) = fp + 29)
    (c4x4 : Pos permute m (cell m (fp + 26)) 8 (fp + 29) false none true)
    (c4x5 : cell m (cell m (fp + 26) + 16) = cell m (fp + 46))
    (_ : In m (cell m (fp + 26) + 16))
    (c4x6 : cell m (fp + 45) = cell m (fp + 46))
    (c4x7 : cell m (fp + 47) = cell m (fp + 13) + 8)
    (c4x8 : cell m (fp + 48) = cell m (fp + 7) + cell m (fp + 11))
    (c4x9 : cell m (fp + 49) = cell m (fp + 48) + 1)
    (_ : cell m (cell m (fp + 49)) = cell m (fp + 50))
    (_ : In m (cell m (fp + 49)))
    (_ : 400 = cell m (fp + 49) + cell m (fp + 51))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (_ : cell m (fp + 49) = cell m (fp + 53) + 1)
    (_ : 0 = cell m (fp + 54))
    (_ : cell m (cell m (fp + 54)) = cell m (fp + 55))
    (_ : In m (cell m (fp + 54)))
    (_ : cell m (fp + 53) = cell m (fp + 54) + cell m (fp + 56))
    (_ : cell m (cell m (fp + 56)) = cell m (fp + 57))
    (_ : In m (cell m (fp + 56)))
    (_ : cell m (fp + 60) = 4 * cell m (fp + 49))
    (c5i : ℕ)
    (c5lo : 1 ≤ c5i)
    (c5lt : c5i < 401)
    (c5a : cell m (fp + 49) = natToF c5i)
    (c5t : Powers m c5i (cell m (fp + 47)) (cell m (fp + 58)))
    (c6x0 : cell m (fp + 18) = cell m (fp + 58) + 5)
    (c6x1 : cell m (fp + 62) = fp + 63)
    (c6x4 : cell m (cell m (fp + 68) + 2) = cell m (fp + 25))
    (_ : In m (cell m (fp + 68) + 2))
    (c6x5 : cell m (cell m (fp + 68) + 3) = cell m (fp + 18))
    (_ : In m (cell m (fp + 68) + 3))
    (c6x6 : cell m (cell m (fp + 68) + 4) = cell m (fp + 62))
    (_ : In m (cell m (fp + 68) + 4))
    (c6x7 : cell m (cell m (fp + 68) + 5) = cell m (fp + 11))
    (_ : In m (cell m (fp + 68) + 5))
    (c6k : DotEE.Spec m (cell m (fp + 68)))
    (c7x0 : cell m (fp + 69) = fp + 70)
    (c7x1 : cell m (fp + 75) = 5 * cell m (fp + 11))
    (c7x2 : cell m (fp + 76) = cell m (fp + 18) + cell m (fp + 75))
    (c7x5 : cell m (cell m (fp + 77) + 2) = cell m (fp + 28))
    (_ : In m (cell m (fp + 77) + 2))
    (c7x6 : cell m (cell m (fp + 77) + 3) = cell m (fp + 76))
    (_ : In m (cell m (fp + 77) + 3))
    (c7x7 : cell m (cell m (fp + 77) + 4) = cell m (fp + 69))
    (_ : In m (cell m (fp + 77) + 4))
    (c7x8 : cell m (cell m (fp + 77) + 5) = cell m (fp + 7))
    (_ : In m (cell m (fp + 77) + 5))
    (c7k : DotEE.Spec m (cell m (fp + 77)))
    (c8x0 : cell m (fp + 78) = fp + 79)
    (c8x1 : ef m (fp + 79) = ef m (fp + 63) + ef m (fp + 70))
    (c8x2 : cell m (fp + 19) = fp + 84)
    (c8x3 : ef m (fp + 84) = ef m (cell m (fp + 22)) + ef m (cell m (fp + 78))) :
    Spec permute m heights bf ko nq fp := by
  obtain ⟨-, -, -, hko, hood, -, -, -, -, -, -, hq, hnq⟩ := ha
  rw [GroundSumcheck.Spec, c0x3, c0x2, c0x4, c1x0, c1x2, c1x1] at c0k
  rw [c1x5, c2x0, c2x1, c2x2, c2x3] at c1k
  have e : cell m (fp + 49) = natToF (nq + ko + 1) := by
    rw [c4x9, c4x8, hnq, hood, natToF_add, natToF_add]
    rfl
  have ei : c5i = nq + ko + 1 :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (c5a.symm.trans e)
  rw [ei, c4x7] at c5t
  obtain ⟨n0, le0, hn0, d0⟩ := c6k
  rw [c6x7, hood] at hn0
  rw [← natToF_inj (by unfold P; omega) (by unfold P; omega) hn0, c6x6, c6x1, c6x4, c6x5] at d0
  obtain ⟨n1, le1, hn1, d1⟩ := c7k
  rw [c7x8, hnq] at hn1
  rw [← natToF_inj (by unfold P; omega) (by unfold P; omega) hn1, c7x7, c7x0, c7x5, c7x6, c7x2,
    c7x1, hood] at d1
  refine ⟨_, _, _, _, _, _, _, c0k, c1k, ⟨c3k, c2x6, c2x7, c2x8, c2x9, c2x10, c2x11, c3x0, c3x1,
    c3x2, c4x0, c4x1, c4x2⟩, ?_, ?_, c6x0, c5t, ?_⟩
  · rw [c4x3]
    exact pos_duplex permute m c4x4
  · rw [c4x3, add_assoc]
    exact c4x6.trans c4x5.symm
  · rw [c8x2, c8x3, c8x0, c8x1, d0, d1]

end WhirRound

end ZkGuest
