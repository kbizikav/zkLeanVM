module

public import ZkGuest.Whir

@[expose] public section

/-!
# The opening

`whir_open` (whir.py): the rounds, a loop of `whir_round`; the last sumcheck and the final
polynomial; and the claims the rounds leave, against the final value (`tools/gen_guest.py`,
`opening`).
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (permute : List F → List F) (m : Memory)

/-- **An opening's parameters**: the count of rounds, and by round the count of variables
folded, the count of queries and the bits of their proof of work, the count of points out of
the domain and the bits of the folding's proof of work. -/
structure Shape where
  rounds : ℕ
  folds : List ℕ
  queries : List ℕ
  queryBits : List ℕ
  oods : List ℕ
  foldBits : List ℕ

/-- The parameters are ones the guest's tables have, a round and the last. -/
structure Shape.Ok (sh : Shape) : Prop where
  rounds : sh.rounds < 100
  folds : sh.rounds ≤ sh.folds.length ∧ ∀ x ∈ sh.folds, x < 10
  queries : sh.rounds < sh.queries.length ∧ ∀ x ∈ sh.queries, 1 ≤ x ∧ x < 400
  queryBits : sh.rounds < sh.queryBits.length ∧ ∀ x ∈ sh.queryBits, x < 31
  oods : sh.rounds < sh.oods.length ∧ ∀ x ∈ sh.oods, 1 ≤ x ∧ x < 5
  foldBits : sh.rounds < sh.foldBits.length ∧ ∀ x ∈ sh.foldBits, x < 31

namespace WhirRounds

/-! ## The rounds

A loop's frame has the round at 2; the arrays, by round, of the powers at 3, of the sumchecks'
challenges at 4, of the points out of the domain at 5 and of the queries' points at 6; at 7 the
array of states, roots, claimed sums and sizes of the domain, four a round; the lists of the
counts of variables folded at 8 and of the bits of the foldings' proofs of work at 9, the count
of rounds at 10, and the lists of the counts of points out of the domain at 11, of queries at
12 and of the bits of their proofs of work at 13. The next turn's is at `K`. -/

/-- The round is one there is, and the lists are the parameters'. -/
def Inv (_ : List F → List F) (m : Memory) (_ : List (ℕ × ℕ × ℕ × F))
    (_ : F) (sh : Shape)
    (_ : F) (fp : F) : Prop :=
  ∃ r, r ≤ sh.rounds ∧ cell m (fp + 2) = natToF r ∧ cell m (fp + 10) = natToF sh.rounds
    ∧ Listed m sh.folds (cell m (fp + 8)) ∧ Listed m sh.foldBits (cell m (fp + 9))
    ∧ Listed m sh.oods (cell m (fp + 11)) ∧ Listed m sh.queries (cell m (fp + 12))
    ∧ Listed m sh.queryBits (cell m (fp + 13))

/-- The loop leaves at the count of rounds. -/
def Exit (_ : List F → List F) (m : Memory) (_ : List (ℕ × ℕ × ℕ × F))
    (_ : F) (_ : Shape)
    (_ : F) (fp : F) : Prop :=
  cell m (fp + 2) = cell m (fp + 10)

/-- **Round `r`**: `whir_round`, on a frame `g`, of the round's parameters; from the state, the
root, the claimed sum and the size of the domain the array has for the round, the first round
told apart; what it leaves is in the arrays, the size of the domain cut. -/
def RoundAt (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F))
    (cut : F) (sh : Shape)
    (combs rands points stirs carry : F) (r : ℕ) : Prop :=
  ∃ g, WhirRound.Asks m (sh.foldBits.getD r 0) (sh.oods.getD (r + 1) 0) (sh.queryBits.getD r 0)
      (sh.folds.getD r 0) (sh.queries.getD r 0) g
    ∧ WhirRound.Spec permute m heights (sh.foldBits.getD r 0) (sh.oods.getD (r + 1) 0)
      (sh.queries.getD r 0) g
    ∧ cell m (g + 2) = cell m (carry + 4 * natToF r)
    ∧ cell m (g + 3) = cell m (carry + 4 * natToF r + 1)
    ∧ cell m (g + 9) = cell m (carry + 4 * natToF r + 2)
    ∧ cell m (g + 8) = cell m (carry + 4 * natToF r + 3)
    ∧ cell m (g + 6) = (if r = 0 then 1 else 0)
    ∧ cell m (carry + 4 * natToF r + 4) = cell m (g + 13)
    ∧ cell m (carry + 4 * natToF r + 5) = cell m (g + 16)
    ∧ cell m (carry + 4 * natToF r + 6) = cell m (g + 19)
    ∧ cell m (carry + 4 * natToF r + 3)
      = cell m (carry + 4 * natToF r + 7) + (if r = 0 then cut else 1)
    ∧ cell m (rands + natToF r) = cell m (g + 14)
    ∧ cell m (points + natToF r) = cell m (g + 15)
    ∧ cell m (stirs + natToF r) = cell m (g + 17)
    ∧ cell m (combs + natToF r) = cell m (g + 18)

/-- **A turn**: the frame's round, and the next turn has the frame's values, one round on. -/
def Body (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F))
    (cut : F) (sh : Shape)
    (K : F) (fp : F) : Prop :=
  (∃ r, r < sh.rounds ∧ cell m (fp + 2) = natToF r
      ∧ RoundAt permute m heights cut sh (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5))
        (cell m (fp + 6)) (cell m (fp + 7)) r)
    ∧ cell m (cell m (fp + K) + 2) = cell m (fp + 2) + 1
    ∧ ∀ c ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List F),
      cell m (cell m (fp + K) + c) = cell m (fp + c)

/-- **What the loop leaves**: the rounds from the frame's on. -/
def Spec (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F))
    (cut : F) (sh : Shape)
    (_ : F) (fp : F) : Prop :=
  ∃ r0, r0 ≤ sh.rounds ∧ cell m (fp + 2) = natToF r0 ∧ ∀ r, r0 ≤ r → r < sh.rounds →
    RoundAt permute m heights cut sh (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5))
      (cell m (fp + 6)) (cell m (fp + 7)) r

/-- Whether the round is the first, as the guest tells. -/
def Met (_ : List F → List F) (m : Memory) (_ : List (ℕ × ℕ × ℕ × F))
    (_ : F) (_ : Shape)
    (_ : F) (fp : F) : Prop :=
  (cell m (fp + 25) = 0 ∧ cell m (fp + 24) = 1) ∨ (cell m (fp + 25) ≠ 0 ∧ cell m (fp + 24) = 0)

/-- The size of the domain after the round: the first cuts it by `cut`. -/
def Met1 (_ : List F → List F) (m : Memory) (_ : List (ℕ × ℕ × ℕ × F))
    (cut : F) (_ : Shape) (_ : F) (fp : F) : Prop :=
  (cell m (fp + 25) = 0 ∧ cell m (fp + 23) = cell m (fp + 55) + cut)
    ∨ (cell m (fp + 25) ≠ 0 ∧ cell m (fp + 23) = cell m (fp + 55) + 1)

variable (heights : List (ℕ × ℕ × ℕ × F)) (cut : F) (sh : Shape) (K : F) {fp : F}

variable {m} in
/-- An element of a list in the memory, where an index and an address say. -/
theorem Listed.at {L : List ℕ} {p : F} (h : Listed m L p) {r : ℕ} (hr : r < L.length)
    {i q c : F} (hi : i = natToF r) (hq : q = p + i) (hc : cell m q = c) :
    c = natToF (L.getD r 0) := by
  rw [← hc, hq, hi, h r hr, List.getD_eq_getElem L 0 hr]

/-- A turn that goes on is of a round before the last. -/
theorem turn (inv : Inv permute m heights cut sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 14) + cell m (fp + 10))
    (c0x1 : cell m (fp + 16) = cell m (fp + 14) * cell m (fp + 15))
    (co : cell m (fp + 16) = 1) :
    ∃ r, r < sh.rounds ∧ cell m (fp + 2) = natToF r ∧ cell m (fp + 10) = natToF sh.rounds
      ∧ Listed m sh.folds (cell m (fp + 8)) ∧ Listed m sh.foldBits (cell m (fp + 9))
      ∧ Listed m sh.oods (cell m (fp + 11)) ∧ Listed m sh.queries (cell m (fp + 12))
      ∧ Listed m sh.queryBits (cell m (fp + 13)) := by
  obtain ⟨r, le, h2, h10, rest⟩ := inv
  refine ⟨r, lt_of_le_of_ne le fun e => ?_, h2, h10, rest⟩
  rw [h2, h10, e, right_eq_add] at c0x0
  rw [c0x1, c0x0, zero_mul] at co
  exact zero_ne_one co

theorem exit_z
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : Shape)
    (_ : sh.Ok)
    (_ : Inv permute m heights cut sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 14) + cell m (fp + 10))
    (c0x1 : cell m (fp + 16) = cell m (fp + 14) * cell m (fp + 15))
    (c0x2 : 1 = cell m (fp + 17) + cell m (fp + 16))
    (c0x3 : 0 = cell m (fp + 17) * cell m (fp + 14))
    (cz : cell m (fp + 16) = 0) :
    Exit permute m heights cut sh K fp :=
  eq_of_test c0x0 c0x1 c0x2 c0x3 cz

theorem met_z
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : Shape)
    (_ : sh.Ok)
    (_ : Inv permute m heights cut sh K fp)
    (co0x7 : cell m (fp + 27) = cell m (fp + 25) * cell m (fp + 26))
    (co0x8 : 1 = cell m (fp + 28) + cell m (fp + 27))
    (co0x9 : 0 = cell m (fp + 28) * cell m (fp + 25))
    (co0z : cell m (fp + 27) = 0)
    (co0z0x0 : 1 = cell m (fp + 24)) :
    Met permute m heights cut sh K fp :=
  .inl ⟨zero_of_test co0x7 co0x8 co0x9 co0z, co0z0x0.symm⟩

theorem met_o
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : Shape)
    (_ : sh.Ok)
    (_ : Inv permute m heights cut sh K fp)
    (co0x7 : cell m (fp + 27) = cell m (fp + 25) * cell m (fp + 26))
    (_ : 1 = cell m (fp + 28) + cell m (fp + 27))
    (_ : 0 = cell m (fp + 28) * cell m (fp + 25))
    (co0o : cell m (fp + 27) = 1)
    (co0o0x0 : 0 = cell m (fp + 24)) :
    Met permute m heights cut sh K fp :=
  .inr ⟨fun h => by rw [co0x7, h, zero_mul] at co0o; exact zero_ne_one co0o, co0o0x0.symm⟩

/-- The count of variables folded is one the table of powers of two has. -/
theorem index
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : Shape)
    (ok : sh.Ok)
    (inv : Inv permute m heights cut sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 14) + cell m (fp + 10))
    (c0x1 : cell m (fp + 16) = cell m (fp + 14) * cell m (fp + 15))
    (_ : 1 = cell m (fp + 17) + cell m (fp + 16))
    (_ : 0 = cell m (fp + 17) * cell m (fp + 14))
    (co : cell m (fp + 16) = 1)
    (_ : cell m (fp + 18) = 4 * cell m (fp + 2))
    (_ : cell m (fp + 19) = cell m (fp + 7) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 19)) = cell m (fp + 20))
    (_ : In m (cell m (fp + 19)))
    (_ : cell m (cell m (fp + 19) + 1) = cell m (fp + 21))
    (_ : In m (cell m (fp + 19) + 1))
    (_ : cell m (cell m (fp + 19) + 2) = cell m (fp + 22))
    (_ : In m (cell m (fp + 19) + 2))
    (_ : cell m (cell m (fp + 19) + 3) = cell m (fp + 23))
    (_ : In m (cell m (fp + 19) + 3))
    (_ : cell m (fp + 2) = cell m (fp + 25))
    (_ : cell m (fp + 27) = cell m (fp + 25) * cell m (fp + 26))
    (_ : 1 = cell m (fp + 28) + cell m (fp + 27))
    (_ : 0 = cell m (fp + 28) * cell m (fp + 25))
    (_ : Met permute m heights cut sh K fp)
    (co1x0 : cell m (fp + 30) = cell m (fp + 8) + cell m (fp + 2))
    (co1x1 : cell m (cell m (fp + 30)) = cell m (fp + 29))
    (_ : In m (cell m (fp + 30)))
    (_ : cell m (fp + 32) = 2 * cell m (fp + 29)) :
    ∃ k, k < 33 ∧ cell m (fp + 29) = natToF k := by
  obtain ⟨r, lt, h2, -, hf, -⟩ := turn permute m heights cut sh K inv c0x0 c0x1 co
  have hr : r < sh.folds.length := lt_of_lt_of_le lt ok.folds.1
  refine ⟨sh.folds.getD r 0, ?_, Listed.at hf hr h2 co1x0 co1x1⟩
  rw [List.getD_eq_getElem _ 0 hr]
  exact lt_trans (ok.folds.2 _ (List.getElem_mem hr)) (by decide)

theorem val_natToF {x : ℕ} (h : x < P) : (natToF x).val = x := Nat.mod_eq_of_lt h

/-- A power of two below the tenth is a count the dot product takes. -/
theorem pow_count {f : ℕ} (h : f < 10) :
    natToF (2 ^ f) = (512 : F) ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ natToF (2 ^ f) = natToF k := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
  · exact .inr ⟨2 ^ f, Nat.one_le_two_pow, lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ h)) (by decide), rfl⟩
  · exact .inl rfl

/-- **What the round's `whir_round` asks**: its parameters are the lists' at the round. -/
theorem asks
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : Shape)
    (ok : sh.Ok)
    (inv : Inv permute m heights cut sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 14) + cell m (fp + 10))
    (c0x1 : cell m (fp + 16) = cell m (fp + 14) * cell m (fp + 15))
    (_ : 1 = cell m (fp + 17) + cell m (fp + 16))
    (_ : 0 = cell m (fp + 17) * cell m (fp + 14))
    (co : cell m (fp + 16) = 1)
    (_ : cell m (fp + 18) = 4 * cell m (fp + 2))
    (_ : cell m (fp + 19) = cell m (fp + 7) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 19)) = cell m (fp + 20))
    (_ : In m (cell m (fp + 19)))
    (_ : cell m (cell m (fp + 19) + 1) = cell m (fp + 21))
    (_ : In m (cell m (fp + 19) + 1))
    (_ : cell m (cell m (fp + 19) + 2) = cell m (fp + 22))
    (_ : In m (cell m (fp + 19) + 2))
    (_ : cell m (cell m (fp + 19) + 3) = cell m (fp + 23))
    (_ : In m (cell m (fp + 19) + 3))
    (_ : cell m (fp + 2) = cell m (fp + 25))
    (_ : cell m (fp + 27) = cell m (fp + 25) * cell m (fp + 26))
    (_ : 1 = cell m (fp + 28) + cell m (fp + 27))
    (_ : 0 = cell m (fp + 28) * cell m (fp + 25))
    (_ : Met permute m heights cut sh K fp)
    (co1x0 : cell m (fp + 30) = cell m (fp + 8) + cell m (fp + 2))
    (co1x1 : cell m (cell m (fp + 30)) = cell m (fp + 29))
    (_ : In m (cell m (fp + 30)))
    (_ : cell m (fp + 32) = 2 * cell m (fp + 29))
    (co1i : ℕ)
    (co1lt : co1i < 33)
    (co1a : cell m (fp + 29) = natToF co1i)
    (co1t : cell m (fp + 31) = natToF (2 ^ co1i))
    (co2x0 : cell m (cell m (fp + 30)) = cell m (fp + 34))
    (_ : In m (cell m (fp + 30)))
    (co2x1 : cell m (fp + 35) = cell m (fp + 12) + cell m (fp + 2))
    (co2x2 : cell m (cell m (fp + 35)) = cell m (fp + 36))
    (_ : In m (cell m (fp + 35)))
    (co2x3 : cell m (fp + 37) = cell m (fp + 13) + cell m (fp + 2))
    (co2x4 : cell m (cell m (fp + 37)) = cell m (fp + 38))
    (_ : In m (cell m (fp + 37)))
    (co2x5 : cell m (fp + 39) = cell m (fp + 11) + cell m (fp + 2))
    (co2x6 : cell m (cell m (fp + 39) + 1) = cell m (fp + 40))
    (_ : In m (cell m (fp + 39) + 1))
    (co2x7 : cell m (fp + 41) = cell m (fp + 9) + cell m (fp + 2))
    (co2x8 : cell m (cell m (fp + 41)) = cell m (fp + 42))
    (_ : In m (cell m (fp + 41)))
    (_ : cell m (cell m (fp + 46) + 2) = cell m (fp + 20))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 21))
    (_ : In m (cell m (fp + 46) + 3))
    (co3x1 : cell m (cell m (fp + 46) + 4) = cell m (fp + 34))
    (_ : In m (cell m (fp + 46) + 4))
    (co3x2 : cell m (cell m (fp + 46) + 5) = cell m (fp + 31))
    (_ : In m (cell m (fp + 46) + 5))
    (_ : cell m (cell m (fp + 46) + 6) = cell m (fp + 24))
    (_ : In m (cell m (fp + 46) + 6))
    (co3x4 : cell m (cell m (fp + 46) + 7) = cell m (fp + 36))
    (_ : In m (cell m (fp + 46) + 7))
    (_ : cell m (cell m (fp + 46) + 8) = cell m (fp + 23))
    (_ : In m (cell m (fp + 46) + 8))
    (_ : cell m (cell m (fp + 46) + 9) = cell m (fp + 22))
    (_ : In m (cell m (fp + 46) + 9))
    (co3x7 : cell m (cell m (fp + 46) + 10) = cell m (fp + 38))
    (_ : In m (cell m (fp + 46) + 10))
    (co3x8 : cell m (cell m (fp + 46) + 11) = cell m (fp + 40))
    (_ : In m (cell m (fp + 46) + 11))
    (co3x9 : cell m (cell m (fp + 46) + 12) = cell m (fp + 42))
    (_ : In m (cell m (fp + 46) + 12)) :
    WhirRound.Asks m (cell m (fp + 42)).val (cell m (fp + 40)).val (cell m (fp + 38)).val
      (cell m (fp + 34)).val (cell m (fp + 36)).val (cell m (fp + 46)) := by
  obtain ⟨r, lt, h2, -, hf, hfb, ho, hq, hqb⟩ := turn permute m heights cut sh K inv c0x0 c0x1 co
  have lf : r < sh.folds.length := lt_of_lt_of_le lt ok.folds.1
  have lfb : r < sh.foldBits.length := lt_trans lt ok.foldBits.1
  have lo : r + 1 < sh.oods.length := lt_of_le_of_lt lt ok.oods.1
  have lq : r < sh.queries.length := lt_trans lt ok.queries.1
  have lqb : r < sh.queryBits.length := lt_trans lt ok.queryBits.1
  have e42 := Listed.at hfb lfb h2 co2x7 co2x8
  have e40 := Listed.at ho lo (i := natToF (r + 1)) rfl
    (by rw [co2x5, h2, add_assoc]; exact congrArg _ (natToF_add r 1).symm) co2x6
  have e38 := Listed.at hqb lqb h2 co2x3 co2x4
  have e36 := Listed.at hq lq h2 co2x1 co2x2
  have e34 := Listed.at hf lf h2 co1x0 co2x0
  have bf := ok.folds.2 _ (List.getElem_mem lf)
  have bfb := ok.foldBits.2 _ (List.getElem_mem lfb)
  have bo := ok.oods.2 _ (List.getElem_mem lo)
  have bq := ok.queries.2 _ (List.getElem_mem lq)
  have bqb := ok.queryBits.2 _ (List.getElem_mem lqb)
  rw [← List.getD_eq_getElem _ 0 lf] at bf
  rw [← List.getD_eq_getElem _ 0 lfb] at bfb
  rw [← List.getD_eq_getElem _ 0 lo] at bo
  rw [← List.getD_eq_getElem _ 0 lq] at bq
  rw [← List.getD_eq_getElem _ 0 lqb] at bqb
  have ei : co1i = sh.folds.getD r 0 :=
    natToF_inj (by unfold P; omega) (by unfold P; omega)
      (co1a.symm.trans ((co1x1.symm.trans co2x0).trans e34))
  rw [e42, e40, e38, e34, e36, val_natToF (by unfold P; omega), val_natToF (by unfold P; omega),
    val_natToF (by unfold P; omega), val_natToF (by unfold P; omega),
    val_natToF (by unfold P; omega)]
  refine ⟨bfb, co3x9.trans e42, bo.1, bo.2, co3x8.trans e40, bqb, co3x7.trans e38, bf,
    co3x1.trans e34, ?_, bq.1, bq.2, co3x4.trans e36⟩
  rw [co3x2, co1t, ei]
  exact pow_count bf

theorem met1_z
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : Shape)
    (_ : sh.Ok)
    (_ : Inv permute m heights cut sh K fp)
    (co5x3 : cell m (fp + 57) = cell m (fp + 25) * cell m (fp + 56))
    (co5x4 : 1 = cell m (fp + 58) + cell m (fp + 57))
    (co5x5 : 0 = cell m (fp + 58) * cell m (fp + 25))
    (co5z : cell m (fp + 57) = 0)
    (co5z0x0 : cell m (fp + 23) = cell m (fp + 55) + cut) :
    Met1 permute m heights cut sh K fp :=
  .inl ⟨zero_of_test co5x3 co5x4 co5x5 co5z, co5z0x0⟩

theorem met1_o
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : Shape)
    (_ : sh.Ok)
    (_ : Inv permute m heights cut sh K fp)
    (co5x3 : cell m (fp + 57) = cell m (fp + 25) * cell m (fp + 56))
    (_ : 1 = cell m (fp + 58) + cell m (fp + 57))
    (_ : 0 = cell m (fp + 58) * cell m (fp + 25))
    (co5o : cell m (fp + 57) = 1)
    (co5o0x0 : cell m (fp + 23) = cell m (fp + 55) + 1) :
    Met1 permute m heights cut sh K fp :=
  .inr ⟨fun h => by rw [co5x3, h, zero_mul] at co5o; exact zero_ne_one co5o, co5o0x0⟩

theorem body_o
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : Shape)
    (ok : sh.Ok)
    (inv : Inv permute m heights cut sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 14) + cell m (fp + 10))
    (c0x1 : cell m (fp + 16) = cell m (fp + 14) * cell m (fp + 15))
    (_ : 1 = cell m (fp + 17) + cell m (fp + 16))
    (_ : 0 = cell m (fp + 17) * cell m (fp + 14))
    (co : cell m (fp + 16) = 1)
    (co0x0 : cell m (fp + 18) = 4 * cell m (fp + 2))
    (co0x1 : cell m (fp + 19) = cell m (fp + 7) + cell m (fp + 18))
    (co0x2 : cell m (cell m (fp + 19)) = cell m (fp + 20))
    (_ : In m (cell m (fp + 19)))
    (co0x3 : cell m (cell m (fp + 19) + 1) = cell m (fp + 21))
    (_ : In m (cell m (fp + 19) + 1))
    (co0x4 : cell m (cell m (fp + 19) + 2) = cell m (fp + 22))
    (_ : In m (cell m (fp + 19) + 2))
    (co0x5 : cell m (cell m (fp + 19) + 3) = cell m (fp + 23))
    (_ : In m (cell m (fp + 19) + 3))
    (co0x6 : cell m (fp + 2) = cell m (fp + 25))
    (_ : cell m (fp + 27) = cell m (fp + 25) * cell m (fp + 26))
    (_ : 1 = cell m (fp + 28) + cell m (fp + 27))
    (_ : 0 = cell m (fp + 28) * cell m (fp + 25))
    (co0j : Met permute m heights cut sh K fp)
    (co1x0 : cell m (fp + 30) = cell m (fp + 8) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 30)) = cell m (fp + 29))
    (_ : In m (cell m (fp + 30)))
    (_ : cell m (fp + 32) = 2 * cell m (fp + 29))
    (co1i : ℕ)
    (_ : co1i < 33)
    (_ : cell m (fp + 29) = natToF co1i)
    (_ : cell m (fp + 31) = natToF (2 ^ co1i))
    (co2x0 : cell m (cell m (fp + 30)) = cell m (fp + 34))
    (_ : In m (cell m (fp + 30)))
    (co2x1 : cell m (fp + 35) = cell m (fp + 12) + cell m (fp + 2))
    (co2x2 : cell m (cell m (fp + 35)) = cell m (fp + 36))
    (_ : In m (cell m (fp + 35)))
    (co2x3 : cell m (fp + 37) = cell m (fp + 13) + cell m (fp + 2))
    (co2x4 : cell m (cell m (fp + 37)) = cell m (fp + 38))
    (_ : In m (cell m (fp + 37)))
    (co2x5 : cell m (fp + 39) = cell m (fp + 11) + cell m (fp + 2))
    (co2x6 : cell m (cell m (fp + 39) + 1) = cell m (fp + 40))
    (_ : In m (cell m (fp + 39) + 1))
    (co2x7 : cell m (fp + 41) = cell m (fp + 9) + cell m (fp + 2))
    (co2x8 : cell m (cell m (fp + 41)) = cell m (fp + 42))
    (_ : In m (cell m (fp + 41)))
    (co2x11 : cell m (cell m (fp + 46) + 2) = cell m (fp + 20))
    (_ : In m (cell m (fp + 46) + 2))
    (co3x0 : cell m (cell m (fp + 46) + 3) = cell m (fp + 21))
    (_ : In m (cell m (fp + 46) + 3))
    (_ : cell m (cell m (fp + 46) + 4) = cell m (fp + 34))
    (_ : In m (cell m (fp + 46) + 4))
    (_ : cell m (cell m (fp + 46) + 5) = cell m (fp + 31))
    (_ : In m (cell m (fp + 46) + 5))
    (co3x3 : cell m (cell m (fp + 46) + 6) = cell m (fp + 24))
    (_ : In m (cell m (fp + 46) + 6))
    (_ : cell m (cell m (fp + 46) + 7) = cell m (fp + 36))
    (_ : In m (cell m (fp + 46) + 7))
    (co3x5 : cell m (cell m (fp + 46) + 8) = cell m (fp + 23))
    (_ : In m (cell m (fp + 46) + 8))
    (co3x6 : cell m (cell m (fp + 46) + 9) = cell m (fp + 22))
    (_ : In m (cell m (fp + 46) + 9))
    (_ : cell m (cell m (fp + 46) + 10) = cell m (fp + 38))
    (_ : In m (cell m (fp + 46) + 10))
    (_ : cell m (cell m (fp + 46) + 11) = cell m (fp + 40))
    (_ : In m (cell m (fp + 46) + 11))
    (_ : cell m (cell m (fp + 46) + 12) = cell m (fp + 42))
    (_ : In m (cell m (fp + 46) + 12))
    (co3p : WhirRound.Asks m ((cell m (fp + 42)).val) ((cell m (fp + 40)).val) ((cell m (fp + 38)).val) ((cell m (fp + 34)).val) ((cell m (fp + 36)).val) (cell m (fp + 46)))
    (co3k : WhirRound.Spec permute m heights ((cell m (fp + 42)).val) ((cell m (fp + 40)).val) ((cell m (fp + 36)).val) (cell m (fp + 46)))
    (co4x0 : cell m (cell m (fp + 46) + 13) = cell m (fp + 43))
    (_ : In m (cell m (fp + 46) + 13))
    (co4x1 : cell m (cell m (fp + 46) + 14) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46) + 14))
    (co4x2 : cell m (cell m (fp + 46) + 15) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 15))
    (co4x3 : cell m (cell m (fp + 46) + 16) = cell m (fp + 44))
    (_ : In m (cell m (fp + 46) + 16))
    (co4x4 : cell m (cell m (fp + 46) + 17) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 17))
    (co4x5 : cell m (cell m (fp + 46) + 18) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 18))
    (co4x6 : cell m (cell m (fp + 46) + 19) = cell m (fp + 45))
    (_ : In m (cell m (fp + 46) + 19))
    (co4x7 : cell m (fp + 51) = cell m (fp + 4) + cell m (fp + 2))
    (co4x8 : cell m (cell m (fp + 51)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 51)))
    (co4x9 : cell m (fp + 52) = cell m (fp + 5) + cell m (fp + 2))
    (co4x10 : cell m (cell m (fp + 52)) = cell m (fp + 48))
    (_ : In m (cell m (fp + 52)))
    (co4x11 : cell m (fp + 53) = cell m (fp + 6) + cell m (fp + 2))
    (co5x0 : cell m (cell m (fp + 53)) = cell m (fp + 49))
    (_ : In m (cell m (fp + 53)))
    (co5x1 : cell m (fp + 54) = cell m (fp + 3) + cell m (fp + 2))
    (co5x2 : cell m (cell m (fp + 54)) = cell m (fp + 50))
    (_ : In m (cell m (fp + 54)))
    (_ : cell m (fp + 57) = cell m (fp + 25) * cell m (fp + 56))
    (_ : 1 = cell m (fp + 58) + cell m (fp + 57))
    (_ : 0 = cell m (fp + 58) * cell m (fp + 25))
    (co5j : Met1 permute m heights cut sh K fp)
    (co6x0 : cell m (cell m (fp + 19) + 4) = cell m (fp + 43))
    (_ : In m (cell m (fp + 19) + 4))
    (co6x1 : cell m (cell m (fp + 19) + 5) = cell m (fp + 44))
    (_ : In m (cell m (fp + 19) + 5))
    (co6x2 : cell m (cell m (fp + 19) + 6) = cell m (fp + 45))
    (_ : In m (cell m (fp + 19) + 6))
    (co6x3 : cell m (cell m (fp + 19) + 7) = cell m (fp + 55))
    (_ : In m (cell m (fp + 19) + 7))
    (co6x4 : cell m (fp + 59) = cell m (fp + 2) + 1)
    (co6x7 : cell m (cell m (fp + K) + 2) = cell m (fp + 59))
    (_ : In m (cell m (fp + K) + 2))
    (co6x8 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (co6x9 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (co6x10 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (co6x11 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (co7x0 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7))
    (co7x1 : cell m (cell m (fp + K) + 8) = cell m (fp + 8))
    (_ : In m (cell m (fp + K) + 8))
    (co7x2 : cell m (cell m (fp + K) + 9) = cell m (fp + 9))
    (_ : In m (cell m (fp + K) + 9))
    (co7x3 : cell m (cell m (fp + K) + 10) = cell m (fp + 10))
    (_ : In m (cell m (fp + K) + 10))
    (co7x4 : cell m (cell m (fp + K) + 11) = cell m (fp + 11))
    (_ : In m (cell m (fp + K) + 11))
    (co7x5 : cell m (cell m (fp + K) + 12) = cell m (fp + 12))
    (_ : In m (cell m (fp + K) + 12))
    (co7x6 : cell m (cell m (fp + K) + 13) = cell m (fp + 13))
    (_ : In m (cell m (fp + K) + 13)) :
    Body permute m heights cut sh K fp ∧ Inv permute m heights cut sh K (cell m (fp + K)) := by
  obtain ⟨r, lt, h2, h10, hf, hfb, ho, hq, hqb⟩ := turn permute m heights cut sh K inv c0x0 c0x1 co
  have lf : r < sh.folds.length := lt_of_lt_of_le lt ok.folds.1
  have lfb : r < sh.foldBits.length := lt_trans lt ok.foldBits.1
  have lo : r + 1 < sh.oods.length := lt_of_le_of_lt lt ok.oods.1
  have lq : r < sh.queries.length := lt_trans lt ok.queries.1
  have lqb : r < sh.queryBits.length := lt_trans lt ok.queryBits.1
  have e42 := Listed.at hfb lfb h2 co2x7 co2x8
  have e40 := Listed.at ho lo (i := natToF (r + 1)) rfl
    (by rw [co2x5, h2, add_assoc]; exact congrArg _ (natToF_add r 1).symm) co2x6
  have e38 := Listed.at hqb lqb h2 co2x3 co2x4
  have e36 := Listed.at hq lq h2 co2x1 co2x2
  have e34 := Listed.at hf lf h2 co1x0 co2x0
  have bf := ok.folds.2 _ (List.getElem_mem lf)
  have bfb := ok.foldBits.2 _ (List.getElem_mem lfb)
  have bo := ok.oods.2 _ (List.getElem_mem lo)
  have bq := ok.queries.2 _ (List.getElem_mem lq)
  have bqb := ok.queryBits.2 _ (List.getElem_mem lqb)
  rw [← List.getD_eq_getElem _ 0 lf] at bf
  rw [← List.getD_eq_getElem _ 0 lfb] at bfb
  rw [← List.getD_eq_getElem _ 0 lo] at bo
  rw [← List.getD_eq_getElem _ 0 lq] at bq
  rw [← List.getD_eq_getElem _ 0 lqb] at bqb
  rw [e42, e40, e38, e34, e36, val_natToF (by unfold P; omega), val_natToF (by unfold P; omega),
    val_natToF (by unfold P; omega), val_natToF (by unfold P; omega),
    val_natToF (by unfold P; omega)] at co3p
  rw [e42, e40, e36, val_natToF (by unfold P; omega), val_natToF (by unfold P; omega),
    val_natToF (by unfold P; omega)] at co3k
  have rP : r < P := by
    have := ok.rounds
    unfold P
    omega
  have hr0 : cell m (fp + 25) = 0 ↔ r = 0 := by
    rw [← co0x6, h2]
    exact ⟨fun h => natToF_inj rP (by decide) h, fun h => by rw [h]; rfl⟩
  have h24 : cell m (fp + 24) = if r = 0 then 1 else 0 := by
    rcases co0j with ⟨z, e⟩ | ⟨nz, e⟩
    · simp only [hr0.1 z, ↓reduceIte]
      exact e
    · simp only [show ¬r = 0 from fun h => nz (hr0.2 h), ↓reduceIte]
      exact e
  have h23 : cell m (fp + 23) = cell m (fp + 55) + if r = 0 then cut else 1 := by
    rcases co5j with ⟨z, e⟩ | ⟨nz, e⟩
    · simp only [hr0.1 z, ↓reduceIte]
      exact e
    · simp only [show ¬r = 0 from fun h => nz (hr0.2 h), ↓reduceIte]
      exact e
  have e19 : cell m (fp + 19) = cell m (fp + 7) + 4 * natToF r := by rw [co0x1, co0x0, h2]
  rw [e19] at co0x2 co0x3 co0x4 co0x5 co6x0 co6x1 co6x2 co6x3
  rw [co4x7, h2] at co4x8
  rw [co4x9, h2] at co4x10
  rw [co4x11, h2] at co5x0
  rw [co5x1, h2] at co5x2
  refine ⟨⟨⟨r, lt, h2, _, co3p, co3k, co2x11.trans co0x2.symm, co3x0.trans co0x3.symm,
    co3x6.trans co0x4.symm, co3x5.trans co0x5.symm, co3x3.trans h24, co6x0.trans co4x0.symm,
    co6x1.trans co4x3.symm, co6x2.trans co4x6.symm, ?_, co4x8.trans co4x1.symm,
    co4x10.trans co4x2.symm, co5x0.trans co4x4.symm, co5x2.trans co4x5.symm⟩,
    co6x7.trans co6x4, fun c hc => ?_⟩, r + 1, lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [co0x5, co6x3]
    exact h23
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [co6x7, co6x4, h2, natToF_succ]
  · rw [co7x3]
    exact h10
  · rw [co7x1]
    exact hf
  · rw [co7x2]
    exact hfb
  · rw [co7x4]
    exact ho
  · rw [co7x5]
    exact hq
  · rw [co7x6]
    exact hqb

theorem spec
    (_ : m.size ≤ 2 ^ 26) (_ : Ones m) (_ : ef m 32 = 1) (_ : Shape) (ok : sh.Ok)
    (inv : Inv permute m heights cut sh K fp)
    (h : ∃ k, (∀ j < k, Body permute m heights cut sh K ((fun fp => cell m (fp + K))^[j] fp))
      ∧ Exit permute m heights cut sh K ((fun fp => cell m (fp + K))^[k] fp)) :
    Spec permute m heights cut sh K fp := by
  obtain ⟨k, fr, h0, nx, hb, he⟩ := frames h
  subst h0
  have nx : ∀ j, cell m (fr j + K) = fr (j + 1) := nx
  have he : cell m (fr k + 2) = cell m (fr k + 10) := he
  obtain ⟨r0, le0, h2, h10, -⟩ := inv
  have hP := ok.rounds
  have hc : ∀ c ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List F),
      ∀ j ≤ k, cell m (fr j + c) = cell m (fr 0 + c) := fun c hc =>
    iter_const (f := fun j => cell m (fr j + c)) fun j hj => by
      show cell m (fr (j + 1) + c) = cell m (fr j + c)
      rw [← nx]
      exact (hb j hj).2.2 c hc
  have cnt : ∀ j, j ≤ k → cell m (fr j + 2) = natToF (r0 + j) ∧ r0 + j ≤ sh.rounds := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨h2, le0⟩
    | succ j ih =>
      intro hj
      obtain ⟨e, -⟩ := ih (by omega)
      obtain ⟨⟨r, lt, er, -⟩, e1, -⟩ := hb j (by omega)
      have : r = r0 + j :=
        natToF_inj (by unfold P; omega) (by unfold P; omega) (er.symm.trans e)
      refine ⟨?_, by omega⟩
      rw [← nx, e1, e, natToF_succ]
      rfl
  have ek : r0 + k = sh.rounds := by
    have e := (cnt k le_rfl).1
    rw [he, hc 10 (by decide) k le_rfl, h10] at e
    exact (natToF_inj (by unfold P; omega) (by have := (cnt k le_rfl).2; unfold P; omega) e).symm
  refine ⟨r0, le0, h2, fun r hr0 hr => ?_⟩
  obtain ⟨⟨r', lt', er', ra⟩, -⟩ := hb (r - r0) (by omega)
  have e' : r' = r := natToF_inj (by unfold P; omega) (by unfold P; omega)
    (er'.symm.trans ((cnt (r - r0) (by omega)).1.trans (by rw [Nat.add_sub_cancel' hr0])))
  rw [e', hc 3 (by decide) _ (by omega), hc 4 (by decide) _ (by omega),
    hc 5 (by decide) _ (by omega), hc 6 (by decide) _ (by omega),
    hc 7 (by decide) _ (by omega)] at ra
  exact ra

end WhirRounds

end ZkGuest
