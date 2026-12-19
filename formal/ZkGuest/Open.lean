module

public import ZkGuest.Whir
public import ZkGuest.Count
public import ZkGuest.Final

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

/-- **An opening's parameters**: the count of variables and of rounds, and by round the count
of variables folded, the count of queries and the bits of their proof of work, the count of
points out of the domain and the bits of the folding's proof of work. -/
structure Shape where
  vars : ℕ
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
  vars : sh.vars ≤ 32 ∧ ∀ r ≤ sh.rounds, (sh.folds.take r).sum < sh.vars

/-- The count of variables left before a round. -/
def Shape.left (sh : Shape) (r : ℕ) : ℕ := sh.vars - (sh.folds.take r).sum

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

/-- Follow the compiled loop links, then enter the round's call frame. -/
def roundFrame (m : Memory) (link fp : F) (r : ℕ) : F :=
  cell m (((fun base => cell m (base + link))^[r] fp) + 46)

def roundLink : F := 60

/-- **Round `r`**: `whir_round`, on a frame `g`, of the round's parameters; from the state, the
root, the claimed sum and the size of the domain the array has for the round, the first round
told apart; what it leaves is in the arrays, the size of the domain cut. -/
def RoundAt (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F))
    (cut : F) (sh : Shape)
    (combs rands points stirs carry : F) (r : ℕ) (g : F) : Prop :=
  WhirRound.Asks m (sh.foldBits.getD r 0) (sh.oods.getD (r + 1) 0) (sh.queryBits.getD r 0)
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
        (cell m (fp + 6)) (cell m (fp + 7)) r (cell m (fp + 46)))
    ∧ cell m (cell m (fp + K) + 2) = cell m (fp + 2) + 1
    ∧ ∀ c ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List F),
      cell m (cell m (fp + K) + c) = cell m (fp + c)

/-- **What the loop leaves**: the rounds from the frame's on. -/
def Spec (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F))
    (cut : F) (sh : Shape)
    (K : F) (fp : F) : Prop :=
  ∃ r0, r0 ≤ sh.rounds ∧ cell m (fp + 2) = natToF r0 ∧ ∀ r, r0 ≤ r → r < sh.rounds →
    RoundAt permute m heights cut sh (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5))
      (cell m (fp + 6)) (cell m (fp + 7)) r (roundFrame m K fp (r - r0))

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
  refine ⟨⟨⟨r, lt, h2, co3p, co3k, co2x11.trans co0x2.symm, co3x0.trans co0x3.symm,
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
  have addr (j : ℕ) : (fun base => cell m (base + K))^[j] (fr 0) = fr j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; exact nx j
  rw [roundFrame, addr]
  exact ra

end WhirRounds

namespace Fill

/-! ## The counts of variables folded, after the first

A loop's frame has the round at 2, the list at 3 and the count of rounds and one at 5; the next
turn's is at `K`. -/

def Exit (m : Memory) (_ : F) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 5)

/-- **A turn**: the list has `v` at the round. -/
def Body (m : Memory) (v : F) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5] (fun fp => cell m (cell m (fp + 3) + cell m (fp + 2)) = v) fp

/-- **What the loop leaves**: the list has `v` from the frame's round on. -/
def Spec (m : Memory) (v : F) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 5) = cell m (fp + 2) + natToF k
    ∧ ∀ j < k, cell m (cell m (fp + 3) + (cell m (fp + 2) + natToF j)) = v

variable (v K : F) {fp : F}

theorem exit_z
    (c0x0 : cell m (fp + 2) = cell m (fp + 6) + cell m (fp + 5))
    (c0x1 : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (c0x2 : 1 = cell m (fp + 9) + cell m (fp + 8))
    (c0x3 : 0 = cell m (fp + 9) * cell m (fp + 6))
    (cz : cell m (fp + 8) = 0) : Exit m v K fp :=
  eq_of_test c0x0 c0x1 c0x2 c0x3 cz

theorem body_o
    (_ : cell m (fp + 2) = cell m (fp + 6) + cell m (fp + 5))
    (_ : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (_ : 1 = cell m (fp + 9) + cell m (fp + 8))
    (_ : 0 = cell m (fp + 9) * cell m (fp + 6))
    (_ : cell m (fp + 8) = 1)
    (e : cell m (fp + 10) = cell m (fp + 3) + cell m (fp + 2))
    (w : cell m (cell m (fp + 10)) = v)
    (_ : In m (cell m (fp + 10)))
    (i1 : cell m (fp + 11) = cell m (fp + 2) + 1)
    (n2 : cell m (cell m (fp + K) + 2) = cell m (fp + 11))
    (_ : In m (cell m (fp + K) + 2))
    (n3 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (n4 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (n5 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5)) : Body m v K fp := by
  rw [e] at w
  refine ⟨w, n2.trans i1, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m v K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m v K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m v K fp :=
  counts_spec (n := 5) (R := fun i => cell m (cell m (fp + 3) + i) = v) (by decide)
    (fun g hc t => by rw [← hc 3 (by decide)]; exact t) h

end Fill

namespace Finals

/-! ## The final polynomial at the last queries

A loop's frame has the query at 2, the final polynomial's coefficients at 3, the folds at 4,
the queries' points at 5, the count of the polynomial's variables at 6 and the count of queries
at 9; the next turn's is at `K`. -/

/-- The count of variables is one the table has: the caller's to show. -/
def Inv (m : Memory) (lo hi : ℕ) (_ : F) (fp : F) : Prop :=
  ∃ k, lo ≤ k ∧ k < hi ∧ cell m (fp + 6) = natToF k

def Exit (m : Memory) (_ _ : ℕ) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 9)

/-- **A query**: its fold is the final polynomial's value at its point. -/
def Query (m : Memory) (lo hi : ℕ) (fp i : F) : Prop :=
  ∃ nf r, lo ≤ nf ∧ nf < hi ∧ cell m (fp + 6) = natToF nf
    ∧ UniEval m nf (cell m (fp + 3)) (cell m (cell m (fp + 5) + i)) r
    ∧ ef m (cell m (fp + 4) + 5 * i) = ef m r

def Body (m : Memory) (lo hi : ℕ) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6, 7, 8, 9] (fun fp => Query m lo hi fp (cell m (fp + 2))) fp

/-- **What the loop leaves**: the queries from the frame's on. -/
def Spec (m : Memory) (lo hi : ℕ) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 9) = cell m (fp + 2) + natToF k ∧ ∀ j < k, Query m lo hi fp (cell m (fp + 2) + natToF j)

variable (lo hi : ℕ) (K : F) {fp : F}

theorem exit_z
    (_ : ef m 32 = 1)
    (_ : Inv m lo hi K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (c0x1 : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (c0x2 : 1 = cell m (fp + 13) + cell m (fp + 12))
    (c0x3 : 0 = cell m (fp + 13) * cell m (fp + 10))
    (cz : cell m (fp + 12) = 0) : Exit m lo hi K fp :=
  eq_of_test c0x0 c0x1 c0x2 c0x3 cz

/-- The count of the final polynomial's variables is one the table has. -/
theorem index
    (_ : ef m 32 = 1)
    (inv : Inv m lo hi K fp)
    (_ : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (_ : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (_ : 1 = cell m (fp + 13) + cell m (fp + 12))
    (_ : 0 = cell m (fp + 13) * cell m (fp + 10))
    (_ : cell m (fp + 12) = 1)
    (_ : cell m (fp + 14) = cell m (fp + 5) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 14)) = cell m (fp + 15))
    (_ : In m (cell m (fp + 14)))
    (_ : cell m (fp + 18) = 5 * cell m (fp + 6)) :
    ∃ k, lo ≤ k ∧ k < hi ∧ cell m (fp + 6) = natToF k := inv

theorem body_o
    (h32 : ef m 32 = 1)
    (_ : Inv m lo hi K fp)
    (_ : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (_ : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (_ : 1 = cell m (fp + 13) + cell m (fp + 12))
    (_ : 0 = cell m (fp + 13) * cell m (fp + 10))
    (_ : cell m (fp + 12) = 1)
    (e14 : cell m (fp + 14) = cell m (fp + 5) + cell m (fp + 2))
    (e15 : cell m (cell m (fp + 14)) = cell m (fp + 15))
    (_ : In m (cell m (fp + 14)))
    (_ : cell m (fp + 18) = 5 * cell m (fp + 6))
    (i : ℕ)
    (ilo : lo ≤ i)
    (ihi : i < hi)
    (ia : cell m (fp + 6) = natToF i)
    (t : UniEval m i (cell m (fp + 3)) (cell m (fp + 15)) (cell m (fp + 16)))
    (e21 : cell m (fp + 21) = 5 * cell m (fp + 2))
    (e20 : cell m (fp + 20) = cell m (fp + 4) + cell m (fp + 21))
    (cp : ef m (cell m (fp + 20)) = ef m (cell m (fp + 16)) * ef m 32)
    (e22 : cell m (fp + 22) = cell m (fp + 2) + 1)
    (n2 : cell m (cell m (fp + K) + 2) = cell m (fp + 22))
    (_ : In m (cell m (fp + K) + 2))
    (n3 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (n4 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (n5 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (n6 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (n7 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7))
    (n8 : cell m (cell m (fp + K) + 8) = cell m (fp + 8))
    (_ : In m (cell m (fp + K) + 8))
    (n9 : cell m (cell m (fp + K) + 9) = cell m (fp + 9))
    (_ : In m (cell m (fp + K) + 9)) :
    Body m lo hi K fp ∧ Inv m lo hi K (cell m (fp + K)) := by
  rw [h32, mul_one, e20, e21] at cp
  rw [← e15, e14] at t
  refine ⟨⟨⟨i, _, ilo, ihi, ia, t, cp⟩, n2.trans e22, fun c hc => ?_⟩, i, ilo, ihi, n6.trans ia⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m lo hi K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m lo hi K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m lo hi K fp :=
  counts_spec (n := 9) (R := Query m lo hi fp) (by decide)
    (fun g hc t => by
      obtain ⟨nf, r, small, large, h6, hu, he⟩ := t
      rw [hc 6 (by decide)] at h6
      rw [hc 3 (by decide), hc 5 (by decide)] at hu
      rw [hc 4 (by decide)] at he
      exact ⟨nf, r, small, large, h6, hu, he⟩) h

end Finals

/-! ## The folds' challenges, one round's after another's

`whir_open` lays the challenges of each round's sumcheck in one row, the point the opening is
at: three loops of copies. -/

namespace Copy

/-! A loop's frame has the challenge at 2, the rounds' rows at 3, the round at 5, where the
challenges go at 6 and their count at 7; the next turn's is at `K`. -/

def Exit (m : Memory) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 7)

/-- A challenge of the round's, where the frame says. -/
def At (m : Memory) (fp i : F) : Prop :=
  ef m (cell m (fp + 6) + 5 * i) = ef m (cell m (cell m (fp + 3) + cell m (fp + 5)) + 5 * i)

def Body (m : Memory) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6, 7] (fun fp => At m fp (cell m (fp + 2))) fp

def Spec (m : Memory) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 7) = cell m (fp + 2) + natToF k ∧ ∀ j < k, At m fp (cell m (fp + 2) + natToF j)

variable (K : F) {fp : F}

theorem exit_z
    (_ : ef m 32 = 1)
    (c0x0 : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 7))
    (c0x1 : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (c0x2 : 1 = cell m (fp + 11) + cell m (fp + 10))
    (c0x3 : 0 = cell m (fp + 11) * cell m (fp + 8))
    (cz : cell m (fp + 10) = 0) :
    Exit m K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

theorem body_o
    (h32 : ef m 32 = 1)
    (_ : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 7))
    (_ : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (_ : 1 = cell m (fp + 11) + cell m (fp + 10))
    (_ : 0 = cell m (fp + 11) * cell m (fp + 8))
    (_ : cell m (fp + 10) = 1)
    (co0x0 : cell m (fp + 13) = cell m (fp + 3) + cell m (fp + 5))
    (co0x1 : cell m (cell m (fp + 13)) = cell m (fp + 14))
    (_ : In m (cell m (fp + 13)))
    (co0x2 : cell m (fp + 15) = 5 * cell m (fp + 2))
    (co0x3 : cell m (fp + 12) = cell m (fp + 14) + cell m (fp + 15))
    (co0x4 : cell m (fp + 16) = cell m (fp + 6) + cell m (fp + 15))
    (co0x5 : ef m (cell m (fp + 16)) = ef m (cell m (fp + 12)) * ef m 32)
    (co0x6 : cell m (fp + 17) = cell m (fp + 2) + 1)
    (co0x9 : cell m (cell m (fp + K) + 2) = cell m (fp + 17))
    (_ : In m (cell m (fp + K) + 2))
    (co0x10 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (co0x11 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (co1x0 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (co1x1 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (co1x2 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7)) :
    Body m K fp := by
  rw [h32, mul_one, co0x4, co0x3, co0x2, ← co0x1, co0x0] at co0x5
  refine ⟨co0x5, co0x9.trans co0x6, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m K fp :=
  counts_spec (n := 7) (R := At m fp) (by decide)
    (fun g hc t => by
      unfold At at t ⊢
      rwa [hc 6 (by decide), hc 3 (by decide), hc 5 (by decide)] at t) h

end Copy

namespace Concat

/-! A loop's frame has the round at 2, the rounds' rows at 3, the counts of variables folded at
4, where each round's challenges go at 6 and the count of rounds and one at 7; the next turn's is
at `K`. -/

def Exit (m : Memory) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 7)

/-- **A round's challenges**: as many as it folds variables, copied to where the round's go;
the next round's go after them. -/
def Part (m : Memory) (rows folds starts i : F) : Prop :=
  (∃ k, cell m (folds + i) = natToF k ∧ ∀ j < k,
      ef m (cell m (starts + i) + 5 * natToF j) = ef m (cell m (rows + i) + 5 * natToF j))
    ∧ cell m (starts + i + 1) = cell m (starts + i) + 5 * cell m (folds + i)

def Body (m : Memory) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6, 7] (fun fp => Part m (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 6)) (cell m (fp + 2))) fp

def Spec (m : Memory) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 7) = cell m (fp + 2) + natToF k
    ∧ ∀ j < k, Part m (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 6)) (cell m (fp + 2) + natToF j)

variable (K : F) {fp : F}

theorem exit_z
    (_ : ef m 32 = 1)
    (c0x0 : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 7))
    (c0x1 : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (c0x2 : 1 = cell m (fp + 11) + cell m (fp + 10))
    (c0x3 : 0 = cell m (fp + 11) * cell m (fp + 8))
    (cz : cell m (fp + 10) = 0) :
    Exit m K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

theorem body_o {K' : F}
    (_ : ef m 32 = 1)
    (_ : cell m (fp + 2) = cell m (fp + 8) + cell m (fp + 7))
    (_ : cell m (fp + 10) = cell m (fp + 8) * cell m (fp + 9))
    (_ : 1 = cell m (fp + 11) + cell m (fp + 10))
    (_ : 0 = cell m (fp + 11) * cell m (fp + 8))
    (_ : cell m (fp + 10) = 1)
    (co0x0 : cell m (fp + 12) = cell m (fp + 6) + cell m (fp + 2))
    (co0x1 : cell m (cell m (fp + 12)) = cell m (fp + 13))
    (_ : In m (cell m (fp + 12)))
    (co0x2 : cell m (fp + 14) = cell m (fp + 4) + cell m (fp + 2))
    (co0x3 : cell m (cell m (fp + 14)) = cell m (fp + 15))
    (_ : In m (cell m (fp + 14)))
    (co0x6 : cell m (cell m (fp + 16) + 2) = 0)
    (_ : In m (cell m (fp + 16) + 2))
    (co0x7 : cell m (cell m (fp + 16) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : cell m (cell m (fp + 16) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + 16) + 4))
    (co0x9 : cell m (cell m (fp + 16) + 5) = cell m (fp + 2))
    (_ : In m (cell m (fp + 16) + 5))
    (co0x10 : cell m (cell m (fp + 16) + 6) = cell m (fp + 13))
    (_ : In m (cell m (fp + 16) + 6))
    (co0x11 : cell m (cell m (fp + 16) + 7) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 7))
    (co1k : Copy.Spec m K' (cell m (fp + 16)))
    (co2x0 : cell m (fp + 17) = 5 * cell m (fp + 15))
    (co2x1 : cell m (fp + 18) = cell m (fp + 13) + cell m (fp + 17))
    (co2x2 : cell m (cell m (fp + 12) + 1) = cell m (fp + 18))
    (_ : In m (cell m (fp + 12) + 1))
    (co2x3 : cell m (fp + 19) = cell m (fp + 2) + 1)
    (co2x6 : cell m (cell m (fp + K) + 2) = cell m (fp + 19))
    (_ : In m (cell m (fp + K) + 2))
    (co2x7 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (co2x8 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (co2x9 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (co2x10 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (co2x11 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7)) :
    Body m K fp := by
  have e13 : cell m (fp + 13) = cell m (cell m (fp + 6) + cell m (fp + 2)) := by rw [← co0x1, co0x0]
  have e15 : cell m (fp + 15) = cell m (cell m (fp + 4) + cell m (fp + 2)) := by rw [← co0x3, co0x2]
  have nx := co2x2
  rw [co2x1, co2x0, e13, e15, co0x0] at nx
  obtain ⟨k, hk, hc⟩ := co1k
  simp only [Copy.At, co0x6, co0x7, co0x9, co0x10, co0x11, zero_add, e13, e15] at hk hc
  refine ⟨⟨⟨k, hk, hc⟩, nx⟩, co2x6.trans co2x3, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m K fp :=
  counts_spec (n := 7) (R := Part m (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 6))) (by decide)
    (fun g hc t => by rwa [hc 3 (by decide), hc 4 (by decide), hc 6 (by decide)] at t) h

end Concat

namespace Last

/-! A loop's frame has the challenge at 2, the rounds' rows at 3, the count of the final
polynomial's variables at 4, the count of rounds at 5 and where the challenges go at 6; the next
turn's is at `K`. -/

def Exit (m : Memory) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 4)

/-- A challenge of the last sumcheck's, where the frame says. -/
def At (m : Memory) (fp i : F) : Prop :=
  ef m (cell m (fp + 6) + 5 * i) = ef m (cell m (cell m (fp + 3) + cell m (fp + 5) + 1) + 5 * i)

def Body (m : Memory) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6] (fun fp => At m fp (cell m (fp + 2))) fp

def Spec (m : Memory) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 4) = cell m (fp + 2) + natToF k ∧ ∀ j < k, At m fp (cell m (fp + 2) + natToF j)

variable (K : F) {fp : F}

theorem exit_z
    (_ : ef m 32 = 1)
    (c0x0 : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 4))
    (c0x1 : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (c0x2 : 1 = cell m (fp + 10) + cell m (fp + 9))
    (c0x3 : 0 = cell m (fp + 10) * cell m (fp + 7))
    (cz : cell m (fp + 9) = 0) :
    Exit m K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

theorem body_o
    (h32 : ef m 32 = 1)
    (_ : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 4))
    (_ : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (_ : 1 = cell m (fp + 10) + cell m (fp + 9))
    (_ : 0 = cell m (fp + 10) * cell m (fp + 7))
    (_ : cell m (fp + 9) = 1)
    (co0x0 : cell m (fp + 12) = cell m (fp + 3) + cell m (fp + 5))
    (co0x1 : cell m (cell m (fp + 12) + 1) = cell m (fp + 13))
    (_ : In m (cell m (fp + 12) + 1))
    (co0x2 : cell m (fp + 14) = 5 * cell m (fp + 2))
    (co0x3 : cell m (fp + 11) = cell m (fp + 13) + cell m (fp + 14))
    (co0x4 : cell m (fp + 15) = cell m (fp + 6) + cell m (fp + 14))
    (co0x5 : ef m (cell m (fp + 15)) = ef m (cell m (fp + 11)) * ef m 32)
    (co0x6 : cell m (fp + 16) = cell m (fp + 2) + 1)
    (co0x9 : cell m (cell m (fp + K) + 2) = cell m (fp + 16))
    (_ : In m (cell m (fp + K) + 2))
    (co0x10 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (co0x11 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (co1x0 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (co1x1 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6)) :
    Body m K fp := by
  rw [h32, mul_one, co0x4, co0x3, co0x2, ← co0x1, co0x0] at co0x5
  refine ⟨co0x5, co0x9.trans co0x6, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m K fp :=
  counts_spec (n := 4) (R := At m fp) (by decide)
    (fun g hc t => by
      unfold At at t ⊢
      rwa [hc 6 (by decide), hc 3 (by decide), hc 5 (by decide)] at t) h

end Last

/-- **A point's weight**: at `res`, `eq` of the `nv` coordinates at `point` and the squares, one
after another, of the extension element at `alpha`. -/
def Weight (m : Memory) (nv alpha point res : F) : Prop :=
  ∃ n sq, nv = natToF n ∧ n < 33 ∧ SquaresE m n alpha sq ∧ ef m res = eqProd m false sq point n

namespace Oods

/-! ## The weights of the commitment's points out of the domain

A loop's frame has the point's index at 2, where the weights go at 3, the opening's point at 4,
the count of variables at 5, the points at 7 and their count at 8; the next turn's is at `K`. -/

/-- The count of variables is one the tables have: the caller's to show. -/
def Inv (m : Memory) (_ : F) (fp : F) : Prop := ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (fp + 5) = natToF k

def Exit (m : Memory) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 8)

def Body (m : Memory) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6, 7, 8] (fun fp => Weight m (cell m (fp + 5))
    (cell m (fp + 7) + 5 * cell m (fp + 2)) (cell m (fp + 4)) (cell m (fp + 3) + 5 * cell m (fp + 2))) fp

def Spec (m : Memory) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 8) = cell m (fp + 2) + natToF k ∧ ∀ j < k, Weight m (cell m (fp + 5))
    (cell m (fp + 7) + 5 * (cell m (fp + 2) + natToF j)) (cell m (fp + 4)) (cell m (fp + 3) + 5 * (cell m (fp + 2) + natToF j))

variable (K : F) {fp : F}

theorem exit_z
    (_ : ef m 32 = 1)
    (_ : Inv m K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 9) + cell m (fp + 8))
    (c0x1 : cell m (fp + 11) = cell m (fp + 9) * cell m (fp + 10))
    (c0x2 : 1 = cell m (fp + 12) + cell m (fp + 11))
    (c0x3 : 0 = cell m (fp + 12) * cell m (fp + 9))
    (cz : cell m (fp + 11) = 0) :
    Exit m K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

/-- The count of variables is one `expand_from_univariate_ext` has a function for. -/
theorem asks
    (_ : ef m 32 = 1)
    (inv : Inv m K fp)
    (_ : cell m (fp + 2) = cell m (fp + 9) + cell m (fp + 8))
    (_ : cell m (fp + 11) = cell m (fp + 9) * cell m (fp + 10))
    (_ : 1 = cell m (fp + 12) + cell m (fp + 11))
    (_ : 0 = cell m (fp + 12) * cell m (fp + 9))
    (_ : cell m (fp + 11) = 1)
    (_ : cell m (fp + 13) = 5 * cell m (fp + 2))
    (_ : cell m (fp + 14) = cell m (fp + 7) + cell m (fp + 13))
    (_ : cell m (cell m (fp + 15) + 2) = cell m (fp + 14))
    (_ : In m (cell m (fp + 15) + 2))
    (co0x5 : cell m (cell m (fp + 15) + 3) = cell m (fp + 5))
    (_ : In m (cell m (fp + 15) + 3)) :
    1 ≤ (cell m (fp + 5)).val ∧ (cell m (fp + 5)).val < 33
      ∧ cell m (cell m (fp + 15) + 3) = natToF (cell m (fp + 5)).val := by
  obtain ⟨k, hlo, hhi, hk⟩ := inv
  rw [co0x5, hk, val_natToF (by unfold P; omega)]
  exact ⟨hlo, hhi, rfl⟩

/-- The count of variables is one the table of `eq` has. -/
theorem index
    (_ : ef m 32 = 1)
    (inv : Inv m K fp)
    (_ : cell m (fp + 2) = cell m (fp + 9) + cell m (fp + 8))
    (_ : cell m (fp + 11) = cell m (fp + 9) * cell m (fp + 10))
    (_ : 1 = cell m (fp + 12) + cell m (fp + 11))
    (_ : 0 = cell m (fp + 12) * cell m (fp + 9))
    (_ : cell m (fp + 11) = 1)
    (_ : cell m (fp + 13) = 5 * cell m (fp + 2))
    (_ : cell m (fp + 14) = cell m (fp + 7) + cell m (fp + 13))
    (_ : cell m (cell m (fp + 15) + 2) = cell m (fp + 14))
    (_ : In m (cell m (fp + 15) + 2))
    (_ : cell m (cell m (fp + 15) + 3) = cell m (fp + 5))
    (_ : In m (cell m (fp + 15) + 3))
    (_ : 1 ≤ (cell m (fp + 5)).val ∧ (cell m (fp + 5)).val < 33 ∧ cell m (cell m (fp + 15) + 3) = natToF (cell m (fp + 5)).val)
    (_ : SquaresE m ((cell m (fp + 5)).val) (cell m (cell m (fp + 15) + 2)) (cell m (cell m (fp + 15) + 4)))
    (_ : cell m (cell m (fp + 15) + 4) = cell m (fp + 16))
    (_ : In m (cell m (fp + 15) + 4))
    (_ : cell m (fp + 17) = cell m (fp + 3) + cell m (fp + 13))
    (_ : cell m (fp + 18) = 2 * cell m (fp + 5)) :
    ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (fp + 5) = natToF k := by
  exact inv

theorem body_o
    (_ : ef m 32 = 1)
    (_ : Inv m K fp)
    (_ : cell m (fp + 2) = cell m (fp + 9) + cell m (fp + 8))
    (_ : cell m (fp + 11) = cell m (fp + 9) * cell m (fp + 10))
    (_ : 1 = cell m (fp + 12) + cell m (fp + 11))
    (_ : 0 = cell m (fp + 12) * cell m (fp + 9))
    (_ : cell m (fp + 11) = 1)
    (co0x0 : cell m (fp + 13) = 5 * cell m (fp + 2))
    (co0x1 : cell m (fp + 14) = cell m (fp + 7) + cell m (fp + 13))
    (co0x4 : cell m (cell m (fp + 15) + 2) = cell m (fp + 14))
    (_ : In m (cell m (fp + 15) + 2))
    (_ : cell m (cell m (fp + 15) + 3) = cell m (fp + 5))
    (_ : In m (cell m (fp + 15) + 3))
    (_ : 1 ≤ (cell m (fp + 5)).val ∧ (cell m (fp + 5)).val < 33 ∧ cell m (cell m (fp + 15) + 3) = natToF (cell m (fp + 5)).val)
    (co0k : SquaresE m ((cell m (fp + 5)).val) (cell m (cell m (fp + 15) + 2)) (cell m (cell m (fp + 15) + 4)))
    (co1x0 : cell m (cell m (fp + 15) + 4) = cell m (fp + 16))
    (_ : In m (cell m (fp + 15) + 4))
    (co1x1 : cell m (fp + 17) = cell m (fp + 3) + cell m (fp + 13))
    (_ : cell m (fp + 18) = 2 * cell m (fp + 5))
    (co1i : ℕ)
    (co1lo : 1 ≤ co1i)
    (co1lt : co1i < 33)
    (co1a : cell m (fp + 5) = natToF co1i)
    (co1t : ef m (cell m (fp + 17)) = eqProd m false (cell m (fp + 16)) (cell m (fp + 4)) co1i)
    (co2x0 : cell m (fp + 20) = cell m (fp + 2) + 1)
    (co2x3 : cell m (cell m (fp + K) + 2) = cell m (fp + 20))
    (_ : In m (cell m (fp + K) + 2))
    (co2x4 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (co2x5 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (co2x6 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (co2x7 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (co2x8 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7))
    (co2x9 : cell m (cell m (fp + K) + 8) = cell m (fp + 8))
    (_ : In m (cell m (fp + K) + 8)) :
    Body m K fp ∧ Inv m K (cell m (fp + K)) := by
  rw [co0x4, co0x1, co0x0, co1x0, co1a, val_natToF (by unfold P; omega)] at co0k
  rw [co1x1, co0x0] at co1t
  refine ⟨⟨⟨co1i, _, co1a, co1lt, co0k, co1t⟩, co2x3.trans co2x0, fun c hc => ?_⟩,
    co1i, co1lo, co1lt, co2x6.trans co1a⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m K fp :=
  counts_spec (n := 8) (R := fun i => Weight m (cell m (fp + 5))
      (cell m (fp + 7) + 5 * i) (cell m (fp + 4)) (cell m (fp + 3) + 5 * i)) (by decide)
    (fun g hc t => by
      rwa [hc 5 (by decide), hc 7 (by decide), hc 4 (by decide), hc 3 (by decide)] at t) h

end Oods

namespace RoundOods

/-! ## The weights of a round's points out of the domain

A loop's frame has the point's index at 2, the rounds' points at 3, the round at 4, the point
the weights are at at 5, where the weights go at 6, the count of variables at 7 and the count of
points at 9; the next turn's is at `K`. -/

/-- The count of variables is one the tables have: the caller's to show. -/
def Inv (m : Memory) (_ : F) (fp : F) : Prop := ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (fp + 7) = natToF k

def Exit (m : Memory) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 9)

/-- The weight of a point of the round's, where the frame says. -/
def At (m : Memory) (fp i : F) : Prop :=
  Weight m (cell m (fp + 7)) (cell m (cell m (fp + 3) + cell m (fp + 4)) + 5 * i) (cell m (fp + 5)) (cell m (fp + 6) + 5 * i)

def Body (m : Memory) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6, 7, 8, 9] (fun fp => At m fp (cell m (fp + 2))) fp

def Spec (m : Memory) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 9) = cell m (fp + 2) + natToF k ∧ ∀ j < k, At m fp (cell m (fp + 2) + natToF j)

variable (K : F) {fp : F}

theorem exit_z
    (_ : ef m 32 = 1)
    (_ : Inv m K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (c0x1 : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (c0x2 : 1 = cell m (fp + 13) + cell m (fp + 12))
    (c0x3 : 0 = cell m (fp + 13) * cell m (fp + 10))
    (cz : cell m (fp + 12) = 0) :
    Exit m K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

/-- The count of variables is one `expand_from_univariate_ext` has a function for. -/
theorem asks
    (_ : ef m 32 = 1)
    (inv : Inv m K fp)
    (_ : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (_ : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (_ : 1 = cell m (fp + 13) + cell m (fp + 12))
    (_ : 0 = cell m (fp + 13) * cell m (fp + 10))
    (_ : cell m (fp + 12) = 1)
    (_ : cell m (fp + 14) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 14)) = cell m (fp + 15))
    (_ : In m (cell m (fp + 14)))
    (_ : cell m (fp + 16) = 5 * cell m (fp + 2))
    (_ : cell m (fp + 17) = cell m (fp + 15) + cell m (fp + 16))
    (_ : cell m (cell m (fp + 18) + 2) = cell m (fp + 17))
    (_ : In m (cell m (fp + 18) + 2))
    (co0x7 : cell m (cell m (fp + 18) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 18) + 3)) :
    1 ≤ (cell m (fp + 7)).val ∧ (cell m (fp + 7)).val < 33
      ∧ cell m (cell m (fp + 18) + 3) = natToF (cell m (fp + 7)).val := by
  obtain ⟨k, hlo, hhi, hk⟩ := inv
  rw [co0x7, hk, val_natToF (by unfold P; omega)]
  exact ⟨hlo, hhi, rfl⟩

/-- The count of variables is one the table of `eq` has. -/
theorem index
    (_ : ef m 32 = 1)
    (inv : Inv m K fp)
    (_ : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (_ : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (_ : 1 = cell m (fp + 13) + cell m (fp + 12))
    (_ : 0 = cell m (fp + 13) * cell m (fp + 10))
    (_ : cell m (fp + 12) = 1)
    (_ : cell m (fp + 14) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 14)) = cell m (fp + 15))
    (_ : In m (cell m (fp + 14)))
    (_ : cell m (fp + 16) = 5 * cell m (fp + 2))
    (_ : cell m (fp + 17) = cell m (fp + 15) + cell m (fp + 16))
    (_ : cell m (cell m (fp + 18) + 2) = cell m (fp + 17))
    (_ : In m (cell m (fp + 18) + 2))
    (_ : cell m (cell m (fp + 18) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 18) + 3))
    (_ : 1 ≤ (cell m (fp + 7)).val ∧ (cell m (fp + 7)).val < 33 ∧ cell m (cell m (fp + 18) + 3) = natToF (cell m (fp + 7)).val)
    (_ : SquaresE m ((cell m (fp + 7)).val) (cell m (cell m (fp + 18) + 2)) (cell m (cell m (fp + 18) + 4)))
    (_ : cell m (cell m (fp + 18) + 4) = cell m (fp + 19))
    (_ : In m (cell m (fp + 18) + 4))
    (_ : cell m (fp + 20) = cell m (fp + 6) + cell m (fp + 16))
    (_ : cell m (fp + 21) = 2 * cell m (fp + 7)) :
    ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (fp + 7) = natToF k := by
  exact inv

theorem body_o
    (_ : ef m 32 = 1)
    (_ : Inv m K fp)
    (_ : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (_ : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (_ : 1 = cell m (fp + 13) + cell m (fp + 12))
    (_ : 0 = cell m (fp + 13) * cell m (fp + 10))
    (_ : cell m (fp + 12) = 1)
    (co0x0 : cell m (fp + 14) = cell m (fp + 3) + cell m (fp + 4))
    (co0x1 : cell m (cell m (fp + 14)) = cell m (fp + 15))
    (_ : In m (cell m (fp + 14)))
    (co0x2 : cell m (fp + 16) = 5 * cell m (fp + 2))
    (co0x3 : cell m (fp + 17) = cell m (fp + 15) + cell m (fp + 16))
    (co0x6 : cell m (cell m (fp + 18) + 2) = cell m (fp + 17))
    (_ : In m (cell m (fp + 18) + 2))
    (_ : cell m (cell m (fp + 18) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 18) + 3))
    (_ : 1 ≤ (cell m (fp + 7)).val ∧ (cell m (fp + 7)).val < 33 ∧ cell m (cell m (fp + 18) + 3) = natToF (cell m (fp + 7)).val)
    (co0k : SquaresE m ((cell m (fp + 7)).val) (cell m (cell m (fp + 18) + 2)) (cell m (cell m (fp + 18) + 4)))
    (co1x0 : cell m (cell m (fp + 18) + 4) = cell m (fp + 19))
    (_ : In m (cell m (fp + 18) + 4))
    (co1x1 : cell m (fp + 20) = cell m (fp + 6) + cell m (fp + 16))
    (_ : cell m (fp + 21) = 2 * cell m (fp + 7))
    (co1i : ℕ)
    (co1lo : 1 ≤ co1i)
    (co1lt : co1i < 33)
    (co1a : cell m (fp + 7) = natToF co1i)
    (co1t : ef m (cell m (fp + 20)) = eqProd m false (cell m (fp + 19)) (cell m (fp + 5)) co1i)
    (co2x0 : cell m (fp + 23) = cell m (fp + 2) + 1)
    (co2x3 : cell m (cell m (fp + K) + 2) = cell m (fp + 23))
    (_ : In m (cell m (fp + K) + 2))
    (co2x4 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (co2x5 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (co2x6 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (co2x7 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (co2x8 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7))
    (co2x9 : cell m (cell m (fp + K) + 8) = cell m (fp + 8))
    (_ : In m (cell m (fp + K) + 8))
    (co2x10 : cell m (cell m (fp + K) + 9) = cell m (fp + 9))
    (_ : In m (cell m (fp + K) + 9)) :
    Body m K fp ∧ Inv m K (cell m (fp + K)) := by
  rw [co0x6, co0x3, co0x2, ← co0x1, co0x0, co1x0, co1a, val_natToF (by unfold P; omega)] at co0k
  rw [co1x1, co0x2] at co1t
  refine ⟨⟨⟨co1i, _, co1a, co1lt, co0k, co1t⟩, co2x3.trans co2x0, fun c hc => ?_⟩,
    co1i, co1lo, co1lt, co2x8.trans co1a⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m K fp :=
  counts_spec (n := 9) (R := At m fp) (by decide)
    (fun g hc t => by
      unfold At at t ⊢
      rwa [hc 7 (by decide), hc 3 (by decide), hc 4 (by decide), hc 5 (by decide),
        hc 6 (by decide)] at t) h

end RoundOods

/-- **A query's weight**: at `res`, `eq` of the `nv` coordinates at `point` and the squares, one
after another, of the base element `alpha`. -/
def WeightB (m : Memory) (nv alpha point res : F) : Prop :=
  ∃ n sq, nv = natToF n ∧ n < 33 ∧ Squares m n alpha sq ∧ ef m res = eqProd m true sq point n

namespace RoundQueries

/-! ## The weights of a round's queries

A loop's frame has the query at 2, the point the weights are at at 4, the count of variables at
5, where the weights go at 7, the queries' points at 8 and their count at 9; the next turn's is
at `K`. -/

/-- The count of variables is one the tables have: the caller's to show. -/
def Inv (m : Memory) (_ : F) (fp : F) : Prop := ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (fp + 5) = natToF k

def Exit (m : Memory) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 9)

/-- The weight of a query of the round's, where the frame says. -/
def At (m : Memory) (fp i : F) : Prop :=
  WeightB m (cell m (fp + 5)) (cell m (cell m (fp + 8) + i)) (cell m (fp + 4)) (cell m (fp + 7) + 5 * i)

def Body (m : Memory) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6, 7, 8, 9] (fun fp => At m fp (cell m (fp + 2))) fp

def Spec (m : Memory) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 9) = cell m (fp + 2) + natToF k ∧ ∀ j < k, At m fp (cell m (fp + 2) + natToF j)

variable (K : F) {fp : F}

theorem exit_z
    (_ : ef m 32 = 1)
    (_ : Inv m K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (c0x1 : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (c0x2 : 1 = cell m (fp + 13) + cell m (fp + 12))
    (c0x3 : 0 = cell m (fp + 13) * cell m (fp + 10))
    (cz : cell m (fp + 12) = 0) :
    Exit m K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

/-- The count of variables is one `expand_from_univariate_base` has a function for. -/
theorem index
    (_ : ef m 32 = 1)
    (inv : Inv m K fp)
    (_ : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (_ : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (_ : 1 = cell m (fp + 13) + cell m (fp + 12))
    (_ : 0 = cell m (fp + 13) * cell m (fp + 10))
    (_ : cell m (fp + 12) = 1)
    (_ : cell m (fp + 15) = cell m (fp + 8) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 15)) = cell m (fp + 14))
    (_ : In m (cell m (fp + 15)))
    (_ : cell m (fp + 18) = 4 * cell m (fp + 5)) :
    ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (fp + 5) = natToF k := by
  exact inv

/-- The count of variables is one the table of `eq` has. -/
theorem index1
    (_ : ef m 32 = 1)
    (_ : Inv m K fp)
    (_ : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (_ : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (_ : 1 = cell m (fp + 13) + cell m (fp + 12))
    (_ : 0 = cell m (fp + 13) * cell m (fp + 10))
    (_ : cell m (fp + 12) = 1)
    (_ : cell m (fp + 15) = cell m (fp + 8) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 15)) = cell m (fp + 14))
    (_ : In m (cell m (fp + 15)))
    (_ : cell m (fp + 18) = 4 * cell m (fp + 5))
    (co0i : ℕ)
    (co0lo : 1 ≤ co0i)
    (co0lt : co0i < 33)
    (co0a : cell m (fp + 5) = natToF co0i)
    (_ : Squares m co0i (cell m (fp + 14)) (cell m (fp + 16)))
    (_ : cell m (fp + 21) = 5 * cell m (fp + 2))
    (_ : cell m (fp + 20) = cell m (fp + 7) + cell m (fp + 21))
    (_ : cell m (fp + 22) = 2 * cell m (fp + 5)) :
    ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (fp + 5) = natToF k := by
  exact ⟨co0i, co0lo, co0lt, co0a⟩

theorem body_o
    (_ : ef m 32 = 1)
    (_ : Inv m K fp)
    (_ : cell m (fp + 2) = cell m (fp + 10) + cell m (fp + 9))
    (_ : cell m (fp + 12) = cell m (fp + 10) * cell m (fp + 11))
    (_ : 1 = cell m (fp + 13) + cell m (fp + 12))
    (_ : 0 = cell m (fp + 13) * cell m (fp + 10))
    (_ : cell m (fp + 12) = 1)
    (co0x0 : cell m (fp + 15) = cell m (fp + 8) + cell m (fp + 2))
    (co0x1 : cell m (cell m (fp + 15)) = cell m (fp + 14))
    (_ : In m (cell m (fp + 15)))
    (_ : cell m (fp + 18) = 4 * cell m (fp + 5))
    (co0i : ℕ)
    (co0lo : 1 ≤ co0i)
    (co0lt : co0i < 33)
    (co0a : cell m (fp + 5) = natToF co0i)
    (co0t : Squares m co0i (cell m (fp + 14)) (cell m (fp + 16)))
    (co1x0 : cell m (fp + 21) = 5 * cell m (fp + 2))
    (co1x1 : cell m (fp + 20) = cell m (fp + 7) + cell m (fp + 21))
    (_ : cell m (fp + 22) = 2 * cell m (fp + 5))
    (co1i : ℕ)
    (co1lo : 1 ≤ co1i)
    (co1lt : co1i < 33)
    (co1a : cell m (fp + 5) = natToF co1i)
    (co1t : ef m (cell m (fp + 20)) = eqProd m true (cell m (fp + 16)) (cell m (fp + 4)) co1i)
    (co2x0 : cell m (fp + 24) = cell m (fp + 2) + 1)
    (co2x3 : cell m (cell m (fp + K) + 2) = cell m (fp + 24))
    (_ : In m (cell m (fp + K) + 2))
    (co2x4 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (co2x5 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (co2x6 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (co2x7 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (co2x8 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7))
    (co2x9 : cell m (cell m (fp + K) + 8) = cell m (fp + 8))
    (_ : In m (cell m (fp + K) + 8))
    (co2x10 : cell m (cell m (fp + K) + 9) = cell m (fp + 9))
    (_ : In m (cell m (fp + K) + 9)) :
    Body m K fp ∧ Inv m K (cell m (fp + K)) := by
  obtain rfl : co0i = co1i :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (co0a.symm.trans co1a)
  rw [← co0x1, co0x0] at co0t
  rw [co1x1, co1x0] at co1t
  refine ⟨⟨⟨co0i, _, co0a, co0lt, co0t, co1t⟩, co2x3.trans co2x0, fun c hc => ?_⟩,
    co0i, co0lo, co0lt, co2x6.trans co0a⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body m K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m K fp :=
  counts_spec (n := 9) (R := At m fp) (by decide)
    (fun g hc t => by
      unfold At at t ⊢
      rwa [hc 5 (by decide), hc 8 (by decide), hc 4 (by decide), hc 7 (by decide)] at t) h

end RoundQueries

namespace Carry

/-! ## The rounds' claims, against the final value

A loop's frame has the round at 2; the arrays, by round, of the powers at 3, of the points out
of the domain at 4 and of the queries' points at 5; at 6 the array of the count of variables
left, the point and the sum of the weights so far, three a round; the list of the counts of
variables folded at 7, the count of rounds at 8, and the lists of the counts of points out of
the domain at 9 and of queries at 10. The next turn's is at `K`. -/

/-- The round is one there is, the lists are the parameters', and the count of variables left
is the parameters'. -/
def Inv (m : Memory) (sh : Shape) (_ : F) (fp : F) : Prop :=
  ∃ r, r ≤ sh.rounds ∧ cell m (fp + 2) = natToF r ∧ cell m (fp + 8) = natToF sh.rounds
    ∧ Listed m sh.folds (cell m (fp + 7)) ∧ Listed m sh.oods (cell m (fp + 9)) ∧ Listed m sh.queries (cell m (fp + 10))
    ∧ cell m (cell m (fp + 6) + 3 * cell m (fp + 2)) = natToF (sh.left r)

def Exit (m : Memory) (_ : Shape) (_ : F) (fp : F) : Prop := cell m (fp + 2) = cell m (fp + 8)

/-- **A round's claims**: the point goes on by the variables the round folds; at it, the weights
of the round's points out of the domain and of its queries, and the sum so far with their dot
products with the round's powers. -/
def At (m : Memory) (sh : Shape) (powers points stirs carry : F) (r : ℕ) : Prop :=
  ∃ oodw qw,
    cell m (carry + 3 * natToF r + 3) = natToF (sh.left (r + 1))
    ∧ cell m (carry + 3 * natToF r + 4)
      = cell m (carry + 3 * natToF r + 1) + 5 * natToF (sh.folds.getD r 0)
    ∧ (∀ j < sh.oods.getD (r + 1) 0, Weight m (natToF (sh.left (r + 1)))
        (cell m (points + natToF r) + 5 * natToF j) (cell m (carry + 3 * natToF r + 4))
        (oodw + 5 * natToF j))
    ∧ (∀ j < sh.queries.getD r 0, WeightB m (natToF (sh.left (r + 1)))
        (cell m (cell m (stirs + natToF r) + natToF j)) (cell m (carry + 3 * natToF r + 4))
        (qw + 5 * natToF j))
    ∧ ef m (cell m (carry + 3 * natToF r + 5))
      = dotSum m false oodw (cell m (powers + natToF r)) (sh.oods.getD (r + 1) 0)
        + (ef m (cell m (carry + 3 * natToF r + 2))
          + dotSum m false qw (cell m (powers + natToF r) + 5 * natToF (sh.oods.getD (r + 1) 0))
            (sh.queries.getD r 0))

/-- A turn is of a round there is. -/
def Turn (m : Memory) (sh : Shape) (fp i : F) : Prop :=
  ∃ r, r < sh.rounds ∧ i = natToF r ∧ At m sh (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5)) (cell m (fp + 6)) r

def Body (m : Memory) (sh : Shape) (K : F) (fp : F) : Prop :=
  Counts m K [3, 4, 5, 6, 7, 8, 9, 10] (fun fp => Turn m sh fp (cell m (fp + 2))) fp

def Spec (m : Memory) (sh : Shape) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 8) = cell m (fp + 2) + natToF k ∧ ∀ j < k, Turn m sh fp (cell m (fp + 2) + natToF j)

variable (sh : Shape) (K : F) {fp : F}

variable {m sh K} in
/-- **A turn that goes on** is of a round before the last: the round's parameters, where the
turn reads them. -/
theorem round (ok : sh.Ok) (inv : Inv m sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 11) + cell m (fp + 8))
    (c0x1 : cell m (fp + 13) = cell m (fp + 11) * cell m (fp + 12))
    (co : cell m (fp + 13) = 1)
    (co0x0 : cell m (fp + 15) = 3 * cell m (fp + 2))
    (co0x1 : cell m (fp + 16) = cell m (fp + 6) + cell m (fp + 15))
    (co0x2 : cell m (cell m (fp + 16)) = cell m (fp + 17))
    (co0x5 : cell m (fp + 20) = cell m (fp + 7) + cell m (fp + 2))
    (co0x6 : cell m (cell m (fp + 20)) = cell m (fp + 21))
    (co0x7 : cell m (fp + 17) = cell m (fp + 22) + cell m (fp + 21))
    (co0x8 : cell m (fp + 23) = cell m (fp + 9) + cell m (fp + 2))
    (co0x9 : cell m (cell m (fp + 23) + 1) = cell m (fp + 24)) :
    ∃ r, r < sh.rounds ∧ cell m (fp + 2) = natToF r
      ∧ cell m (fp + 21) = natToF (sh.folds.getD r 0)
      ∧ cell m (fp + 22) = natToF (sh.left (r + 1)) ∧ 1 ≤ sh.left (r + 1) ∧ sh.left (r + 1) < 33
      ∧ cell m (fp + 24) = natToF (sh.oods.getD (r + 1) 0)
      ∧ 1 ≤ sh.oods.getD (r + 1) 0 ∧ sh.oods.getD (r + 1) 0 < 5
      ∧ Listed m sh.queries (cell m (fp + 10)) ∧ r < sh.queries.length
      ∧ 1 ≤ sh.queries.getD r 0 ∧ sh.queries.getD r 0 < 400 := by
  obtain ⟨r, le, h2, h8, hf, ho, hq, hv⟩ := inv
  have lt : r < sh.rounds := lt_of_le_of_ne le fun e => by
    rw [h2, h8, e, right_eq_add] at c0x0
    rw [c0x1, c0x0, zero_mul] at co
    exact zero_ne_one co
  have lf : r < sh.folds.length := lt_of_lt_of_le lt ok.folds.1
  have lo : r + 1 < sh.oods.length := lt_of_le_of_lt lt ok.oods.1
  have lq : r < sh.queries.length := lt_trans lt ok.queries.1
  have e21 := WhirRounds.Listed.at hf lf h2 co0x5 co0x6
  have e24 := WhirRounds.Listed.at ho lo (i := natToF (r + 1)) rfl
    (by rw [co0x8, h2, add_assoc]; exact congrArg _ (natToF_add r 1).symm) co0x9
  have bv := ok.vars.2 (r + 1) lt
  have bo := ok.oods.2 _ (List.getElem_mem lo)
  have bq := ok.queries.2 _ (List.getElem_mem lq)
  rw [← List.getD_eq_getElem _ 0 lo] at bo
  rw [← List.getD_eq_getElem _ 0 lq] at bq
  have left : sh.left (r + 1) + sh.folds.getD r 0 = sh.left r := by
    unfold Shape.left
    rw [List.sum_take_succ _ _ lf] at bv ⊢
    rw [List.getD_eq_getElem _ 0 lf]
    omega
  have e17 : cell m (fp + 17) = natToF (sh.left r) := by
    rw [← co0x2, co0x1, co0x0]
    exact hv
  rw [e17, e21, ← left, natToF_add] at co0x7
  refine ⟨r, lt, h2, e21, (add_right_cancel co0x7).symm, ?_, ?_, e24, bo.1, bo.2, hq, lq, bq.1,
    bq.2⟩
  · unfold Shape.left
    omega
  · have := ok.vars.1
    unfold Shape.left
    omega

theorem exit_z
    (_ : ef m 32 = 1)
    (_ : Shape)
    (_ : sh.Ok)
    (_ : Inv m sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 11) + cell m (fp + 8))
    (c0x1 : cell m (fp + 13) = cell m (fp + 11) * cell m (fp + 12))
    (c0x2 : 1 = cell m (fp + 14) + cell m (fp + 13))
    (c0x3 : 0 = cell m (fp + 14) * cell m (fp + 11))
    (cz : cell m (fp + 13) = 0) :
    Exit m sh K fp := by
  exact eq_of_test c0x0 c0x1 c0x2 c0x3 cz

/-- The count of variables left is one the loop of the points out of the domain takes. -/
theorem asks
    (_ : ef m 32 = 1)
    (_ : Shape)
    (ok : sh.Ok)
    (inv : Inv m sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 11) + cell m (fp + 8))
    (c0x1 : cell m (fp + 13) = cell m (fp + 11) * cell m (fp + 12))
    (_ : 1 = cell m (fp + 14) + cell m (fp + 13))
    (_ : 0 = cell m (fp + 14) * cell m (fp + 11))
    (co : cell m (fp + 13) = 1)
    (co0x0 : cell m (fp + 15) = 3 * cell m (fp + 2))
    (co0x1 : cell m (fp + 16) = cell m (fp + 6) + cell m (fp + 15))
    (co0x2 : cell m (cell m (fp + 16)) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16)))
    (_ : cell m (cell m (fp + 16) + 1) = cell m (fp + 18))
    (_ : In m (cell m (fp + 16) + 1))
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 19))
    (_ : In m (cell m (fp + 16) + 2))
    (co0x5 : cell m (fp + 20) = cell m (fp + 7) + cell m (fp + 2))
    (co0x6 : cell m (cell m (fp + 20)) = cell m (fp + 21))
    (_ : In m (cell m (fp + 20)))
    (co0x7 : cell m (fp + 17) = cell m (fp + 22) + cell m (fp + 21))
    (co0x8 : cell m (fp + 23) = cell m (fp + 9) + cell m (fp + 2))
    (co0x9 : cell m (cell m (fp + 23) + 1) = cell m (fp + 24))
    (_ : In m (cell m (fp + 23) + 1))
    (_ : cell m (fp + 25) = 5 * cell m (fp + 24))
    (_ : cell m (fp + 27) = cell m (fp + 3) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 27)) = cell m (fp + 28))
    (_ : In m (cell m (fp + 27)))
    (_ : cell m (fp + 29) = 5 * cell m (fp + 21))
    (_ : cell m (fp + 30) = cell m (fp + 18) + cell m (fp + 29))
    (_ : cell m (cell m (fp + 31) + 2) = 0)
    (_ : In m (cell m (fp + 31) + 2))
    (_ : cell m (cell m (fp + 31) + 3) = cell m (fp + 4))
    (_ : In m (cell m (fp + 31) + 3))
    (_ : cell m (cell m (fp + 31) + 4) = cell m (fp + 2))
    (_ : In m (cell m (fp + 31) + 4))
    (_ : cell m (cell m (fp + 31) + 5) = cell m (fp + 30))
    (_ : In m (cell m (fp + 31) + 5))
    (_ : cell m (cell m (fp + 31) + 6) = cell m (fp + 26))
    (_ : In m (cell m (fp + 31) + 6))
    (co1x10 : cell m (cell m (fp + 31) + 7) = cell m (fp + 22))
    (_ : In m (cell m (fp + 31) + 7))
    (_ : cell m (cell m (fp + 31) + 8) = cell m (fp + 9))
    (_ : In m (cell m (fp + 31) + 8))
    (_ : cell m (cell m (fp + 31) + 9) = cell m (fp + 24))
    (_ : In m (cell m (fp + 31) + 9)) :
    ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 31) + 7) = natToF k := by
  obtain ⟨r, -, -, -, e22, lo, hi, -⟩ :=
    round ok inv c0x0 c0x1 co co0x0 co0x1 co0x2 co0x5 co0x6 co0x7 co0x8 co0x9
  exact ⟨_, lo, hi, co1x10.trans e22⟩

/-- The count of points out of the domain is one the dot product takes. -/
theorem asks1 {K₁ : F}
    (_ : ef m 32 = 1)
    (_ : Shape)
    (ok : sh.Ok)
    (inv : Inv m sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 11) + cell m (fp + 8))
    (c0x1 : cell m (fp + 13) = cell m (fp + 11) * cell m (fp + 12))
    (_ : 1 = cell m (fp + 14) + cell m (fp + 13))
    (_ : 0 = cell m (fp + 14) * cell m (fp + 11))
    (co : cell m (fp + 13) = 1)
    (co0x0 : cell m (fp + 15) = 3 * cell m (fp + 2))
    (co0x1 : cell m (fp + 16) = cell m (fp + 6) + cell m (fp + 15))
    (co0x2 : cell m (cell m (fp + 16)) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16)))
    (_ : cell m (cell m (fp + 16) + 1) = cell m (fp + 18))
    (_ : In m (cell m (fp + 16) + 1))
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 19))
    (_ : In m (cell m (fp + 16) + 2))
    (co0x5 : cell m (fp + 20) = cell m (fp + 7) + cell m (fp + 2))
    (co0x6 : cell m (cell m (fp + 20)) = cell m (fp + 21))
    (_ : In m (cell m (fp + 20)))
    (co0x7 : cell m (fp + 17) = cell m (fp + 22) + cell m (fp + 21))
    (co0x8 : cell m (fp + 23) = cell m (fp + 9) + cell m (fp + 2))
    (co0x9 : cell m (cell m (fp + 23) + 1) = cell m (fp + 24))
    (_ : In m (cell m (fp + 23) + 1))
    (_ : cell m (fp + 25) = 5 * cell m (fp + 24))
    (_ : cell m (fp + 27) = cell m (fp + 3) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 27)) = cell m (fp + 28))
    (_ : In m (cell m (fp + 27)))
    (_ : cell m (fp + 29) = 5 * cell m (fp + 21))
    (_ : cell m (fp + 30) = cell m (fp + 18) + cell m (fp + 29))
    (_ : cell m (cell m (fp + 31) + 2) = 0)
    (_ : In m (cell m (fp + 31) + 2))
    (_ : cell m (cell m (fp + 31) + 3) = cell m (fp + 4))
    (_ : In m (cell m (fp + 31) + 3))
    (_ : cell m (cell m (fp + 31) + 4) = cell m (fp + 2))
    (_ : In m (cell m (fp + 31) + 4))
    (_ : cell m (cell m (fp + 31) + 5) = cell m (fp + 30))
    (_ : In m (cell m (fp + 31) + 5))
    (_ : cell m (cell m (fp + 31) + 6) = cell m (fp + 26))
    (_ : In m (cell m (fp + 31) + 6))
    (_ : cell m (cell m (fp + 31) + 7) = cell m (fp + 22))
    (_ : In m (cell m (fp + 31) + 7))
    (_ : cell m (cell m (fp + 31) + 8) = cell m (fp + 9))
    (_ : In m (cell m (fp + 31) + 8))
    (_ : cell m (cell m (fp + 31) + 9) = cell m (fp + 24))
    (_ : In m (cell m (fp + 31) + 9))
    (co2p : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 31) + 7) = natToF k)
    (_ : RoundOods.Spec m K₁ (cell m (fp + 31)))
    (_ : cell m (fp + 32) = fp + 33)
    (_ : cell m (cell m (fp + 38) + 2) = cell m (fp + 26))
    (_ : In m (cell m (fp + 38) + 2))
    (_ : cell m (cell m (fp + 38) + 3) = cell m (fp + 28))
    (_ : In m (cell m (fp + 38) + 3))
    (_ : cell m (cell m (fp + 38) + 4) = cell m (fp + 32))
    (_ : In m (cell m (fp + 38) + 4))
    (co3x6 : cell m (cell m (fp + 38) + 5) = cell m (fp + 24))
    (_ : In m (cell m (fp + 38) + 5)) :
    cell m (cell m (fp + 38) + 5) = 512
      ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 38) + 5) = natToF k := by
  obtain ⟨r, -, -, -, -, -, -, e24, lo, hi, -⟩ :=
    round ok inv c0x0 c0x1 co co0x0 co0x1 co0x2 co0x5 co0x6 co0x7 co0x8 co0x9
  exact .inr ⟨_, lo, by omega, co3x6.trans e24⟩

/-- The count of variables left is one the loop of the queries takes. -/
theorem asks2 {K₁ : F}
    (_ : ef m 32 = 1)
    (_ : Shape)
    (ok : sh.Ok)
    (inv : Inv m sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 11) + cell m (fp + 8))
    (c0x1 : cell m (fp + 13) = cell m (fp + 11) * cell m (fp + 12))
    (_ : 1 = cell m (fp + 14) + cell m (fp + 13))
    (_ : 0 = cell m (fp + 14) * cell m (fp + 11))
    (co : cell m (fp + 13) = 1)
    (co0x0 : cell m (fp + 15) = 3 * cell m (fp + 2))
    (co0x1 : cell m (fp + 16) = cell m (fp + 6) + cell m (fp + 15))
    (co0x2 : cell m (cell m (fp + 16)) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16)))
    (_ : cell m (cell m (fp + 16) + 1) = cell m (fp + 18))
    (_ : In m (cell m (fp + 16) + 1))
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 19))
    (_ : In m (cell m (fp + 16) + 2))
    (co0x5 : cell m (fp + 20) = cell m (fp + 7) + cell m (fp + 2))
    (co0x6 : cell m (cell m (fp + 20)) = cell m (fp + 21))
    (_ : In m (cell m (fp + 20)))
    (co0x7 : cell m (fp + 17) = cell m (fp + 22) + cell m (fp + 21))
    (co0x8 : cell m (fp + 23) = cell m (fp + 9) + cell m (fp + 2))
    (co0x9 : cell m (cell m (fp + 23) + 1) = cell m (fp + 24))
    (_ : In m (cell m (fp + 23) + 1))
    (_ : cell m (fp + 25) = 5 * cell m (fp + 24))
    (_ : cell m (fp + 27) = cell m (fp + 3) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 27)) = cell m (fp + 28))
    (_ : In m (cell m (fp + 27)))
    (_ : cell m (fp + 29) = 5 * cell m (fp + 21))
    (_ : cell m (fp + 30) = cell m (fp + 18) + cell m (fp + 29))
    (_ : cell m (cell m (fp + 31) + 2) = 0)
    (_ : In m (cell m (fp + 31) + 2))
    (_ : cell m (cell m (fp + 31) + 3) = cell m (fp + 4))
    (_ : In m (cell m (fp + 31) + 3))
    (_ : cell m (cell m (fp + 31) + 4) = cell m (fp + 2))
    (_ : In m (cell m (fp + 31) + 4))
    (_ : cell m (cell m (fp + 31) + 5) = cell m (fp + 30))
    (_ : In m (cell m (fp + 31) + 5))
    (_ : cell m (cell m (fp + 31) + 6) = cell m (fp + 26))
    (_ : In m (cell m (fp + 31) + 6))
    (_ : cell m (cell m (fp + 31) + 7) = cell m (fp + 22))
    (_ : In m (cell m (fp + 31) + 7))
    (_ : cell m (cell m (fp + 31) + 8) = cell m (fp + 9))
    (_ : In m (cell m (fp + 31) + 8))
    (_ : cell m (cell m (fp + 31) + 9) = cell m (fp + 24))
    (_ : In m (cell m (fp + 31) + 9))
    (_ : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 31) + 7) = natToF k)
    (_ : RoundOods.Spec m K₁ (cell m (fp + 31)))
    (_ : cell m (fp + 32) = fp + 33)
    (_ : cell m (cell m (fp + 38) + 2) = cell m (fp + 26))
    (_ : In m (cell m (fp + 38) + 2))
    (_ : cell m (cell m (fp + 38) + 3) = cell m (fp + 28))
    (_ : In m (cell m (fp + 38) + 3))
    (_ : cell m (cell m (fp + 38) + 4) = cell m (fp + 32))
    (_ : In m (cell m (fp + 38) + 4))
    (_ : cell m (cell m (fp + 38) + 5) = cell m (fp + 24))
    (_ : In m (cell m (fp + 38) + 5))
    (_ : cell m (cell m (fp + 38) + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 38) + 5) = natToF k)
    (_ : DotEE.Spec m (cell m (fp + 38)))
    (_ : cell m (fp + 39) = cell m (fp + 10) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 39)) = cell m (fp + 40))
    (_ : In m (cell m (fp + 39)))
    (_ : cell m (fp + 41) = 5 * cell m (fp + 40))
    (_ : cell m (fp + 43) = cell m (fp + 5) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 2))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 4))
    (co4x10 : cell m (cell m (fp + 45) + 5) = cell m (fp + 22))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 10))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 42))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 44))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 9)) :
    ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 45) + 5) = natToF k := by
  obtain ⟨r, -, -, -, e22, lo, hi, -⟩ :=
    round ok inv c0x0 c0x1 co co0x0 co0x1 co0x2 co0x5 co0x6 co0x7 co0x8 co0x9
  exact ⟨_, lo, hi, co4x10.trans e22⟩

/-- The count of queries is one the dot product takes. -/
theorem asks3 {K₁ K₂ : F}
    (_ : ef m 32 = 1)
    (_ : Shape)
    (ok : sh.Ok)
    (inv : Inv m sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 11) + cell m (fp + 8))
    (c0x1 : cell m (fp + 13) = cell m (fp + 11) * cell m (fp + 12))
    (_ : 1 = cell m (fp + 14) + cell m (fp + 13))
    (_ : 0 = cell m (fp + 14) * cell m (fp + 11))
    (co : cell m (fp + 13) = 1)
    (co0x0 : cell m (fp + 15) = 3 * cell m (fp + 2))
    (co0x1 : cell m (fp + 16) = cell m (fp + 6) + cell m (fp + 15))
    (co0x2 : cell m (cell m (fp + 16)) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16)))
    (_ : cell m (cell m (fp + 16) + 1) = cell m (fp + 18))
    (_ : In m (cell m (fp + 16) + 1))
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 19))
    (_ : In m (cell m (fp + 16) + 2))
    (co0x5 : cell m (fp + 20) = cell m (fp + 7) + cell m (fp + 2))
    (co0x6 : cell m (cell m (fp + 20)) = cell m (fp + 21))
    (_ : In m (cell m (fp + 20)))
    (co0x7 : cell m (fp + 17) = cell m (fp + 22) + cell m (fp + 21))
    (co0x8 : cell m (fp + 23) = cell m (fp + 9) + cell m (fp + 2))
    (co0x9 : cell m (cell m (fp + 23) + 1) = cell m (fp + 24))
    (_ : In m (cell m (fp + 23) + 1))
    (_ : cell m (fp + 25) = 5 * cell m (fp + 24))
    (_ : cell m (fp + 27) = cell m (fp + 3) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 27)) = cell m (fp + 28))
    (_ : In m (cell m (fp + 27)))
    (_ : cell m (fp + 29) = 5 * cell m (fp + 21))
    (_ : cell m (fp + 30) = cell m (fp + 18) + cell m (fp + 29))
    (_ : cell m (cell m (fp + 31) + 2) = 0)
    (_ : In m (cell m (fp + 31) + 2))
    (_ : cell m (cell m (fp + 31) + 3) = cell m (fp + 4))
    (_ : In m (cell m (fp + 31) + 3))
    (_ : cell m (cell m (fp + 31) + 4) = cell m (fp + 2))
    (_ : In m (cell m (fp + 31) + 4))
    (_ : cell m (cell m (fp + 31) + 5) = cell m (fp + 30))
    (_ : In m (cell m (fp + 31) + 5))
    (_ : cell m (cell m (fp + 31) + 6) = cell m (fp + 26))
    (_ : In m (cell m (fp + 31) + 6))
    (_ : cell m (cell m (fp + 31) + 7) = cell m (fp + 22))
    (_ : In m (cell m (fp + 31) + 7))
    (_ : cell m (cell m (fp + 31) + 8) = cell m (fp + 9))
    (_ : In m (cell m (fp + 31) + 8))
    (_ : cell m (cell m (fp + 31) + 9) = cell m (fp + 24))
    (_ : In m (cell m (fp + 31) + 9))
    (_ : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 31) + 7) = natToF k)
    (_ : RoundOods.Spec m K₁ (cell m (fp + 31)))
    (_ : cell m (fp + 32) = fp + 33)
    (_ : cell m (cell m (fp + 38) + 2) = cell m (fp + 26))
    (_ : In m (cell m (fp + 38) + 2))
    (_ : cell m (cell m (fp + 38) + 3) = cell m (fp + 28))
    (_ : In m (cell m (fp + 38) + 3))
    (_ : cell m (cell m (fp + 38) + 4) = cell m (fp + 32))
    (_ : In m (cell m (fp + 38) + 4))
    (_ : cell m (cell m (fp + 38) + 5) = cell m (fp + 24))
    (_ : In m (cell m (fp + 38) + 5))
    (_ : cell m (cell m (fp + 38) + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 38) + 5) = natToF k)
    (_ : DotEE.Spec m (cell m (fp + 38)))
    (co4x0 : cell m (fp + 39) = cell m (fp + 10) + cell m (fp + 2))
    (co4x1 : cell m (cell m (fp + 39)) = cell m (fp + 40))
    (_ : In m (cell m (fp + 39)))
    (_ : cell m (fp + 41) = 5 * cell m (fp + 40))
    (_ : cell m (fp + 43) = cell m (fp + 5) + cell m (fp + 2))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 2))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 22))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 10))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 42))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 44))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 45) + 5) = natToF k)
    (_ : RoundQueries.Spec m K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = fp + 47)
    (_ : cell m (fp + 52) = cell m (fp + 28) + cell m (fp + 25))
    (_ : cell m (cell m (fp + 53) + 2) = cell m (fp + 42))
    (_ : In m (cell m (fp + 53) + 2))
    (_ : cell m (cell m (fp + 53) + 3) = cell m (fp + 52))
    (_ : In m (cell m (fp + 53) + 3))
    (_ : cell m (cell m (fp + 53) + 4) = cell m (fp + 46))
    (_ : In m (cell m (fp + 53) + 4))
    (co6x7 : cell m (cell m (fp + 53) + 5) = cell m (fp + 40))
    (_ : In m (cell m (fp + 53) + 5)) :
    cell m (cell m (fp + 53) + 5) = 512
      ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 53) + 5) = natToF k := by
  obtain ⟨r, -, h2, -, -, -, -, -, -, -, hq, lq, lo, hi⟩ :=
    round ok inv c0x0 c0x1 co co0x0 co0x1 co0x2 co0x5 co0x6 co0x7 co0x8 co0x9
  exact .inr ⟨_, lo, hi, co6x7.trans (WhirRounds.Listed.at hq lq h2 co4x0 co4x1)⟩

theorem body_o {K₁ K₂ : F}
    (_ : ef m 32 = 1)
    (_ : Shape)
    (ok : sh.Ok)
    (inv : Inv m sh K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 11) + cell m (fp + 8))
    (c0x1 : cell m (fp + 13) = cell m (fp + 11) * cell m (fp + 12))
    (_ : 1 = cell m (fp + 14) + cell m (fp + 13))
    (_ : 0 = cell m (fp + 14) * cell m (fp + 11))
    (co : cell m (fp + 13) = 1)
    (co0x0 : cell m (fp + 15) = 3 * cell m (fp + 2))
    (co0x1 : cell m (fp + 16) = cell m (fp + 6) + cell m (fp + 15))
    (co0x2 : cell m (cell m (fp + 16)) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16)))
    (co0x3 : cell m (cell m (fp + 16) + 1) = cell m (fp + 18))
    (_ : In m (cell m (fp + 16) + 1))
    (co0x4 : cell m (cell m (fp + 16) + 2) = cell m (fp + 19))
    (_ : In m (cell m (fp + 16) + 2))
    (co0x5 : cell m (fp + 20) = cell m (fp + 7) + cell m (fp + 2))
    (co0x6 : cell m (cell m (fp + 20)) = cell m (fp + 21))
    (_ : In m (cell m (fp + 20)))
    (co0x7 : cell m (fp + 17) = cell m (fp + 22) + cell m (fp + 21))
    (co0x8 : cell m (fp + 23) = cell m (fp + 9) + cell m (fp + 2))
    (co0x9 : cell m (cell m (fp + 23) + 1) = cell m (fp + 24))
    (_ : In m (cell m (fp + 23) + 1))
    (co0x10 : cell m (fp + 25) = 5 * cell m (fp + 24))
    (co0x11 : cell m (fp + 27) = cell m (fp + 3) + cell m (fp + 2))
    (co1x0 : cell m (cell m (fp + 27)) = cell m (fp + 28))
    (_ : In m (cell m (fp + 27)))
    (co1x1 : cell m (fp + 29) = 5 * cell m (fp + 21))
    (co1x2 : cell m (fp + 30) = cell m (fp + 18) + cell m (fp + 29))
    (co1x5 : cell m (cell m (fp + 31) + 2) = 0)
    (_ : In m (cell m (fp + 31) + 2))
    (co1x6 : cell m (cell m (fp + 31) + 3) = cell m (fp + 4))
    (_ : In m (cell m (fp + 31) + 3))
    (co1x7 : cell m (cell m (fp + 31) + 4) = cell m (fp + 2))
    (_ : In m (cell m (fp + 31) + 4))
    (co1x8 : cell m (cell m (fp + 31) + 5) = cell m (fp + 30))
    (_ : In m (cell m (fp + 31) + 5))
    (co1x9 : cell m (cell m (fp + 31) + 6) = cell m (fp + 26))
    (_ : In m (cell m (fp + 31) + 6))
    (co1x10 : cell m (cell m (fp + 31) + 7) = cell m (fp + 22))
    (_ : In m (cell m (fp + 31) + 7))
    (_ : cell m (cell m (fp + 31) + 8) = cell m (fp + 9))
    (_ : In m (cell m (fp + 31) + 8))
    (co2x0 : cell m (cell m (fp + 31) + 9) = cell m (fp + 24))
    (_ : In m (cell m (fp + 31) + 9))
    (co2p : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 31) + 7) = natToF k)
    (co2k : RoundOods.Spec m K₁ (cell m (fp + 31)))
    (co3x0 : cell m (fp + 32) = fp + 33)
    (co3x3 : cell m (cell m (fp + 38) + 2) = cell m (fp + 26))
    (_ : In m (cell m (fp + 38) + 2))
    (co3x4 : cell m (cell m (fp + 38) + 3) = cell m (fp + 28))
    (_ : In m (cell m (fp + 38) + 3))
    (co3x5 : cell m (cell m (fp + 38) + 4) = cell m (fp + 32))
    (_ : In m (cell m (fp + 38) + 4))
    (co3x6 : cell m (cell m (fp + 38) + 5) = cell m (fp + 24))
    (_ : In m (cell m (fp + 38) + 5))
    (_ : cell m (cell m (fp + 38) + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 38) + 5) = natToF k)
    (co3k : DotEE.Spec m (cell m (fp + 38)))
    (co4x0 : cell m (fp + 39) = cell m (fp + 10) + cell m (fp + 2))
    (co4x1 : cell m (cell m (fp + 39)) = cell m (fp + 40))
    (_ : In m (cell m (fp + 39)))
    (_ : cell m (fp + 41) = 5 * cell m (fp + 40))
    (co4x3 : cell m (fp + 43) = cell m (fp + 5) + cell m (fp + 2))
    (co4x4 : cell m (cell m (fp + 43)) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43)))
    (co4x7 : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 2))
    (_ : In m (cell m (fp + 45) + 3))
    (co4x9 : cell m (cell m (fp + 45) + 4) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 4))
    (co4x10 : cell m (cell m (fp + 45) + 5) = cell m (fp + 22))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 10))
    (_ : In m (cell m (fp + 45) + 6))
    (co5x0 : cell m (cell m (fp + 45) + 7) = cell m (fp + 42))
    (_ : In m (cell m (fp + 45) + 7))
    (co5x1 : cell m (cell m (fp + 45) + 8) = cell m (fp + 44))
    (_ : In m (cell m (fp + 45) + 8))
    (co5x2 : cell m (cell m (fp + 45) + 9) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 9))
    (co5p : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 45) + 5) = natToF k)
    (co5k : RoundQueries.Spec m K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = fp + 47)
    (co6x1 : cell m (fp + 52) = cell m (fp + 28) + cell m (fp + 25))
    (co6x4 : cell m (cell m (fp + 53) + 2) = cell m (fp + 42))
    (_ : In m (cell m (fp + 53) + 2))
    (co6x5 : cell m (cell m (fp + 53) + 3) = cell m (fp + 52))
    (_ : In m (cell m (fp + 53) + 3))
    (co6x6 : cell m (cell m (fp + 53) + 4) = cell m (fp + 46))
    (_ : In m (cell m (fp + 53) + 4))
    (co6x7 : cell m (cell m (fp + 53) + 5) = cell m (fp + 40))
    (_ : In m (cell m (fp + 53) + 5))
    (_ : cell m (cell m (fp + 53) + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 53) + 5) = natToF k)
    (co6k : DotEE.Spec m (cell m (fp + 53)))
    (co7x0 : ef m (fp + 54) = ef m (cell m (fp + 19)) + ef m (cell m (fp + 46)))
    (co7x1 : cell m (fp + 59) = fp + 60)
    (co7x2 : ef m (fp + 60) = ef m (fp + 33) + ef m (fp + 54))
    (co7x3 : cell m (fp + 65) = cell m (fp + 59))
    (co7x4 : cell m (cell m (fp + 16) + 3) = cell m (fp + 22))
    (_ : In m (cell m (fp + 16) + 3))
    (co7x5 : cell m (cell m (fp + 16) + 4) = cell m (fp + 30))
    (_ : In m (cell m (fp + 16) + 4))
    (co7x6 : cell m (cell m (fp + 16) + 5) = cell m (fp + 65))
    (_ : In m (cell m (fp + 16) + 5))
    (co7x7 : cell m (fp + 66) = cell m (fp + 2) + 1)
    (co7x10 : cell m (cell m (fp + K) + 2) = cell m (fp + 66))
    (_ : In m (cell m (fp + K) + 2))
    (co7x11 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (co8x0 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (co8x1 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (co8x2 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6))
    (co8x3 : cell m (cell m (fp + K) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + K) + 7))
    (co8x4 : cell m (cell m (fp + K) + 8) = cell m (fp + 8))
    (_ : In m (cell m (fp + K) + 8))
    (co8x5 : cell m (cell m (fp + K) + 9) = cell m (fp + 9))
    (_ : In m (cell m (fp + K) + 9))
    (co8x6 : cell m (cell m (fp + K) + 10) = cell m (fp + 10))
    (_ : In m (cell m (fp + K) + 10)) :
    Body m sh K fp ∧ Inv m sh K (cell m (fp + K)) := by
  obtain ⟨r, lt, h2, e21, e22, -, -, e24, -, bo, hq, lq, -, bq⟩ :=
    round ok inv c0x0 c0x1 co co0x0 co0x1 co0x2 co0x5 co0x6 co0x7 co0x8 co0x9
  obtain ⟨-, -, -, h8, hf, ho, -, -⟩ := inv
  have e40 := WhirRounds.Listed.at hq lq h2 co4x0 co4x1
  have b16 : cell m (fp + 16) = cell m (fp + 6) + 3 * natToF r := by rw [co0x1, co0x0, h2]
  have e28 : cell m (fp + 28) = cell m (cell m (fp + 3) + natToF r) := by rw [← co1x0, co0x11, h2]
  have e44 : cell m (fp + 44) = cell m (cell m (fp + 5) + natToF r) := by rw [← co4x4, co4x3, h2]
  have p3 : cell m (cell m (fp + 6) + 3 * natToF r + 3) = natToF (sh.left (r + 1)) := by
    rw [← b16]
    exact co7x4.trans e22
  have p4 : cell m (cell m (fp + 6) + 3 * natToF r + 4) = cell m (fp + 30) := by
    rw [← b16]
    exact co7x5
  have p1 : cell m (cell m (fp + 6) + 3 * natToF r + 1) = cell m (fp + 18) := by
    rw [← b16]
    exact co0x3
  have pt : cell m (fp + 30) = cell m (fp + 18) + 5 * natToF (sh.folds.getD r 0) := by rw [co1x2, co1x1, e21]
  have wo : ∀ j < sh.oods.getD (r + 1) 0, Weight m (natToF (sh.left (r + 1)))
      (cell m (cell m (fp + 4) + natToF r) + 5 * natToF j) (cell m (fp + 30)) (cell m (fp + 26) + 5 * natToF j) := by
    obtain ⟨k, hk, hw⟩ := co2k
    rw [co2x0, co1x5, zero_add, e24] at hk
    intro j hj
    have := hw j (lt_of_lt_of_le hj (le_of_natToF (by unfold P; omega) hk.symm))
    simpa only [RoundOods.At, co1x5, zero_add, co1x6, co1x7, co1x8, co1x9, co1x10, e22, h2]
      using this
  have wq : ∀ j < sh.queries.getD r 0, WeightB m (natToF (sh.left (r + 1)))
      (cell m (cell m (cell m (fp + 5) + natToF r) + natToF j)) (cell m (fp + 30)) (cell m (fp + 42) + 5 * natToF j) := by
    obtain ⟨k, hk, hw⟩ := co5k
    rw [co5x2, co4x7, zero_add, e40] at hk
    intro j hj
    have := hw j (lt_of_lt_of_le hj (le_of_natToF (by unfold P; omega) hk.symm))
    simpa only [RoundQueries.At, co4x7, zero_add, co4x10, co5x1, co4x9, co5x0, e22, e44]
      using this
  obtain ⟨n1, hn1, e1, d1⟩ := co3k
  rw [co3x6, e24] at e1
  obtain rfl := natToF_inj (by unfold P; omega) (by unfold P; omega) e1
  rw [co3x5, co3x0, co3x3, co3x4] at d1
  obtain ⟨n2, hn2, e2, d2⟩ := co6k
  rw [co6x7, e40] at e2
  obtain rfl := natToF_inj (by unfold P; omega) (by unfold P; omega) e2
  rw [co6x6, co6x4, co6x5, co6x1, co0x10, e24] at d2
  refine ⟨⟨⟨r, lt, h2, cell m (fp + 26), cell m (fp + 42), p3, by rw [p4, p1]; exact pt,
      by rw [p4]; exact wo, by rw [p4]; exact wq, ?_⟩, co7x10.trans co7x7, fun c hc => ?_⟩,
    r + 1, lt, by rw [co7x10, co7x7, h2, natToF_succ], co8x4.trans h8, by rw [co8x3]; exact hf,
    by rw [co8x5]; exact ho, by rw [co8x6]; exact hq, ?_⟩
  · rw [← b16, co7x6, co7x3, co7x1, co7x2, co7x0, d1, d2, co0x4, e28]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [co8x2, co7x10, co7x7, h2,
      show cell m (fp + 6) + 3 * (natToF r + 1) = cell m (fp + 16) + 3 from by rw [b16]; ring]
    exact co7x4.trans e22

theorem spec (h : ∃ k, (∀ j < k, Body m sh K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit m sh K ((fun fp => cell m (fp + K))^[k] fp)) : Spec m sh K fp :=
  counts_spec (n := 8) (R := Turn m sh fp) (by decide)
    (fun g hc t => by
      unfold Turn at t ⊢
      rwa [hc 3 (by decide), hc 4 (by decide), hc 5 (by decide), hc 6 (by decide)] at t) h

end Carry

/-- **The opening's parameters are the code's**: the first round folds `first` variables and each
after it `sub`; the rounds are as many as leave `less` variables or fewer after the first, and
the final polynomial's variables are a count the tables have. -/
structure Opens (_ : List F → List F) (_ : List (ℕ × ℕ × ℕ × F)) (_ : F) (sh : Shape)
    (first less sub lo hi : ℕ) : Prop where
  ok : sh.Ok
  fits : first + less ≤ sh.vars ∧ sh.vars - first - less < 151
  small : sub < 10
  rounds : sh.rounds = (sh.vars - first - less + (sub - 1)) / sub
  folds : sh.folds = first :: List.replicate sh.rounds sub
  final : first + sub * sh.rounds + sh.left (sh.rounds + 1) = sh.vars
  bounds : lo ≤ sh.left (sh.rounds + 1) ∧ sh.left (sh.rounds + 1) < hi
  top : hi < P

namespace Open

/-! ## `whir_open`

The frame has the state at 2, the count of variables at 3, the rate at 4, the root at 5, the
points out of the domain of the commitment at 6, the powers they are taken with at 7 and the
claimed sum at 8. -/

variable (heights : List (ℕ × ℕ × ℕ × F)) (cut : F) (first less sub lo hi : ℕ) (sh : Shape)

def Loop (fp combs rands points stirs carry gr : F) : Prop :=
  cell m carry = cell m (fp + 2) ∧ cell m (carry + 1) = cell m (fp + 5)
    ∧ cell m (carry + 2) = cell m (fp + 8)
    ∧ cell m (carry + 3) = cell m (fp + 3) + cell m (fp + 4)
    ∧ cell m (gr + 2) = 0 ∧ cell m (gr + 3) = combs ∧ cell m (gr + 4) = rands
    ∧ cell m (gr + 5) = points ∧ cell m (gr + 6) = stirs ∧ cell m (gr + 7) = carry
    ∧ WhirRounds.Spec permute m heights cut sh WhirRounds.roundLink gr

def LastFold (carry rands gg : F) : Prop :=
  cell m (gg + 2) = cell m (carry + 4 * natToF sh.rounds)
    ∧ cell m (gg + 3) = natToF sub
    ∧ cell m (gg + 4) = cell m (carry + 4 * natToF sh.rounds + 2)
    ∧ GroundSumcheck.Spec permute m (sh.foldBits.getD sh.rounds 0) gg
    ∧ cell m (rands + natToF sh.rounds) = cell m (gg + 7)

def Coefficients (gg ge : F) : Prop :=
  cell m (ge + 2) = cell m (gg + 6)
    ∧ Received permute m ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) (cell m (ge + 2))
      (cell m (ge + 4)) (cell m (ge + 5))
    ∧ ∀ i, 5 * 2 ^ sh.left (sh.rounds + 1) ≤ i
      → i < 8 * ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8)
      → cell m (cell m (ge + 5) + natToF i) = 0

def Queries (rands stirs carry ge gs : F) : Prop :=
  cell m (gs + 2) = cell m (ge + 4)
    ∧ cell m (gs + 3) = natToF (sh.queries.getD sh.rounds 0)
    ∧ cell m (gs + 4) = 0 ∧ cell m (gs + 5) = natToF sub ∧ cell m (gs + 6) = natToF (2 ^ sub)
    ∧ cell m (gs + 7) = cell m (carry + 4 * natToF sh.rounds + 3)
    ∧ cell m (gs + 8) = cell m (carry + 4 * natToF sh.rounds + 1)
    ∧ cell m (gs + 9) = cell m (rands + natToF sh.rounds)
    ∧ cell m (gs + 10) = natToF (sh.queryBits.getD sh.rounds 0)
    ∧ Stir.Spec permute m heights gs
    ∧ cell m (stirs + natToF sh.rounds) = cell m (gs + 12)

def Evaluations (ge gs gf : F) : Prop :=
  cell m (gf + 2) = 0 ∧ cell m (gf + 3) = cell m (ge + 5)
    ∧ cell m (gf + 4) = cell m (gs + 13) ∧ cell m (gf + 5) = cell m (gs + 12)
    ∧ cell m (gf + 6) = natToF (sh.left (sh.rounds + 1))
    ∧ cell m (gf + 9) = natToF (sh.queries.getD sh.rounds 0)
    ∧ Finals.Spec m lo hi 0 gf

def LastSum (fp rands gg gs gp : F) : Prop :=
  cell m (gp + 2) = cell m (gs + 11)
    ∧ cell m (gp + 3) = natToF (sh.left (sh.rounds + 1))
    ∧ cell m (gp + 4) = cell m (gg + 8) ∧ PlainSumcheck.Spec permute m gp
    ∧ cell m (rands + natToF sh.rounds + 1) = cell m (gp + 6)
    ∧ cell m (fp + 9) = cell m (gp + 5) ∧ cell m (fp + 13) = cell m (gp + 7)

def Concatenation (fp rands starts gc gl : F) : Prop :=
  cell m starts = cell m (fp + 10)
    ∧ cell m (gc + 2) = 0 ∧ cell m (gc + 3) = rands ∧ Listed m sh.folds (cell m (gc + 4))
    ∧ cell m (gc + 6) = starts ∧ cell m (gc + 7) = natToF (sh.rounds + 1)
    ∧ Concat.Spec m 0 gc
    ∧ cell m (gl + 2) = 0 ∧ cell m (gl + 3) = rands
    ∧ cell m (gl + 4) = natToF (sh.left (sh.rounds + 1)) ∧ cell m (gl + 5) = natToF sh.rounds
    ∧ cell m (gl + 6) = cell m (starts + natToF sh.rounds + 1) ∧ Last.Spec m 0 gl

def OodSum (fp oodw sum go gd : F) : Prop :=
  cell m (go + 2) = 0 ∧ cell m (go + 3) = oodw ∧ cell m (go + 4) = cell m (fp + 10)
    ∧ cell m (go + 5) = natToF sh.vars ∧ cell m (go + 7) = cell m (fp + 6)
    ∧ cell m (go + 8) = natToF (sh.oods.getD 0 0) ∧ Oods.Spec m 0 go
    ∧ cell m (gd + 2) = oodw ∧ cell m (gd + 3) = cell m (fp + 7) ∧ cell m (gd + 4) = sum
    ∧ cell m (gd + 5) = natToF (sh.oods.getD 0 0) ∧ DotEE.Spec m gd

def Weights (fp combs points stirs sum weights gw : F) : Prop :=
  cell m weights = natToF sh.vars ∧ cell m (weights + 1) = cell m (fp + 10)
    ∧ cell m (weights + 2) = sum
    ∧ cell m (gw + 2) = 0 ∧ cell m (gw + 3) = combs ∧ cell m (gw + 4) = points
    ∧ cell m (gw + 5) = stirs ∧ cell m (gw + 6) = weights
    ∧ cell m (gw + 8) = natToF sh.rounds ∧ Carry.Spec m sh 0 gw
    ∧ cell m (fp + 11) = cell m (weights + 3 * natToF sh.rounds + 2)

/-- **What `whir_open` leaves.** There are the arrays, by round, of the powers, of the
sumchecks' challenges, of the points out of the domain and of the queries' points; the array
`carry` of states, roots, claimed sums and sizes of the domain; and a frame for each part, each
with what the part is asked and what it leaves:

* the rounds (`gr`), from the frame's state, root and claimed sum, on a domain of the size the
  count of variables and the rate make;
* the last folding's sumcheck (`gg`), from the state and the claimed sum the rounds leave;
* the final polynomial's coefficients, read from the transcript (`ge`);
* the last queries (`gs`), in the tree of the last root, and the final polynomial at each
  (`gf`);
* the last sumcheck (`gp`), over the final polynomial's variables: its state is the frame's at
  9 and its claimed sum the frame's at 13;
* the opening's point, at 10: the challenges of all the sumchecks, in order (`gc`, `gl`);
* the weights at it: of the commitment's points out of the domain (`go`), their dot product
  with the powers at 7 (`gd`), and the rounds' on top (`gw`), the sum at 11;
* the final polynomial at the last sumcheck's challenges, at 12. -/
def Spec (permute : List F → List F) (m : Memory) (heights : List (ℕ × ℕ × ℕ × F)) (cut : F)
    (first less sub lo hi : ℕ) (sh : Shape) (_ : Opens permute heights cut sh first less sub lo hi)
    (fp : F) : Prop :=
  let gr := cell m (fp + 45)
  let gs := cell m (fp + 67)
  ∃ combs rands points stirs carry starts oodw sum weights gg ge gf gp gc gl go gd gw : F,
    Loop permute m heights cut sh fp combs rands points stirs carry gr
    ∧ LastFold permute m sub sh carry rands gg
    ∧ Coefficients permute m sh gg ge
    ∧ Queries permute m heights sub sh rands stirs carry ge gs
    ∧ Evaluations m lo hi sh ge gs gf
    ∧ LastSum permute m sh fp rands gg gs gp
    ∧ Concatenation m sh fp rands starts gc gl
    ∧ OodSum m sh fp oodw sum go gd
    ∧ Weights m sh fp combs points stirs sum weights gw
    ∧ CoeffEval m (sh.left (sh.rounds + 1)) (cell m (ge + 5))
      (cell m (rands + natToF sh.rounds + 1)) (cell m (fp + 12))

variable {fp : F}

/-- What `div_ceil_dynamic` is asked: the count of variables after the first round, less `less`. -/
theorem asks {rate : ℕ}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (hnv : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (c0x0 : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (c0x1 : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (c0x4 : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2)) :
    (sh.vars - first - less < 151
        ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less))
      ∧ cell m (fp + 14) = natToF (sh.vars - first) := by
  have fits := op.fits
  have e14 := eq_natToF_sub (by omega) (hnv.symm.trans c0x0)
  exact ⟨⟨fits.2, c0x4.trans (eq_natToF_sub (by omega) (e14.symm.trans c0x1))⟩, e14⟩

/-- What the loop of rounds is asked: the first round, and the lists of the parameters. -/
theorem asks1 {rate : ℕ} {K₁ : F}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (c0p :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (c0k : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (c1x0 : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (c1x1 : cell m (fp + 18) = natToF sub * cell m (fp + 17))
    (c1x2 : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (c1t : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (c2t : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (c3k : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (c4x0 : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (c4t : Listed m sh.foldBits (cell m (fp + 30)))
    (c5x0 : cell m (fp + 34) = cell m (fp + 17) + 1)
    (c5x1 : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (c5x4 : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (c5x5 : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (c5x7 : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (c5k : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (_ : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (_ : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (c6x9 : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (c7x3 : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (c7x4 : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (c7x5 : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (c7x6 : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (c7x7 : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (c7x8 : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13)) :
    (∃ r, r ≤ sh.rounds ∧ cell m (cell m (fp + 45) + 2) = natToF r
        ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds
        ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8))
        ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9))
        ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11))
        ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12))
        ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13)))
      ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35))
      ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)) := by
  have e17 : cell m (fp + 17) = natToF sh.rounds := by rw [← c1x0, c0k, op.rounds]
  have fin := op.final
  have rl := op.ok.rounds
  have e19 : cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)) := by
    rw [c0p.2, c1x1, e17, ← natToF_mul] at c1x2
    rw [eq_natToF_sub (by omega) c1x2]
    congr 1
    omega
  have hf : Listed m sh.folds (cell m (fp + 35)) := by
    obtain ⟨k, hk, hv⟩ := c5k
    rw [c5x7, c5x4, c5x0, e17, add_comm] at hk
    have le : sh.rounds ≤ k := le_of_natToF (by unfold P; omega) (add_left_cancel hk).symm
    rw [op.folds]
    intro i hl
    rcases i with _ | j
    · rw [show natToF 0 = (0 : F) from rfl, add_zero]
      exact c5x1
    · simp only [List.length_cons, List.length_replicate] at hl
      have := hv j (by omega)
      rw [c5x5, c5x4, add_comm (1 : F), natToF_succ] at this
      simpa only [List.getElem_cons_succ, List.getElem_replicate] using this
  refine ⟨⟨0, Nat.zero_le _, c6x9, c7x5.trans e17, by rw [c7x3]; exact hf, by rw [c7x4]; exact c4t,
    by rw [c7x6, ← c4x0]; exact c3k, by rw [c7x7]; exact c1t, by rw [c7x8]; exact c2t⟩, e17, hf,
    e19⟩

/-- The bits of the last folding's proof of work are the list's. -/
theorem asks2 {rate : ℕ} {K₁ K₂ : F}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (_ :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (_ : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : cell m (fp + 18) = natToF sub * cell m (fp + 17))
    (_ : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (_ : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (_ : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (_ : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (_ : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (c4t : Listed m sh.foldBits (cell m (fp + 30)))
    (_ : cell m (fp + 34) = cell m (fp + 17) + 1)
    (_ : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (_ : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (_ : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (_ : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (_ : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (_ : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (_ : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (_ : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (_ : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (_ : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13))
    (c7p :  (∃ r ≤ sh.rounds, cell m (cell m (fp + 45) + 2) = natToF r ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8)) ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9)) ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11)) ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12)) ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13))) ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35)) ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)))
    (_ : WhirRounds.Spec permute m heights cut sh K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = cell m (fp + 43) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 46)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46)))
    (_ : cell m (cell m (fp + 46) + 1) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 1))
    (_ : cell m (cell m (fp + 46) + 2) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 3))
    (c8x5 : cell m (fp + 51) = cell m (fp + 30) + cell m (fp + 17))
    (c8x6 : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (_ : cell m (cell m (fp + 55) + 2) = cell m (fp + 47))
    (_ : In m (cell m (fp + 55) + 2))
    (_ : cell m (cell m (fp + 55) + 3) = natToF sub)
    (_ : In m (cell m (fp + 55) + 3))
    (_ : cell m (cell m (fp + 55) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 55) + 4))
    (c9x0 : cell m (cell m (fp + 55) + 5) = cell m (fp + 52))
    (_ : In m (cell m (fp + 55) + 5)) :
    sh.foldBits.getD sh.rounds 0 < 31
      ∧ cell m (cell m (fp + 55) + 5) = natToF (sh.foldBits.getD sh.rounds 0) := by
  have lfb := op.ok.foldBits.1
  have b := op.ok.foldBits.2 _ (List.getElem_mem lfb)
  rw [← List.getD_eq_getElem _ 0 lfb] at b
  exact ⟨b, c9x0.trans (WhirRounds.Listed.at c4t lfb c7p.2.1 c8x5 c8x6)⟩

/-- The count of the final polynomial's variables is one the table of counts read has. -/
theorem asks3 {rate : ℕ} {K₁ K₂ : F}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (_ :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (_ : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : cell m (fp + 18) = natToF sub * cell m (fp + 17))
    (_ : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (_ : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (_ : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (_ : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (_ : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (_ : Listed m sh.foldBits (cell m (fp + 30)))
    (_ : cell m (fp + 34) = cell m (fp + 17) + 1)
    (_ : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (_ : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (_ : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (_ : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (_ : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (_ : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (_ : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (_ : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (_ : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (_ : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13))
    (c7p :  (∃ r ≤ sh.rounds, cell m (cell m (fp + 45) + 2) = natToF r ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8)) ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9)) ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11)) ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12)) ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13))) ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35)) ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)))
    (_ : WhirRounds.Spec permute m heights cut sh K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = cell m (fp + 43) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 46)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46)))
    (_ : cell m (cell m (fp + 46) + 1) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 1))
    (_ : cell m (cell m (fp + 46) + 2) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 3))
    (_ : cell m (fp + 51) = cell m (fp + 30) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (_ : cell m (cell m (fp + 55) + 2) = cell m (fp + 47))
    (_ : In m (cell m (fp + 55) + 2))
    (_ : cell m (cell m (fp + 55) + 3) = natToF sub)
    (_ : In m (cell m (fp + 55) + 3))
    (_ : cell m (cell m (fp + 55) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 55) + 4))
    (_ : cell m (cell m (fp + 55) + 5) = cell m (fp + 52))
    (_ : In m (cell m (fp + 55) + 5))
    (_ :  sh.foldBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 55) + 5) = natToF (sh.foldBits.getD sh.rounds 0))
    (_ : GroundSumcheck.Spec permute m (sh.foldBits.getD sh.rounds 0) (cell m (fp + 55)))
    (_ : cell m (cell m (fp + 55) + 6) = cell m (fp + 53))
    (_ : In m (cell m (fp + 55) + 6))
    (_ : cell m (cell m (fp + 55) + 7) = cell m (fp + 56))
    (_ : In m (cell m (fp + 55) + 7))
    (_ : cell m (cell m (fp + 55) + 8) = cell m (fp + 54))
    (_ : In m (cell m (fp + 55) + 8))
    (_ : cell m (fp + 57) = cell m (fp + 38) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 56))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (cell m (fp + 59) + 2) = cell m (fp + 53))
    (_ : In m (cell m (fp + 59) + 2))
    (c10x8 : cell m (cell m (fp + 59) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 59) + 3)) :
    lo ≤ sh.left (sh.rounds + 1) ∧ sh.left (sh.rounds + 1) < hi
      ∧ cell m (cell m (fp + 59) + 3) = natToF (sh.left (sh.rounds + 1)) := by
  exact ⟨op.bounds.1, op.bounds.2, c10x8.trans c7p.2.2.2⟩

/-- What the last queries are asked: the bits of their proof of work, and the count of variables folded. -/
theorem asks4 {rate : ℕ} {K₁ K₂ : F}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (_ :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (_ : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : cell m (fp + 18) = natToF sub * cell m (fp + 17))
    (_ : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (_ : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (c2t : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (_ : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (_ : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (_ : Listed m sh.foldBits (cell m (fp + 30)))
    (_ : cell m (fp + 34) = cell m (fp + 17) + 1)
    (_ : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (_ : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (_ : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (_ : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (_ : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (_ : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (_ : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (_ : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (_ : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (_ : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13))
    (c7p :  (∃ r ≤ sh.rounds, cell m (cell m (fp + 45) + 2) = natToF r ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8)) ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9)) ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11)) ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12)) ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13))) ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35)) ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)))
    (_ : WhirRounds.Spec permute m heights cut sh K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = cell m (fp + 43) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 46)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46)))
    (_ : cell m (cell m (fp + 46) + 1) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 1))
    (_ : cell m (cell m (fp + 46) + 2) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 3))
    (_ : cell m (fp + 51) = cell m (fp + 30) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (_ : cell m (cell m (fp + 55) + 2) = cell m (fp + 47))
    (_ : In m (cell m (fp + 55) + 2))
    (_ : cell m (cell m (fp + 55) + 3) = natToF sub)
    (_ : In m (cell m (fp + 55) + 3))
    (_ : cell m (cell m (fp + 55) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 55) + 4))
    (_ : cell m (cell m (fp + 55) + 5) = cell m (fp + 52))
    (_ : In m (cell m (fp + 55) + 5))
    (_ :  sh.foldBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 55) + 5) = natToF (sh.foldBits.getD sh.rounds 0))
    (_ : GroundSumcheck.Spec permute m (sh.foldBits.getD sh.rounds 0) (cell m (fp + 55)))
    (_ : cell m (cell m (fp + 55) + 6) = cell m (fp + 53))
    (_ : In m (cell m (fp + 55) + 6))
    (_ : cell m (cell m (fp + 55) + 7) = cell m (fp + 56))
    (_ : In m (cell m (fp + 55) + 7))
    (_ : cell m (cell m (fp + 55) + 8) = cell m (fp + 54))
    (_ : In m (cell m (fp + 55) + 8))
    (_ : cell m (fp + 57) = cell m (fp + 38) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 56))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (cell m (fp + 59) + 2) = cell m (fp + 53))
    (_ : In m (cell m (fp + 59) + 2))
    (_ : cell m (cell m (fp + 59) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 59) + 3))
    (_ :  3 ≤ sh.left (sh.rounds + 1) ∧ sh.left (sh.rounds + 1) < 4 ∧ cell m (cell m (fp + 59) + 3) = natToF (sh.left (sh.rounds + 1)))
    (_ :  Received permute m ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) (cell m (cell m (fp + 59) + 2)) (cell m (cell m (fp + 59) + 4)) (cell m (cell m (fp + 59) + 5)) ∧ ∀ (i : ℕ), 5 * 2 ^ sh.left (sh.rounds + 1) ≤ i → i < 8 * ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) → cell m (cell m (cell m (fp + 59) + 5) + natToF i) = 0)
    (_ : cell m (cell m (fp + 59) + 4) = cell m (fp + 58))
    (_ : In m (cell m (fp + 59) + 4))
    (_ : cell m (cell m (fp + 59) + 5) = cell m (fp + 60))
    (_ : In m (cell m (fp + 59) + 5))
    (_ : cell m (fp + 61) = cell m (fp + 20) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 61)) = cell m (fp + 62))
    (_ : In m (cell m (fp + 61)))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 63))
    (_ : In m (cell m (fp + 57)))
    (c11x5 : cell m (fp + 64) = cell m (fp + 24) + cell m (fp + 17))
    (c11x6 : cell m (cell m (fp + 64)) = cell m (fp + 65))
    (_ : In m (cell m (fp + 64)))
    (_ : cell m (cell m (fp + 67) + 2) = cell m (fp + 58))
    (_ : In m (cell m (fp + 67) + 2))
    (_ : cell m (cell m (fp + 67) + 3) = cell m (fp + 62))
    (_ : In m (cell m (fp + 67) + 3))
    (_ : cell m (cell m (fp + 67) + 4) = 0)
    (_ : In m (cell m (fp + 67) + 4))
    (c12x0 : cell m (cell m (fp + 67) + 5) = natToF sub)
    (_ : In m (cell m (fp + 67) + 5))
    (c12x1 : cell m (cell m (fp + 67) + 6) = natToF (2 ^ sub))
    (_ : In m (cell m (fp + 67) + 6))
    (_ : cell m (cell m (fp + 67) + 7) = cell m (fp + 50))
    (_ : In m (cell m (fp + 67) + 7))
    (_ : cell m (cell m (fp + 67) + 8) = cell m (fp + 48))
    (_ : In m (cell m (fp + 67) + 8))
    (_ : cell m (cell m (fp + 67) + 9) = cell m (fp + 63))
    (_ : In m (cell m (fp + 67) + 9))
    (c12x5 : cell m (cell m (fp + 67) + 10) = cell m (fp + 65))
    (_ : In m (cell m (fp + 67) + 10)) :
    sh.queryBits.getD sh.rounds 0 < 31
      ∧ cell m (cell m (fp + 67) + 10) = natToF (sh.queryBits.getD sh.rounds 0)
      ∧ sub < 10 ∧ cell m (cell m (fp + 67) + 5) = natToF sub
      ∧ (cell m (cell m (fp + 67) + 6) = 512
        ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 67) + 6) = natToF k) := by
  have lqb := op.ok.queryBits.1
  have b := op.ok.queryBits.2 _ (List.getElem_mem lqb)
  rw [← List.getD_eq_getElem _ 0 lqb] at b
  refine ⟨b, c12x5.trans (WhirRounds.Listed.at c2t lqb c7p.2.1 c11x5 c11x6), op.small, c12x0, ?_⟩
  rw [c12x1]
  exact WhirRounds.pow_count op.small

/-- The count of the final polynomial's variables is one the loop of the last queries takes. -/
theorem asks5 {rate : ℕ} {K₁ K₂ : F}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (_ :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (_ : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : cell m (fp + 18) = natToF sub * cell m (fp + 17))
    (_ : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (_ : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (_ : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (_ : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (_ : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (_ : Listed m sh.foldBits (cell m (fp + 30)))
    (_ : cell m (fp + 34) = cell m (fp + 17) + 1)
    (_ : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (_ : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (_ : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (_ : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (_ : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (_ : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (_ : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (_ : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (_ : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (_ : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13))
    (c7p :  (∃ r ≤ sh.rounds, cell m (cell m (fp + 45) + 2) = natToF r ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8)) ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9)) ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11)) ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12)) ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13))) ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35)) ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)))
    (_ : WhirRounds.Spec permute m heights cut sh K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = cell m (fp + 43) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 46)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46)))
    (_ : cell m (cell m (fp + 46) + 1) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 1))
    (_ : cell m (cell m (fp + 46) + 2) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 3))
    (_ : cell m (fp + 51) = cell m (fp + 30) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (_ : cell m (cell m (fp + 55) + 2) = cell m (fp + 47))
    (_ : In m (cell m (fp + 55) + 2))
    (_ : cell m (cell m (fp + 55) + 3) = natToF sub)
    (_ : In m (cell m (fp + 55) + 3))
    (_ : cell m (cell m (fp + 55) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 55) + 4))
    (_ : cell m (cell m (fp + 55) + 5) = cell m (fp + 52))
    (_ : In m (cell m (fp + 55) + 5))
    (_ :  sh.foldBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 55) + 5) = natToF (sh.foldBits.getD sh.rounds 0))
    (_ : GroundSumcheck.Spec permute m (sh.foldBits.getD sh.rounds 0) (cell m (fp + 55)))
    (_ : cell m (cell m (fp + 55) + 6) = cell m (fp + 53))
    (_ : In m (cell m (fp + 55) + 6))
    (_ : cell m (cell m (fp + 55) + 7) = cell m (fp + 56))
    (_ : In m (cell m (fp + 55) + 7))
    (_ : cell m (cell m (fp + 55) + 8) = cell m (fp + 54))
    (_ : In m (cell m (fp + 55) + 8))
    (_ : cell m (fp + 57) = cell m (fp + 38) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 56))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (cell m (fp + 59) + 2) = cell m (fp + 53))
    (_ : In m (cell m (fp + 59) + 2))
    (_ : cell m (cell m (fp + 59) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 59) + 3))
    (_ :  3 ≤ sh.left (sh.rounds + 1) ∧ sh.left (sh.rounds + 1) < 4 ∧ cell m (cell m (fp + 59) + 3) = natToF (sh.left (sh.rounds + 1)))
    (_ :  Received permute m ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) (cell m (cell m (fp + 59) + 2)) (cell m (cell m (fp + 59) + 4)) (cell m (cell m (fp + 59) + 5)) ∧ ∀ (i : ℕ), 5 * 2 ^ sh.left (sh.rounds + 1) ≤ i → i < 8 * ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) → cell m (cell m (cell m (fp + 59) + 5) + natToF i) = 0)
    (_ : cell m (cell m (fp + 59) + 4) = cell m (fp + 58))
    (_ : In m (cell m (fp + 59) + 4))
    (_ : cell m (cell m (fp + 59) + 5) = cell m (fp + 60))
    (_ : In m (cell m (fp + 59) + 5))
    (_ : cell m (fp + 61) = cell m (fp + 20) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 61)) = cell m (fp + 62))
    (_ : In m (cell m (fp + 61)))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 63))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (fp + 64) = cell m (fp + 24) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 64)) = cell m (fp + 65))
    (_ : In m (cell m (fp + 64)))
    (_ : cell m (cell m (fp + 67) + 2) = cell m (fp + 58))
    (_ : In m (cell m (fp + 67) + 2))
    (_ : cell m (cell m (fp + 67) + 3) = cell m (fp + 62))
    (_ : In m (cell m (fp + 67) + 3))
    (_ : cell m (cell m (fp + 67) + 4) = 0)
    (_ : In m (cell m (fp + 67) + 4))
    (_ : cell m (cell m (fp + 67) + 5) = natToF sub)
    (_ : In m (cell m (fp + 67) + 5))
    (_ : cell m (cell m (fp + 67) + 6) = natToF (2 ^ sub))
    (_ : In m (cell m (fp + 67) + 6))
    (_ : cell m (cell m (fp + 67) + 7) = cell m (fp + 50))
    (_ : In m (cell m (fp + 67) + 7))
    (_ : cell m (cell m (fp + 67) + 8) = cell m (fp + 48))
    (_ : In m (cell m (fp + 67) + 8))
    (_ : cell m (cell m (fp + 67) + 9) = cell m (fp + 63))
    (_ : In m (cell m (fp + 67) + 9))
    (_ : cell m (cell m (fp + 67) + 10) = cell m (fp + 65))
    (_ : In m (cell m (fp + 67) + 10))
    (_ :  sh.queryBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 67) + 10) = natToF (sh.queryBits.getD sh.rounds 0) ∧ 4 < 10 ∧ cell m (cell m (fp + 67) + 5) = natToF 4 ∧ (cell m (cell m (fp + 67) + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 67) + 6) = natToF k))
    (_ : Stir.Spec permute m heights (cell m (fp + 67)))
    (_ : cell m (cell m (fp + 67) + 11) = cell m (fp + 66))
    (_ : In m (cell m (fp + 67) + 11))
    (_ : cell m (cell m (fp + 67) + 12) = cell m (fp + 68))
    (_ : In m (cell m (fp + 67) + 12))
    (_ : cell m (cell m (fp + 67) + 13) = cell m (fp + 69))
    (_ : In m (cell m (fp + 67) + 13))
    (_ : cell m (fp + 70) = cell m (fp + 40) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 68))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 71))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 72) + 2) = 0)
    (_ : In m (cell m (fp + 72) + 2))
    (_ : cell m (cell m (fp + 72) + 3) = cell m (fp + 60))
    (_ : In m (cell m (fp + 72) + 3))
    (_ : cell m (cell m (fp + 72) + 4) = cell m (fp + 69))
    (_ : In m (cell m (fp + 72) + 4))
    (_ : cell m (cell m (fp + 72) + 5) = cell m (fp + 71))
    (_ : In m (cell m (fp + 72) + 5))
    (c14x0 : cell m (cell m (fp + 72) + 6) = cell m (fp + 19))
    (_ : In m (cell m (fp + 72) + 6))
    (_ : cell m (cell m (fp + 72) + 7) = cell m (fp + 17))
    (_ : In m (cell m (fp + 72) + 7))
    (_ : cell m (cell m (fp + 72) + 8) = cell m (fp + 20))
    (_ : In m (cell m (fp + 72) + 8))
    (_ : cell m (cell m (fp + 72) + 9) = cell m (fp + 62))
    (_ : In m (cell m (fp + 72) + 9)) :
    ∃ k, lo ≤ k ∧ k < hi ∧ cell m (cell m (fp + 72) + 6) = natToF k := by
  exact ⟨_, op.bounds.1, op.bounds.2, c14x0.trans c7p.2.2.2⟩

/-- The count of variables is one the loop of the commitment's points out of the domain takes. -/
theorem asks6 {rate : ℕ} {K₁ K₂ K₃ K₄ K₅ : F}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (hnv : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (_ :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (_ : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : cell m (fp + 18) = natToF sub * cell m (fp + 17))
    (_ : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (_ : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (_ : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (_ : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (_ : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (_ : Listed m sh.foldBits (cell m (fp + 30)))
    (_ : cell m (fp + 34) = cell m (fp + 17) + 1)
    (_ : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (_ : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (_ : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (_ : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (_ : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (_ : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (_ : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (_ : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (_ : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (_ : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13))
    (c7p :  (∃ r ≤ sh.rounds, cell m (cell m (fp + 45) + 2) = natToF r ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8)) ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9)) ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11)) ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12)) ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13))) ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35)) ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)))
    (_ : WhirRounds.Spec permute m heights cut sh K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = cell m (fp + 43) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 46)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46)))
    (_ : cell m (cell m (fp + 46) + 1) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 1))
    (_ : cell m (cell m (fp + 46) + 2) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 3))
    (_ : cell m (fp + 51) = cell m (fp + 30) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (_ : cell m (cell m (fp + 55) + 2) = cell m (fp + 47))
    (_ : In m (cell m (fp + 55) + 2))
    (_ : cell m (cell m (fp + 55) + 3) = natToF sub)
    (_ : In m (cell m (fp + 55) + 3))
    (_ : cell m (cell m (fp + 55) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 55) + 4))
    (_ : cell m (cell m (fp + 55) + 5) = cell m (fp + 52))
    (_ : In m (cell m (fp + 55) + 5))
    (_ :  sh.foldBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 55) + 5) = natToF (sh.foldBits.getD sh.rounds 0))
    (_ : GroundSumcheck.Spec permute m (sh.foldBits.getD sh.rounds 0) (cell m (fp + 55)))
    (_ : cell m (cell m (fp + 55) + 6) = cell m (fp + 53))
    (_ : In m (cell m (fp + 55) + 6))
    (_ : cell m (cell m (fp + 55) + 7) = cell m (fp + 56))
    (_ : In m (cell m (fp + 55) + 7))
    (_ : cell m (cell m (fp + 55) + 8) = cell m (fp + 54))
    (_ : In m (cell m (fp + 55) + 8))
    (_ : cell m (fp + 57) = cell m (fp + 38) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 56))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (cell m (fp + 59) + 2) = cell m (fp + 53))
    (_ : In m (cell m (fp + 59) + 2))
    (_ : cell m (cell m (fp + 59) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 59) + 3))
    (_ :  3 ≤ sh.left (sh.rounds + 1) ∧ sh.left (sh.rounds + 1) < 4 ∧ cell m (cell m (fp + 59) + 3) = natToF (sh.left (sh.rounds + 1)))
    (_ :  Received permute m ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) (cell m (cell m (fp + 59) + 2)) (cell m (cell m (fp + 59) + 4)) (cell m (cell m (fp + 59) + 5)) ∧ ∀ (i : ℕ), 5 * 2 ^ sh.left (sh.rounds + 1) ≤ i → i < 8 * ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) → cell m (cell m (cell m (fp + 59) + 5) + natToF i) = 0)
    (_ : cell m (cell m (fp + 59) + 4) = cell m (fp + 58))
    (_ : In m (cell m (fp + 59) + 4))
    (_ : cell m (cell m (fp + 59) + 5) = cell m (fp + 60))
    (_ : In m (cell m (fp + 59) + 5))
    (_ : cell m (fp + 61) = cell m (fp + 20) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 61)) = cell m (fp + 62))
    (_ : In m (cell m (fp + 61)))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 63))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (fp + 64) = cell m (fp + 24) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 64)) = cell m (fp + 65))
    (_ : In m (cell m (fp + 64)))
    (_ : cell m (cell m (fp + 67) + 2) = cell m (fp + 58))
    (_ : In m (cell m (fp + 67) + 2))
    (_ : cell m (cell m (fp + 67) + 3) = cell m (fp + 62))
    (_ : In m (cell m (fp + 67) + 3))
    (_ : cell m (cell m (fp + 67) + 4) = 0)
    (_ : In m (cell m (fp + 67) + 4))
    (_ : cell m (cell m (fp + 67) + 5) = natToF sub)
    (_ : In m (cell m (fp + 67) + 5))
    (_ : cell m (cell m (fp + 67) + 6) = natToF (2 ^ sub))
    (_ : In m (cell m (fp + 67) + 6))
    (_ : cell m (cell m (fp + 67) + 7) = cell m (fp + 50))
    (_ : In m (cell m (fp + 67) + 7))
    (_ : cell m (cell m (fp + 67) + 8) = cell m (fp + 48))
    (_ : In m (cell m (fp + 67) + 8))
    (_ : cell m (cell m (fp + 67) + 9) = cell m (fp + 63))
    (_ : In m (cell m (fp + 67) + 9))
    (_ : cell m (cell m (fp + 67) + 10) = cell m (fp + 65))
    (_ : In m (cell m (fp + 67) + 10))
    (_ :  sh.queryBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 67) + 10) = natToF (sh.queryBits.getD sh.rounds 0) ∧ 4 < 10 ∧ cell m (cell m (fp + 67) + 5) = natToF 4 ∧ (cell m (cell m (fp + 67) + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 67) + 6) = natToF k))
    (_ : Stir.Spec permute m heights (cell m (fp + 67)))
    (_ : cell m (cell m (fp + 67) + 11) = cell m (fp + 66))
    (_ : In m (cell m (fp + 67) + 11))
    (_ : cell m (cell m (fp + 67) + 12) = cell m (fp + 68))
    (_ : In m (cell m (fp + 67) + 12))
    (_ : cell m (cell m (fp + 67) + 13) = cell m (fp + 69))
    (_ : In m (cell m (fp + 67) + 13))
    (_ : cell m (fp + 70) = cell m (fp + 40) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 68))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 71))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 72) + 2) = 0)
    (_ : In m (cell m (fp + 72) + 2))
    (_ : cell m (cell m (fp + 72) + 3) = cell m (fp + 60))
    (_ : In m (cell m (fp + 72) + 3))
    (_ : cell m (cell m (fp + 72) + 4) = cell m (fp + 69))
    (_ : In m (cell m (fp + 72) + 4))
    (_ : cell m (cell m (fp + 72) + 5) = cell m (fp + 71))
    (_ : In m (cell m (fp + 72) + 5))
    (_ : cell m (cell m (fp + 72) + 6) = cell m (fp + 19))
    (_ : In m (cell m (fp + 72) + 6))
    (_ : cell m (cell m (fp + 72) + 7) = cell m (fp + 17))
    (_ : In m (cell m (fp + 72) + 7))
    (_ : cell m (cell m (fp + 72) + 8) = cell m (fp + 20))
    (_ : In m (cell m (fp + 72) + 8))
    (_ : cell m (cell m (fp + 72) + 9) = cell m (fp + 62))
    (_ : In m (cell m (fp + 72) + 9))
    (c14p : ∃ k, lo ≤ k ∧ k < hi ∧ cell m (cell m (fp + 72) + 6) = natToF k)
    (_ : Finals.Spec m lo hi K₃ (cell m (fp + 72)))
    (_ : cell m (cell m (fp + 73) + 2) = cell m (fp + 66))
    (_ : In m (cell m (fp + 73) + 2))
    (_ : cell m (cell m (fp + 73) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 73) + 3))
    (_ : cell m (cell m (fp + 73) + 4) = cell m (fp + 54))
    (_ : In m (cell m (fp + 73) + 4))
    (_ : PlainSumcheck.Spec permute m (cell m (fp + 73)))
    (_ : cell m (cell m (fp + 73) + 5) = cell m (fp + 9))
    (_ : In m (cell m (fp + 73) + 5))
    (_ : cell m (cell m (fp + 73) + 6) = cell m (fp + 74))
    (_ : In m (cell m (fp + 73) + 6))
    (_ : cell m (cell m (fp + 73) + 7) = cell m (fp + 13))
    (_ : In m (cell m (fp + 73) + 7))
    (_ : cell m (cell m (fp + 57) + 1) = cell m (fp + 74))
    (_ : In m (cell m (fp + 57) + 1))
    (_ : cell m (fp + 75) = 5 * cell m (fp + 3))
    (_ : cell m (cell m (fp + 76)) = cell m (fp + 10))
    (_ : In m (cell m (fp + 76)))
    (_ : cell m (cell m (fp + 77) + 2) = 0)
    (_ : In m (cell m (fp + 77) + 2))
    (_ : cell m (cell m (fp + 77) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 77) + 3))
    (_ : cell m (cell m (fp + 77) + 4) = cell m (fp + 35))
    (_ : In m (cell m (fp + 77) + 4))
    (_ : cell m (cell m (fp + 77) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 77) + 5))
    (_ : cell m (cell m (fp + 77) + 6) = cell m (fp + 76))
    (_ : In m (cell m (fp + 77) + 6))
    (_ : cell m (cell m (fp + 77) + 7) = cell m (fp + 34))
    (_ : In m (cell m (fp + 77) + 7))
    (_ : Concat.Spec m K₄ (cell m (fp + 77)))
    (_ : cell m (fp + 79) = cell m (fp + 76) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 79) + 1) = cell m (fp + 78))
    (_ : In m (cell m (fp + 79) + 1))
    (_ : cell m (cell m (fp + 80) + 2) = 0)
    (_ : In m (cell m (fp + 80) + 2))
    (_ : cell m (cell m (fp + 80) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 80) + 3))
    (_ : cell m (cell m (fp + 80) + 4) = cell m (fp + 19))
    (_ : In m (cell m (fp + 80) + 4))
    (_ : cell m (cell m (fp + 80) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 80) + 5))
    (_ : cell m (cell m (fp + 80) + 6) = cell m (fp + 78))
    (_ : In m (cell m (fp + 80) + 6))
    (_ : Last.Spec m K₅ (cell m (fp + 80)))
    (_ : cell m (cell m (fp + 29)) = cell m (fp + 81))
    (_ : In m (cell m (fp + 29)))
    (_ : cell m (fp + 82) = 5 * cell m (fp + 81))
    (_ : cell m (cell m (fp + 84) + 2) = 0)
    (_ : In m (cell m (fp + 84) + 2))
    (_ : cell m (cell m (fp + 84) + 3) = cell m (fp + 83))
    (_ : In m (cell m (fp + 84) + 3))
    (_ : cell m (cell m (fp + 84) + 4) = cell m (fp + 10))
    (_ : In m (cell m (fp + 84) + 4))
    (c19x7 : cell m (cell m (fp + 84) + 5) = cell m (fp + 3))
    (_ : In m (cell m (fp + 84) + 5))
    (_ : cell m (cell m (fp + 84) + 6) = cell m (fp + 29))
    (_ : In m (cell m (fp + 84) + 6))
    (_ : cell m (cell m (fp + 84) + 7) = cell m (fp + 6))
    (_ : In m (cell m (fp + 84) + 7))
    (_ : cell m (cell m (fp + 84) + 8) = cell m (fp + 81))
    (_ : In m (cell m (fp + 84) + 8)) :
    ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 84) + 5) = natToF k := by
  have v := op.ok.vars
  have pos := v.2 0 (Nat.zero_le _)
  simp only [List.take_zero, List.sum_nil] at pos
  exact ⟨sh.vars, pos, by omega, c19x7.trans hnv⟩

/-- The count of the commitment's points out of the domain is one the dot product takes. -/
theorem asks7 {rate : ℕ} {K₁ K₂ K₃ K₄ K₅ K₆ : F}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (_ :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (_ : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : cell m (fp + 18) = natToF sub * cell m (fp + 17))
    (_ : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (_ : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (_ : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (c3k : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (c4x0 : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (_ : Listed m sh.foldBits (cell m (fp + 30)))
    (_ : cell m (fp + 34) = cell m (fp + 17) + 1)
    (_ : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (_ : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (_ : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (_ : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (_ : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (_ : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (_ : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (_ : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (_ : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (_ : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13))
    (c7p :  (∃ r ≤ sh.rounds, cell m (cell m (fp + 45) + 2) = natToF r ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8)) ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9)) ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11)) ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12)) ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13))) ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35)) ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)))
    (_ : WhirRounds.Spec permute m heights cut sh K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = cell m (fp + 43) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 46)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46)))
    (_ : cell m (cell m (fp + 46) + 1) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 1))
    (_ : cell m (cell m (fp + 46) + 2) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 3))
    (_ : cell m (fp + 51) = cell m (fp + 30) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (_ : cell m (cell m (fp + 55) + 2) = cell m (fp + 47))
    (_ : In m (cell m (fp + 55) + 2))
    (_ : cell m (cell m (fp + 55) + 3) = natToF sub)
    (_ : In m (cell m (fp + 55) + 3))
    (_ : cell m (cell m (fp + 55) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 55) + 4))
    (_ : cell m (cell m (fp + 55) + 5) = cell m (fp + 52))
    (_ : In m (cell m (fp + 55) + 5))
    (_ :  sh.foldBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 55) + 5) = natToF (sh.foldBits.getD sh.rounds 0))
    (_ : GroundSumcheck.Spec permute m (sh.foldBits.getD sh.rounds 0) (cell m (fp + 55)))
    (_ : cell m (cell m (fp + 55) + 6) = cell m (fp + 53))
    (_ : In m (cell m (fp + 55) + 6))
    (_ : cell m (cell m (fp + 55) + 7) = cell m (fp + 56))
    (_ : In m (cell m (fp + 55) + 7))
    (_ : cell m (cell m (fp + 55) + 8) = cell m (fp + 54))
    (_ : In m (cell m (fp + 55) + 8))
    (_ : cell m (fp + 57) = cell m (fp + 38) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 56))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (cell m (fp + 59) + 2) = cell m (fp + 53))
    (_ : In m (cell m (fp + 59) + 2))
    (_ : cell m (cell m (fp + 59) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 59) + 3))
    (_ :  3 ≤ sh.left (sh.rounds + 1) ∧ sh.left (sh.rounds + 1) < 4 ∧ cell m (cell m (fp + 59) + 3) = natToF (sh.left (sh.rounds + 1)))
    (_ :  Received permute m ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) (cell m (cell m (fp + 59) + 2)) (cell m (cell m (fp + 59) + 4)) (cell m (cell m (fp + 59) + 5)) ∧ ∀ (i : ℕ), 5 * 2 ^ sh.left (sh.rounds + 1) ≤ i → i < 8 * ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) → cell m (cell m (cell m (fp + 59) + 5) + natToF i) = 0)
    (_ : cell m (cell m (fp + 59) + 4) = cell m (fp + 58))
    (_ : In m (cell m (fp + 59) + 4))
    (_ : cell m (cell m (fp + 59) + 5) = cell m (fp + 60))
    (_ : In m (cell m (fp + 59) + 5))
    (_ : cell m (fp + 61) = cell m (fp + 20) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 61)) = cell m (fp + 62))
    (_ : In m (cell m (fp + 61)))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 63))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (fp + 64) = cell m (fp + 24) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 64)) = cell m (fp + 65))
    (_ : In m (cell m (fp + 64)))
    (_ : cell m (cell m (fp + 67) + 2) = cell m (fp + 58))
    (_ : In m (cell m (fp + 67) + 2))
    (_ : cell m (cell m (fp + 67) + 3) = cell m (fp + 62))
    (_ : In m (cell m (fp + 67) + 3))
    (_ : cell m (cell m (fp + 67) + 4) = 0)
    (_ : In m (cell m (fp + 67) + 4))
    (_ : cell m (cell m (fp + 67) + 5) = natToF sub)
    (_ : In m (cell m (fp + 67) + 5))
    (_ : cell m (cell m (fp + 67) + 6) = natToF (2 ^ sub))
    (_ : In m (cell m (fp + 67) + 6))
    (_ : cell m (cell m (fp + 67) + 7) = cell m (fp + 50))
    (_ : In m (cell m (fp + 67) + 7))
    (_ : cell m (cell m (fp + 67) + 8) = cell m (fp + 48))
    (_ : In m (cell m (fp + 67) + 8))
    (_ : cell m (cell m (fp + 67) + 9) = cell m (fp + 63))
    (_ : In m (cell m (fp + 67) + 9))
    (_ : cell m (cell m (fp + 67) + 10) = cell m (fp + 65))
    (_ : In m (cell m (fp + 67) + 10))
    (_ :  sh.queryBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 67) + 10) = natToF (sh.queryBits.getD sh.rounds 0) ∧ 4 < 10 ∧ cell m (cell m (fp + 67) + 5) = natToF 4 ∧ (cell m (cell m (fp + 67) + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 67) + 6) = natToF k))
    (_ : Stir.Spec permute m heights (cell m (fp + 67)))
    (_ : cell m (cell m (fp + 67) + 11) = cell m (fp + 66))
    (_ : In m (cell m (fp + 67) + 11))
    (_ : cell m (cell m (fp + 67) + 12) = cell m (fp + 68))
    (_ : In m (cell m (fp + 67) + 12))
    (_ : cell m (cell m (fp + 67) + 13) = cell m (fp + 69))
    (_ : In m (cell m (fp + 67) + 13))
    (_ : cell m (fp + 70) = cell m (fp + 40) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 68))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 71))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 72) + 2) = 0)
    (_ : In m (cell m (fp + 72) + 2))
    (_ : cell m (cell m (fp + 72) + 3) = cell m (fp + 60))
    (_ : In m (cell m (fp + 72) + 3))
    (_ : cell m (cell m (fp + 72) + 4) = cell m (fp + 69))
    (_ : In m (cell m (fp + 72) + 4))
    (_ : cell m (cell m (fp + 72) + 5) = cell m (fp + 71))
    (_ : In m (cell m (fp + 72) + 5))
    (_ : cell m (cell m (fp + 72) + 6) = cell m (fp + 19))
    (_ : In m (cell m (fp + 72) + 6))
    (_ : cell m (cell m (fp + 72) + 7) = cell m (fp + 17))
    (_ : In m (cell m (fp + 72) + 7))
    (_ : cell m (cell m (fp + 72) + 8) = cell m (fp + 20))
    (_ : In m (cell m (fp + 72) + 8))
    (_ : cell m (cell m (fp + 72) + 9) = cell m (fp + 62))
    (_ : In m (cell m (fp + 72) + 9))
    (c14p : ∃ k, lo ≤ k ∧ k < hi ∧ cell m (cell m (fp + 72) + 6) = natToF k)
    (_ : Finals.Spec m lo hi K₃ (cell m (fp + 72)))
    (_ : cell m (cell m (fp + 73) + 2) = cell m (fp + 66))
    (_ : In m (cell m (fp + 73) + 2))
    (_ : cell m (cell m (fp + 73) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 73) + 3))
    (_ : cell m (cell m (fp + 73) + 4) = cell m (fp + 54))
    (_ : In m (cell m (fp + 73) + 4))
    (_ : PlainSumcheck.Spec permute m (cell m (fp + 73)))
    (_ : cell m (cell m (fp + 73) + 5) = cell m (fp + 9))
    (_ : In m (cell m (fp + 73) + 5))
    (_ : cell m (cell m (fp + 73) + 6) = cell m (fp + 74))
    (_ : In m (cell m (fp + 73) + 6))
    (_ : cell m (cell m (fp + 73) + 7) = cell m (fp + 13))
    (_ : In m (cell m (fp + 73) + 7))
    (_ : cell m (cell m (fp + 57) + 1) = cell m (fp + 74))
    (_ : In m (cell m (fp + 57) + 1))
    (_ : cell m (fp + 75) = 5 * cell m (fp + 3))
    (_ : cell m (cell m (fp + 76)) = cell m (fp + 10))
    (_ : In m (cell m (fp + 76)))
    (_ : cell m (cell m (fp + 77) + 2) = 0)
    (_ : In m (cell m (fp + 77) + 2))
    (_ : cell m (cell m (fp + 77) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 77) + 3))
    (_ : cell m (cell m (fp + 77) + 4) = cell m (fp + 35))
    (_ : In m (cell m (fp + 77) + 4))
    (_ : cell m (cell m (fp + 77) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 77) + 5))
    (_ : cell m (cell m (fp + 77) + 6) = cell m (fp + 76))
    (_ : In m (cell m (fp + 77) + 6))
    (_ : cell m (cell m (fp + 77) + 7) = cell m (fp + 34))
    (_ : In m (cell m (fp + 77) + 7))
    (_ : Concat.Spec m K₄ (cell m (fp + 77)))
    (_ : cell m (fp + 79) = cell m (fp + 76) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 79) + 1) = cell m (fp + 78))
    (_ : In m (cell m (fp + 79) + 1))
    (_ : cell m (cell m (fp + 80) + 2) = 0)
    (_ : In m (cell m (fp + 80) + 2))
    (_ : cell m (cell m (fp + 80) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 80) + 3))
    (_ : cell m (cell m (fp + 80) + 4) = cell m (fp + 19))
    (_ : In m (cell m (fp + 80) + 4))
    (_ : cell m (cell m (fp + 80) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 80) + 5))
    (_ : cell m (cell m (fp + 80) + 6) = cell m (fp + 78))
    (_ : In m (cell m (fp + 80) + 6))
    (_ : Last.Spec m K₅ (cell m (fp + 80)))
    (c19x0 : cell m (cell m (fp + 29)) = cell m (fp + 81))
    (_ : In m (cell m (fp + 29)))
    (_ : cell m (fp + 82) = 5 * cell m (fp + 81))
    (_ : cell m (cell m (fp + 84) + 2) = 0)
    (_ : In m (cell m (fp + 84) + 2))
    (_ : cell m (cell m (fp + 84) + 3) = cell m (fp + 83))
    (_ : In m (cell m (fp + 84) + 3))
    (_ : cell m (cell m (fp + 84) + 4) = cell m (fp + 10))
    (_ : In m (cell m (fp + 84) + 4))
    (_ : cell m (cell m (fp + 84) + 5) = cell m (fp + 3))
    (_ : In m (cell m (fp + 84) + 5))
    (_ : cell m (cell m (fp + 84) + 6) = cell m (fp + 29))
    (_ : In m (cell m (fp + 84) + 6))
    (_ : cell m (cell m (fp + 84) + 7) = cell m (fp + 6))
    (_ : In m (cell m (fp + 84) + 7))
    (_ : cell m (cell m (fp + 84) + 8) = cell m (fp + 81))
    (_ : In m (cell m (fp + 84) + 8))
    (c19p : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 84) + 5) = natToF k)
    (_ : Oods.Spec m K₆ (cell m (fp + 84)))
    (_ : cell m (fp + 85) = fp + 86)
    (_ : cell m (cell m (fp + 91) + 2) = cell m (fp + 83))
    (_ : In m (cell m (fp + 91) + 2))
    (_ : cell m (cell m (fp + 91) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 91) + 3))
    (_ : cell m (cell m (fp + 91) + 4) = cell m (fp + 85))
    (_ : In m (cell m (fp + 91) + 4))
    (c20x6 : cell m (cell m (fp + 91) + 5) = cell m (fp + 81))
    (_ : In m (cell m (fp + 91) + 5)) :
    cell m (cell m (fp + 91) + 5) = 512
      ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 91) + 5) = natToF k := by
  have lo0 : 0 < sh.oods.length := Nat.zero_lt_of_lt op.ok.oods.1
  have b := op.ok.oods.2 _ (List.getElem_mem lo0)
  rw [← List.getD_eq_getElem _ 0 lo0] at b
  have ho : Listed m sh.oods (cell m (fp + 29)) := by
    rw [← c4x0]
    exact c3k
  exact .inr ⟨_, b.1, by omega,
    c20x6.trans (WhirRounds.Listed.at ho lo0 (i := 0) rfl (add_zero _).symm c19x0)⟩

/-- What the loop of the rounds' claims is asked: the first round, the lists, and all the variables left. -/
theorem asks8 {rate : ℕ} {K₁ K₂ K₃ K₄ K₅ K₆ : F}
    (_ : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (hnv : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (_ :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (_ : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : cell m (fp + 18) = natToF sub * cell m (fp + 17))
    (_ : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (c1t : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (_ : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (c3k : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (c4x0 : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (_ : Listed m sh.foldBits (cell m (fp + 30)))
    (_ : cell m (fp + 34) = cell m (fp + 17) + 1)
    (_ : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (_ : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (_ : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (_ : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (_ : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (_ : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (_ : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (_ : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (_ : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (_ : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13))
    (c7p :  (∃ r ≤ sh.rounds, cell m (cell m (fp + 45) + 2) = natToF r ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8)) ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9)) ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11)) ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12)) ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13))) ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35)) ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)))
    (_ : WhirRounds.Spec permute m heights cut sh K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = cell m (fp + 43) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 46)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46)))
    (_ : cell m (cell m (fp + 46) + 1) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 1))
    (_ : cell m (cell m (fp + 46) + 2) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 3))
    (_ : cell m (fp + 51) = cell m (fp + 30) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (_ : cell m (cell m (fp + 55) + 2) = cell m (fp + 47))
    (_ : In m (cell m (fp + 55) + 2))
    (_ : cell m (cell m (fp + 55) + 3) = natToF sub)
    (_ : In m (cell m (fp + 55) + 3))
    (_ : cell m (cell m (fp + 55) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 55) + 4))
    (_ : cell m (cell m (fp + 55) + 5) = cell m (fp + 52))
    (_ : In m (cell m (fp + 55) + 5))
    (_ :  sh.foldBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 55) + 5) = natToF (sh.foldBits.getD sh.rounds 0))
    (_ : GroundSumcheck.Spec permute m (sh.foldBits.getD sh.rounds 0) (cell m (fp + 55)))
    (_ : cell m (cell m (fp + 55) + 6) = cell m (fp + 53))
    (_ : In m (cell m (fp + 55) + 6))
    (_ : cell m (cell m (fp + 55) + 7) = cell m (fp + 56))
    (_ : In m (cell m (fp + 55) + 7))
    (_ : cell m (cell m (fp + 55) + 8) = cell m (fp + 54))
    (_ : In m (cell m (fp + 55) + 8))
    (_ : cell m (fp + 57) = cell m (fp + 38) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 56))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (cell m (fp + 59) + 2) = cell m (fp + 53))
    (_ : In m (cell m (fp + 59) + 2))
    (_ : cell m (cell m (fp + 59) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 59) + 3))
    (_ :  3 ≤ sh.left (sh.rounds + 1) ∧ sh.left (sh.rounds + 1) < 4 ∧ cell m (cell m (fp + 59) + 3) = natToF (sh.left (sh.rounds + 1)))
    (_ :  Received permute m ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) (cell m (cell m (fp + 59) + 2)) (cell m (cell m (fp + 59) + 4)) (cell m (cell m (fp + 59) + 5)) ∧ ∀ (i : ℕ), 5 * 2 ^ sh.left (sh.rounds + 1) ≤ i → i < 8 * ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) → cell m (cell m (cell m (fp + 59) + 5) + natToF i) = 0)
    (_ : cell m (cell m (fp + 59) + 4) = cell m (fp + 58))
    (_ : In m (cell m (fp + 59) + 4))
    (_ : cell m (cell m (fp + 59) + 5) = cell m (fp + 60))
    (_ : In m (cell m (fp + 59) + 5))
    (_ : cell m (fp + 61) = cell m (fp + 20) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 61)) = cell m (fp + 62))
    (_ : In m (cell m (fp + 61)))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 63))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (fp + 64) = cell m (fp + 24) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 64)) = cell m (fp + 65))
    (_ : In m (cell m (fp + 64)))
    (_ : cell m (cell m (fp + 67) + 2) = cell m (fp + 58))
    (_ : In m (cell m (fp + 67) + 2))
    (_ : cell m (cell m (fp + 67) + 3) = cell m (fp + 62))
    (_ : In m (cell m (fp + 67) + 3))
    (_ : cell m (cell m (fp + 67) + 4) = 0)
    (_ : In m (cell m (fp + 67) + 4))
    (_ : cell m (cell m (fp + 67) + 5) = natToF sub)
    (_ : In m (cell m (fp + 67) + 5))
    (_ : cell m (cell m (fp + 67) + 6) = natToF (2 ^ sub))
    (_ : In m (cell m (fp + 67) + 6))
    (_ : cell m (cell m (fp + 67) + 7) = cell m (fp + 50))
    (_ : In m (cell m (fp + 67) + 7))
    (_ : cell m (cell m (fp + 67) + 8) = cell m (fp + 48))
    (_ : In m (cell m (fp + 67) + 8))
    (_ : cell m (cell m (fp + 67) + 9) = cell m (fp + 63))
    (_ : In m (cell m (fp + 67) + 9))
    (_ : cell m (cell m (fp + 67) + 10) = cell m (fp + 65))
    (_ : In m (cell m (fp + 67) + 10))
    (_ :  sh.queryBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 67) + 10) = natToF (sh.queryBits.getD sh.rounds 0) ∧ 4 < 10 ∧ cell m (cell m (fp + 67) + 5) = natToF 4 ∧ (cell m (cell m (fp + 67) + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 67) + 6) = natToF k))
    (_ : Stir.Spec permute m heights (cell m (fp + 67)))
    (_ : cell m (cell m (fp + 67) + 11) = cell m (fp + 66))
    (_ : In m (cell m (fp + 67) + 11))
    (_ : cell m (cell m (fp + 67) + 12) = cell m (fp + 68))
    (_ : In m (cell m (fp + 67) + 12))
    (_ : cell m (cell m (fp + 67) + 13) = cell m (fp + 69))
    (_ : In m (cell m (fp + 67) + 13))
    (_ : cell m (fp + 70) = cell m (fp + 40) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 68))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 71))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 72) + 2) = 0)
    (_ : In m (cell m (fp + 72) + 2))
    (_ : cell m (cell m (fp + 72) + 3) = cell m (fp + 60))
    (_ : In m (cell m (fp + 72) + 3))
    (_ : cell m (cell m (fp + 72) + 4) = cell m (fp + 69))
    (_ : In m (cell m (fp + 72) + 4))
    (_ : cell m (cell m (fp + 72) + 5) = cell m (fp + 71))
    (_ : In m (cell m (fp + 72) + 5))
    (_ : cell m (cell m (fp + 72) + 6) = cell m (fp + 19))
    (_ : In m (cell m (fp + 72) + 6))
    (_ : cell m (cell m (fp + 72) + 7) = cell m (fp + 17))
    (_ : In m (cell m (fp + 72) + 7))
    (_ : cell m (cell m (fp + 72) + 8) = cell m (fp + 20))
    (_ : In m (cell m (fp + 72) + 8))
    (_ : cell m (cell m (fp + 72) + 9) = cell m (fp + 62))
    (_ : In m (cell m (fp + 72) + 9))
    (_ : ∃ k, lo ≤ k ∧ k < hi ∧ cell m (cell m (fp + 72) + 6) = natToF k)
    (_ : Finals.Spec m lo hi K₃ (cell m (fp + 72)))
    (_ : cell m (cell m (fp + 73) + 2) = cell m (fp + 66))
    (_ : In m (cell m (fp + 73) + 2))
    (_ : cell m (cell m (fp + 73) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 73) + 3))
    (_ : cell m (cell m (fp + 73) + 4) = cell m (fp + 54))
    (_ : In m (cell m (fp + 73) + 4))
    (_ : PlainSumcheck.Spec permute m (cell m (fp + 73)))
    (_ : cell m (cell m (fp + 73) + 5) = cell m (fp + 9))
    (_ : In m (cell m (fp + 73) + 5))
    (_ : cell m (cell m (fp + 73) + 6) = cell m (fp + 74))
    (_ : In m (cell m (fp + 73) + 6))
    (_ : cell m (cell m (fp + 73) + 7) = cell m (fp + 13))
    (_ : In m (cell m (fp + 73) + 7))
    (_ : cell m (cell m (fp + 57) + 1) = cell m (fp + 74))
    (_ : In m (cell m (fp + 57) + 1))
    (_ : cell m (fp + 75) = 5 * cell m (fp + 3))
    (_ : cell m (cell m (fp + 76)) = cell m (fp + 10))
    (_ : In m (cell m (fp + 76)))
    (_ : cell m (cell m (fp + 77) + 2) = 0)
    (_ : In m (cell m (fp + 77) + 2))
    (_ : cell m (cell m (fp + 77) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 77) + 3))
    (_ : cell m (cell m (fp + 77) + 4) = cell m (fp + 35))
    (_ : In m (cell m (fp + 77) + 4))
    (_ : cell m (cell m (fp + 77) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 77) + 5))
    (_ : cell m (cell m (fp + 77) + 6) = cell m (fp + 76))
    (_ : In m (cell m (fp + 77) + 6))
    (_ : cell m (cell m (fp + 77) + 7) = cell m (fp + 34))
    (_ : In m (cell m (fp + 77) + 7))
    (_ : Concat.Spec m K₄ (cell m (fp + 77)))
    (_ : cell m (fp + 79) = cell m (fp + 76) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 79) + 1) = cell m (fp + 78))
    (_ : In m (cell m (fp + 79) + 1))
    (_ : cell m (cell m (fp + 80) + 2) = 0)
    (_ : In m (cell m (fp + 80) + 2))
    (_ : cell m (cell m (fp + 80) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 80) + 3))
    (_ : cell m (cell m (fp + 80) + 4) = cell m (fp + 19))
    (_ : In m (cell m (fp + 80) + 4))
    (_ : cell m (cell m (fp + 80) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 80) + 5))
    (_ : cell m (cell m (fp + 80) + 6) = cell m (fp + 78))
    (_ : In m (cell m (fp + 80) + 6))
    (_ : Last.Spec m K₅ (cell m (fp + 80)))
    (_ : cell m (cell m (fp + 29)) = cell m (fp + 81))
    (_ : In m (cell m (fp + 29)))
    (_ : cell m (fp + 82) = 5 * cell m (fp + 81))
    (_ : cell m (cell m (fp + 84) + 2) = 0)
    (_ : In m (cell m (fp + 84) + 2))
    (_ : cell m (cell m (fp + 84) + 3) = cell m (fp + 83))
    (_ : In m (cell m (fp + 84) + 3))
    (_ : cell m (cell m (fp + 84) + 4) = cell m (fp + 10))
    (_ : In m (cell m (fp + 84) + 4))
    (_ : cell m (cell m (fp + 84) + 5) = cell m (fp + 3))
    (_ : In m (cell m (fp + 84) + 5))
    (_ : cell m (cell m (fp + 84) + 6) = cell m (fp + 29))
    (_ : In m (cell m (fp + 84) + 6))
    (_ : cell m (cell m (fp + 84) + 7) = cell m (fp + 6))
    (_ : In m (cell m (fp + 84) + 7))
    (_ : cell m (cell m (fp + 84) + 8) = cell m (fp + 81))
    (_ : In m (cell m (fp + 84) + 8))
    (_ : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 84) + 5) = natToF k)
    (_ : Oods.Spec m K₆ (cell m (fp + 84)))
    (_ : cell m (fp + 85) = fp + 86)
    (_ : cell m (cell m (fp + 91) + 2) = cell m (fp + 83))
    (_ : In m (cell m (fp + 91) + 2))
    (_ : cell m (cell m (fp + 91) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 91) + 3))
    (_ : cell m (cell m (fp + 91) + 4) = cell m (fp + 85))
    (_ : In m (cell m (fp + 91) + 4))
    (_ : cell m (cell m (fp + 91) + 5) = cell m (fp + 81))
    (_ : In m (cell m (fp + 91) + 5))
    (_ : cell m (cell m (fp + 91) + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 91) + 5) = natToF k)
    (_ : DotEE.Spec m (cell m (fp + 91)))
    (_ : cell m (fp + 92) = 3 * cell m (fp + 34))
    (c21x1 : cell m (cell m (fp + 93)) = cell m (fp + 3))
    (_ : In m (cell m (fp + 93)))
    (_ : cell m (cell m (fp + 93) + 1) = cell m (fp + 10))
    (_ : In m (cell m (fp + 93) + 1))
    (_ : cell m (cell m (fp + 93) + 2) = cell m (fp + 85))
    (_ : In m (cell m (fp + 93) + 2))
    (c21x6 : cell m (cell m (fp + 94) + 2) = 0)
    (_ : In m (cell m (fp + 94) + 2))
    (_ : cell m (cell m (fp + 94) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 94) + 3))
    (_ : cell m (cell m (fp + 94) + 4) = cell m (fp + 39))
    (_ : In m (cell m (fp + 94) + 4))
    (_ : cell m (cell m (fp + 94) + 5) = cell m (fp + 40))
    (_ : In m (cell m (fp + 94) + 5))
    (c21x10 : cell m (cell m (fp + 94) + 6) = cell m (fp + 93))
    (_ : In m (cell m (fp + 94) + 6))
    (c21x11 : cell m (cell m (fp + 94) + 7) = cell m (fp + 35))
    (_ : In m (cell m (fp + 94) + 7))
    (c22x0 : cell m (cell m (fp + 94) + 8) = cell m (fp + 17))
    (_ : In m (cell m (fp + 94) + 8))
    (c22x1 : cell m (cell m (fp + 94) + 9) = cell m (fp + 29))
    (_ : In m (cell m (fp + 94) + 9))
    (c22x2 : cell m (cell m (fp + 94) + 10) = cell m (fp + 20))
    (_ : In m (cell m (fp + 94) + 10)) :
    ∃ r, r ≤ sh.rounds ∧ cell m (cell m (fp + 94) + 2) = natToF r
      ∧ cell m (cell m (fp + 94) + 8) = natToF sh.rounds
      ∧ Listed m sh.folds (cell m (cell m (fp + 94) + 7))
      ∧ Listed m sh.oods (cell m (cell m (fp + 94) + 9))
      ∧ Listed m sh.queries (cell m (cell m (fp + 94) + 10))
      ∧ cell m (cell m (cell m (fp + 94) + 6) + 3 * cell m (cell m (fp + 94) + 2)) = natToF (sh.left r) := by
  have ho : Listed m sh.oods (cell m (fp + 29)) := by
    rw [← c4x0]
    exact c3k
  refine ⟨0, Nat.zero_le _, c21x6, c22x0.trans c7p.2.1, by rw [c21x11]; exact c7p.2.2.1,
    by rw [c22x1]; exact ho, by rw [c22x2]; exact c1t, ?_⟩
  rw [c21x10, c21x6, mul_zero, add_zero, c21x1, hnv]
  rfl

/-- The count of the final polynomial's variables is one the table of its value has. -/
theorem index {rate : ℕ} {K₁ K₂ K₃ K₄ K₅ K₆ K₇ : F}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (_ : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (_ :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (_ : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (_ : cell m (fp + 18) = natToF sub * cell m (fp + 17))
    (_ : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (_ : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (_ : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (_ : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (_ : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (_ : Listed m sh.foldBits (cell m (fp + 30)))
    (_ : cell m (fp + 34) = cell m (fp + 17) + 1)
    (_ : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (_ : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (_ : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (_ : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (_ : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (_ : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (_ : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (_ : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (_ : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (_ : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (_ : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (_ : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (_ : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (_ : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (_ : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (_ : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (_ : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (_ : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13))
    (c7p :  (∃ r ≤ sh.rounds, cell m (cell m (fp + 45) + 2) = natToF r ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8)) ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9)) ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11)) ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12)) ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13))) ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35)) ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)))
    (_ : WhirRounds.Spec permute m heights cut sh K₂ (cell m (fp + 45)))
    (_ : cell m (fp + 46) = cell m (fp + 43) + cell m (fp + 18))
    (_ : cell m (cell m (fp + 46)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46)))
    (_ : cell m (cell m (fp + 46) + 1) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 1))
    (_ : cell m (cell m (fp + 46) + 2) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 2))
    (_ : cell m (cell m (fp + 46) + 3) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 3))
    (_ : cell m (fp + 51) = cell m (fp + 30) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (_ : cell m (cell m (fp + 55) + 2) = cell m (fp + 47))
    (_ : In m (cell m (fp + 55) + 2))
    (_ : cell m (cell m (fp + 55) + 3) = natToF sub)
    (_ : In m (cell m (fp + 55) + 3))
    (_ : cell m (cell m (fp + 55) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 55) + 4))
    (_ : cell m (cell m (fp + 55) + 5) = cell m (fp + 52))
    (_ : In m (cell m (fp + 55) + 5))
    (_ :  sh.foldBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 55) + 5) = natToF (sh.foldBits.getD sh.rounds 0))
    (_ : GroundSumcheck.Spec permute m (sh.foldBits.getD sh.rounds 0) (cell m (fp + 55)))
    (_ : cell m (cell m (fp + 55) + 6) = cell m (fp + 53))
    (_ : In m (cell m (fp + 55) + 6))
    (_ : cell m (cell m (fp + 55) + 7) = cell m (fp + 56))
    (_ : In m (cell m (fp + 55) + 7))
    (_ : cell m (cell m (fp + 55) + 8) = cell m (fp + 54))
    (_ : In m (cell m (fp + 55) + 8))
    (_ : cell m (fp + 57) = cell m (fp + 38) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 56))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (cell m (fp + 59) + 2) = cell m (fp + 53))
    (_ : In m (cell m (fp + 59) + 2))
    (_ : cell m (cell m (fp + 59) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 59) + 3))
    (_ :  3 ≤ sh.left (sh.rounds + 1) ∧ sh.left (sh.rounds + 1) < 4 ∧ cell m (cell m (fp + 59) + 3) = natToF (sh.left (sh.rounds + 1)))
    (_ :  Received permute m ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) (cell m (cell m (fp + 59) + 2)) (cell m (cell m (fp + 59) + 4)) (cell m (cell m (fp + 59) + 5)) ∧ ∀ (i : ℕ), 5 * 2 ^ sh.left (sh.rounds + 1) ≤ i → i < 8 * ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) → cell m (cell m (cell m (fp + 59) + 5) + natToF i) = 0)
    (_ : cell m (cell m (fp + 59) + 4) = cell m (fp + 58))
    (_ : In m (cell m (fp + 59) + 4))
    (_ : cell m (cell m (fp + 59) + 5) = cell m (fp + 60))
    (_ : In m (cell m (fp + 59) + 5))
    (_ : cell m (fp + 61) = cell m (fp + 20) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 61)) = cell m (fp + 62))
    (_ : In m (cell m (fp + 61)))
    (_ : cell m (cell m (fp + 57)) = cell m (fp + 63))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (fp + 64) = cell m (fp + 24) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 64)) = cell m (fp + 65))
    (_ : In m (cell m (fp + 64)))
    (_ : cell m (cell m (fp + 67) + 2) = cell m (fp + 58))
    (_ : In m (cell m (fp + 67) + 2))
    (_ : cell m (cell m (fp + 67) + 3) = cell m (fp + 62))
    (_ : In m (cell m (fp + 67) + 3))
    (_ : cell m (cell m (fp + 67) + 4) = 0)
    (_ : In m (cell m (fp + 67) + 4))
    (_ : cell m (cell m (fp + 67) + 5) = natToF sub)
    (_ : In m (cell m (fp + 67) + 5))
    (_ : cell m (cell m (fp + 67) + 6) = natToF (2 ^ sub))
    (_ : In m (cell m (fp + 67) + 6))
    (_ : cell m (cell m (fp + 67) + 7) = cell m (fp + 50))
    (_ : In m (cell m (fp + 67) + 7))
    (_ : cell m (cell m (fp + 67) + 8) = cell m (fp + 48))
    (_ : In m (cell m (fp + 67) + 8))
    (_ : cell m (cell m (fp + 67) + 9) = cell m (fp + 63))
    (_ : In m (cell m (fp + 67) + 9))
    (_ : cell m (cell m (fp + 67) + 10) = cell m (fp + 65))
    (_ : In m (cell m (fp + 67) + 10))
    (_ :  sh.queryBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 67) + 10) = natToF (sh.queryBits.getD sh.rounds 0) ∧ 4 < 10 ∧ cell m (cell m (fp + 67) + 5) = natToF 4 ∧ (cell m (cell m (fp + 67) + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 67) + 6) = natToF k))
    (_ : Stir.Spec permute m heights (cell m (fp + 67)))
    (_ : cell m (cell m (fp + 67) + 11) = cell m (fp + 66))
    (_ : In m (cell m (fp + 67) + 11))
    (_ : cell m (cell m (fp + 67) + 12) = cell m (fp + 68))
    (_ : In m (cell m (fp + 67) + 12))
    (_ : cell m (cell m (fp + 67) + 13) = cell m (fp + 69))
    (_ : In m (cell m (fp + 67) + 13))
    (_ : cell m (fp + 70) = cell m (fp + 40) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 68))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 70)) = cell m (fp + 71))
    (_ : In m (cell m (fp + 70)))
    (_ : cell m (cell m (fp + 72) + 2) = 0)
    (_ : In m (cell m (fp + 72) + 2))
    (_ : cell m (cell m (fp + 72) + 3) = cell m (fp + 60))
    (_ : In m (cell m (fp + 72) + 3))
    (_ : cell m (cell m (fp + 72) + 4) = cell m (fp + 69))
    (_ : In m (cell m (fp + 72) + 4))
    (_ : cell m (cell m (fp + 72) + 5) = cell m (fp + 71))
    (_ : In m (cell m (fp + 72) + 5))
    (_ : cell m (cell m (fp + 72) + 6) = cell m (fp + 19))
    (_ : In m (cell m (fp + 72) + 6))
    (_ : cell m (cell m (fp + 72) + 7) = cell m (fp + 17))
    (_ : In m (cell m (fp + 72) + 7))
    (_ : cell m (cell m (fp + 72) + 8) = cell m (fp + 20))
    (_ : In m (cell m (fp + 72) + 8))
    (_ : cell m (cell m (fp + 72) + 9) = cell m (fp + 62))
    (_ : In m (cell m (fp + 72) + 9))
    (_ : ∃ k, lo ≤ k ∧ k < hi ∧ cell m (cell m (fp + 72) + 6) = natToF k)
    (_ : Finals.Spec m lo hi K₃ (cell m (fp + 72)))
    (_ : cell m (cell m (fp + 73) + 2) = cell m (fp + 66))
    (_ : In m (cell m (fp + 73) + 2))
    (_ : cell m (cell m (fp + 73) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 73) + 3))
    (_ : cell m (cell m (fp + 73) + 4) = cell m (fp + 54))
    (_ : In m (cell m (fp + 73) + 4))
    (_ : PlainSumcheck.Spec permute m (cell m (fp + 73)))
    (_ : cell m (cell m (fp + 73) + 5) = cell m (fp + 9))
    (_ : In m (cell m (fp + 73) + 5))
    (_ : cell m (cell m (fp + 73) + 6) = cell m (fp + 74))
    (_ : In m (cell m (fp + 73) + 6))
    (_ : cell m (cell m (fp + 73) + 7) = cell m (fp + 13))
    (_ : In m (cell m (fp + 73) + 7))
    (_ : cell m (cell m (fp + 57) + 1) = cell m (fp + 74))
    (_ : In m (cell m (fp + 57) + 1))
    (_ : cell m (fp + 75) = 5 * cell m (fp + 3))
    (_ : cell m (cell m (fp + 76)) = cell m (fp + 10))
    (_ : In m (cell m (fp + 76)))
    (_ : cell m (cell m (fp + 77) + 2) = 0)
    (_ : In m (cell m (fp + 77) + 2))
    (_ : cell m (cell m (fp + 77) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 77) + 3))
    (_ : cell m (cell m (fp + 77) + 4) = cell m (fp + 35))
    (_ : In m (cell m (fp + 77) + 4))
    (_ : cell m (cell m (fp + 77) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 77) + 5))
    (_ : cell m (cell m (fp + 77) + 6) = cell m (fp + 76))
    (_ : In m (cell m (fp + 77) + 6))
    (_ : cell m (cell m (fp + 77) + 7) = cell m (fp + 34))
    (_ : In m (cell m (fp + 77) + 7))
    (_ : Concat.Spec m K₄ (cell m (fp + 77)))
    (_ : cell m (fp + 79) = cell m (fp + 76) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 79) + 1) = cell m (fp + 78))
    (_ : In m (cell m (fp + 79) + 1))
    (_ : cell m (cell m (fp + 80) + 2) = 0)
    (_ : In m (cell m (fp + 80) + 2))
    (_ : cell m (cell m (fp + 80) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 80) + 3))
    (_ : cell m (cell m (fp + 80) + 4) = cell m (fp + 19))
    (_ : In m (cell m (fp + 80) + 4))
    (_ : cell m (cell m (fp + 80) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 80) + 5))
    (_ : cell m (cell m (fp + 80) + 6) = cell m (fp + 78))
    (_ : In m (cell m (fp + 80) + 6))
    (_ : Last.Spec m K₅ (cell m (fp + 80)))
    (_ : cell m (cell m (fp + 29)) = cell m (fp + 81))
    (_ : In m (cell m (fp + 29)))
    (_ : cell m (fp + 82) = 5 * cell m (fp + 81))
    (_ : cell m (cell m (fp + 84) + 2) = 0)
    (_ : In m (cell m (fp + 84) + 2))
    (_ : cell m (cell m (fp + 84) + 3) = cell m (fp + 83))
    (_ : In m (cell m (fp + 84) + 3))
    (_ : cell m (cell m (fp + 84) + 4) = cell m (fp + 10))
    (_ : In m (cell m (fp + 84) + 4))
    (_ : cell m (cell m (fp + 84) + 5) = cell m (fp + 3))
    (_ : In m (cell m (fp + 84) + 5))
    (_ : cell m (cell m (fp + 84) + 6) = cell m (fp + 29))
    (_ : In m (cell m (fp + 84) + 6))
    (_ : cell m (cell m (fp + 84) + 7) = cell m (fp + 6))
    (_ : In m (cell m (fp + 84) + 7))
    (_ : cell m (cell m (fp + 84) + 8) = cell m (fp + 81))
    (_ : In m (cell m (fp + 84) + 8))
    (_ : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 84) + 5) = natToF k)
    (_ : Oods.Spec m K₆ (cell m (fp + 84)))
    (_ : cell m (fp + 85) = fp + 86)
    (_ : cell m (cell m (fp + 91) + 2) = cell m (fp + 83))
    (_ : In m (cell m (fp + 91) + 2))
    (_ : cell m (cell m (fp + 91) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 91) + 3))
    (_ : cell m (cell m (fp + 91) + 4) = cell m (fp + 85))
    (_ : In m (cell m (fp + 91) + 4))
    (_ : cell m (cell m (fp + 91) + 5) = cell m (fp + 81))
    (_ : In m (cell m (fp + 91) + 5))
    (_ : cell m (cell m (fp + 91) + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 91) + 5) = natToF k)
    (_ : DotEE.Spec m (cell m (fp + 91)))
    (_ : cell m (fp + 92) = 3 * cell m (fp + 34))
    (_ : cell m (cell m (fp + 93)) = cell m (fp + 3))
    (_ : In m (cell m (fp + 93)))
    (_ : cell m (cell m (fp + 93) + 1) = cell m (fp + 10))
    (_ : In m (cell m (fp + 93) + 1))
    (_ : cell m (cell m (fp + 93) + 2) = cell m (fp + 85))
    (_ : In m (cell m (fp + 93) + 2))
    (_ : cell m (cell m (fp + 94) + 2) = 0)
    (_ : In m (cell m (fp + 94) + 2))
    (_ : cell m (cell m (fp + 94) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 94) + 3))
    (_ : cell m (cell m (fp + 94) + 4) = cell m (fp + 39))
    (_ : In m (cell m (fp + 94) + 4))
    (_ : cell m (cell m (fp + 94) + 5) = cell m (fp + 40))
    (_ : In m (cell m (fp + 94) + 5))
    (_ : cell m (cell m (fp + 94) + 6) = cell m (fp + 93))
    (_ : In m (cell m (fp + 94) + 6))
    (_ : cell m (cell m (fp + 94) + 7) = cell m (fp + 35))
    (_ : In m (cell m (fp + 94) + 7))
    (_ : cell m (cell m (fp + 94) + 8) = cell m (fp + 17))
    (_ : In m (cell m (fp + 94) + 8))
    (_ : cell m (cell m (fp + 94) + 9) = cell m (fp + 29))
    (_ : In m (cell m (fp + 94) + 9))
    (_ : cell m (cell m (fp + 94) + 10) = cell m (fp + 20))
    (_ : In m (cell m (fp + 94) + 10))
    (_ :  ∃ r ≤ sh.rounds, cell m (cell m (fp + 94) + 2) = natToF r ∧ cell m (cell m (fp + 94) + 8) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 94) + 7)) ∧ Listed m sh.oods (cell m (cell m (fp + 94) + 9)) ∧ Listed m sh.queries (cell m (cell m (fp + 94) + 10)) ∧ cell m (cell m (cell m (fp + 94) + 6) + 3 * cell m (cell m (fp + 94) + 2)) = natToF (sh.left r))
    (_ : Carry.Spec m sh K₇ (cell m (fp + 94)))
    (_ : cell m (fp + 95) = 3 * cell m (fp + 17))
    (_ : cell m (fp + 96) = cell m (fp + 93) + cell m (fp + 95))
    (_ : cell m (cell m (fp + 96) + 2) = cell m (fp + 11))
    (_ : In m (cell m (fp + 96) + 2))
    (_ : cell m (fp + 100) = 7 * cell m (fp + 19)) :
    ∃ k, lo ≤ k ∧ k < hi ∧ cell m (fp + 19) = natToF k := by
  exact ⟨_, op.bounds.1, op.bounds.2, c7p.2.2.2⟩

/-- **`whir_open`**: what its parts leave, on the frames it calls them on. -/
theorem of {rate : ℕ} {K₁ K₃ K₄ K₅ K₆ K₇ : F}
    (op : Opens permute heights cut sh first less sub lo hi)
    (_ : m.size ≤ 2 ^ 26)
    (_ : Ones m)
    (_ : ef m 32 = 1)
    (hnv : cell m (fp + 3) = natToF sh.vars)
    (_ : cell m (fp + 4) = natToF rate)
    (_ : cell m (fp + 3) = cell m (fp + 14) + natToF first)
    (_ : cell m (fp + 14) = cell m (fp + 15) + natToF less)
    (_ : cell m (cell m (fp + 16) + 2) = cell m (fp + 15))
    (_ : In m (cell m (fp + 16) + 2))
    (_ :  (sh.vars - first - less < 151 ∧ cell m (cell m (fp + 16) + 2) = natToF (sh.vars - first - less)) ∧ cell m (fp + 14) = natToF (sh.vars - first))
    (_ : cell m (cell m (fp + 16) + 3) = natToF ((sh.vars - first - less + (sub - 1)) / sub))
    (_ : cell m (cell m (fp + 16) + 3) = cell m (fp + 17))
    (_ : In m (cell m (fp + 16) + 3))
    (c1x1 : cell m (fp + 18) = 4 * cell m (fp + 17))
    (_ : cell m (fp + 14) = cell m (fp + 19) + cell m (fp + 18))
    (_ : cell m (fp + 22) = 4 * cell m (fp + 4))
    (c1i : ℕ)
    (_ : rate ≤ c1i)
    (_ : c1i < rate + 1)
    (_ : cell m (fp + 4) = natToF c1i)
    (c1t : Listed m sh.queries (cell m (fp + 20)))
    (_ : cell m (fp + 26) = 4 * cell m (fp + 4))
    (c2i : ℕ)
    (_ : rate ≤ c2i)
    (_ : c2i < rate + 1)
    (_ : cell m (fp + 4) = natToF c2i)
    (_ : Listed m sh.queryBits (cell m (fp + 24)))
    (_ : cell m (cell m (fp + 28) + 2) = cell m (fp + 4))
    (_ : In m (cell m (fp + 28) + 2))
    (_ : cell m (cell m (fp + 28) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 28) + 3))
    (c3k : Listed m sh.oods (cell m (cell m (fp + 28) + 4)))
    (c4x0 : cell m (cell m (fp + 28) + 4) = cell m (fp + 29))
    (_ : In m (cell m (fp + 28) + 4))
    (_ : cell m (fp + 32) = 4 * cell m (fp + 4))
    (c4i : ℕ)
    (_ : rate ≤ c4i)
    (_ : c4i < rate + 1)
    (_ : cell m (fp + 4) = natToF c4i)
    (_ : Listed m sh.foldBits (cell m (fp + 30)))
    (c5x0 : cell m (fp + 34) = cell m (fp + 17) + 1)
    (_ : cell m (cell m (fp + 35)) = natToF first)
    (_ : In m (cell m (fp + 35)))
    (_ : cell m (cell m (fp + 36) + 2) = 1)
    (_ : In m (cell m (fp + 36) + 2))
    (_ : cell m (cell m (fp + 36) + 3) = cell m (fp + 35))
    (_ : In m (cell m (fp + 36) + 3))
    (_ : cell m (cell m (fp + 36) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 36) + 4))
    (_ : cell m (cell m (fp + 36) + 5) = cell m (fp + 34))
    (_ : In m (cell m (fp + 36) + 5))
    (_ : Fill.Spec m (natToF sub) K₁ (cell m (fp + 36)))
    (_ : cell m (fp + 37) = cell m (fp + 17) + 2)
    (_ : cell m (fp + 42) = 4 * cell m (fp + 34))
    (c6x2 : cell m (cell m (fp + 43)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 43)))
    (c6x3 : cell m (cell m (fp + 43) + 1) = cell m (fp + 5))
    (_ : In m (cell m (fp + 43) + 1))
    (c6x4 : cell m (cell m (fp + 43) + 2) = cell m (fp + 8))
    (_ : In m (cell m (fp + 43) + 2))
    (c6x5 : cell m (fp + 44) = cell m (fp + 3) + cell m (fp + 4))
    (c6x6 : cell m (cell m (fp + 43) + 3) = cell m (fp + 44))
    (_ : In m (cell m (fp + 43) + 3))
    (c6x9 : cell m (cell m (fp + 45) + 2) = 0)
    (_ : In m (cell m (fp + 45) + 2))
    (c6x10 : cell m (cell m (fp + 45) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 45) + 3))
    (c6x11 : cell m (cell m (fp + 45) + 4) = cell m (fp + 38))
    (_ : In m (cell m (fp + 45) + 4))
    (c7x0 : cell m (cell m (fp + 45) + 5) = cell m (fp + 39))
    (_ : In m (cell m (fp + 45) + 5))
    (c7x1 : cell m (cell m (fp + 45) + 6) = cell m (fp + 40))
    (_ : In m (cell m (fp + 45) + 6))
    (c7x2 : cell m (cell m (fp + 45) + 7) = cell m (fp + 43))
    (_ : In m (cell m (fp + 45) + 7))
    (_ : cell m (cell m (fp + 45) + 8) = cell m (fp + 35))
    (_ : In m (cell m (fp + 45) + 8))
    (_ : cell m (cell m (fp + 45) + 9) = cell m (fp + 30))
    (_ : In m (cell m (fp + 45) + 9))
    (_ : cell m (cell m (fp + 45) + 10) = cell m (fp + 17))
    (_ : In m (cell m (fp + 45) + 10))
    (_ : cell m (cell m (fp + 45) + 11) = cell m (fp + 29))
    (_ : In m (cell m (fp + 45) + 11))
    (_ : cell m (cell m (fp + 45) + 12) = cell m (fp + 20))
    (_ : In m (cell m (fp + 45) + 12))
    (_ : cell m (cell m (fp + 45) + 13) = cell m (fp + 24))
    (_ : In m (cell m (fp + 45) + 13))
    (c7p :  (∃ r ≤ sh.rounds, cell m (cell m (fp + 45) + 2) = natToF r ∧ cell m (cell m (fp + 45) + 10) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 45) + 8)) ∧ Listed m sh.foldBits (cell m (cell m (fp + 45) + 9)) ∧ Listed m sh.oods (cell m (cell m (fp + 45) + 11)) ∧ Listed m sh.queries (cell m (cell m (fp + 45) + 12)) ∧ Listed m sh.queryBits (cell m (cell m (fp + 45) + 13))) ∧ cell m (fp + 17) = natToF sh.rounds ∧ Listed m sh.folds (cell m (fp + 35)) ∧ cell m (fp + 19) = natToF (sh.left (sh.rounds + 1)))
    (c7k : WhirRounds.Spec permute m heights cut sh WhirRounds.roundLink (cell m (fp + 45)))
    (c8x0 : cell m (fp + 46) = cell m (fp + 43) + cell m (fp + 18))
    (c8x1 : cell m (cell m (fp + 46)) = cell m (fp + 47))
    (_ : In m (cell m (fp + 46)))
    (c8x2 : cell m (cell m (fp + 46) + 1) = cell m (fp + 48))
    (_ : In m (cell m (fp + 46) + 1))
    (c8x3 : cell m (cell m (fp + 46) + 2) = cell m (fp + 49))
    (_ : In m (cell m (fp + 46) + 2))
    (c8x4 : cell m (cell m (fp + 46) + 3) = cell m (fp + 50))
    (_ : In m (cell m (fp + 46) + 3))
    (_ : cell m (fp + 51) = cell m (fp + 30) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 51)) = cell m (fp + 52))
    (_ : In m (cell m (fp + 51)))
    (c8x9 : cell m (cell m (fp + 55) + 2) = cell m (fp + 47))
    (_ : In m (cell m (fp + 55) + 2))
    (c8x10 : cell m (cell m (fp + 55) + 3) = natToF sub)
    (_ : In m (cell m (fp + 55) + 3))
    (c8x11 : cell m (cell m (fp + 55) + 4) = cell m (fp + 49))
    (_ : In m (cell m (fp + 55) + 4))
    (_ : cell m (cell m (fp + 55) + 5) = cell m (fp + 52))
    (_ : In m (cell m (fp + 55) + 5))
    (_ :  sh.foldBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 55) + 5) = natToF (sh.foldBits.getD sh.rounds 0))
    (c9k : GroundSumcheck.Spec permute m (sh.foldBits.getD sh.rounds 0) (cell m (fp + 55)))
    (c10x0 : cell m (cell m (fp + 55) + 6) = cell m (fp + 53))
    (_ : In m (cell m (fp + 55) + 6))
    (c10x1 : cell m (cell m (fp + 55) + 7) = cell m (fp + 56))
    (_ : In m (cell m (fp + 55) + 7))
    (c10x2 : cell m (cell m (fp + 55) + 8) = cell m (fp + 54))
    (_ : In m (cell m (fp + 55) + 8))
    (c10x3 : cell m (fp + 57) = cell m (fp + 38) + cell m (fp + 17))
    (c10x4 : cell m (cell m (fp + 57)) = cell m (fp + 56))
    (_ : In m (cell m (fp + 57)))
    (c10x7 : cell m (cell m (fp + 59) + 2) = cell m (fp + 53))
    (_ : In m (cell m (fp + 59) + 2))
    (_ : cell m (cell m (fp + 59) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 59) + 3))
    (c10p :  lo ≤ sh.left (sh.rounds + 1) ∧ sh.left (sh.rounds + 1) < hi ∧ cell m (cell m (fp + 59) + 3) = natToF (sh.left (sh.rounds + 1)))
    (c10k :  Received permute m ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) (cell m (cell m (fp + 59) + 2)) (cell m (cell m (fp + 59) + 4)) (cell m (cell m (fp + 59) + 5)) ∧ ∀ (i : ℕ), 5 * 2 ^ sh.left (sh.rounds + 1) ≤ i → i < 8 * ((5 * 2 ^ sh.left (sh.rounds + 1) + 7) / 8) → cell m (cell m (cell m (fp + 59) + 5) + natToF i) = 0)
    (c11x0 : cell m (cell m (fp + 59) + 4) = cell m (fp + 58))
    (_ : In m (cell m (fp + 59) + 4))
    (c11x1 : cell m (cell m (fp + 59) + 5) = cell m (fp + 60))
    (_ : In m (cell m (fp + 59) + 5))
    (c11x2 : cell m (fp + 61) = cell m (fp + 20) + cell m (fp + 17))
    (c11x3 : cell m (cell m (fp + 61)) = cell m (fp + 62))
    (_ : In m (cell m (fp + 61)))
    (c11x4 : cell m (cell m (fp + 57)) = cell m (fp + 63))
    (_ : In m (cell m (fp + 57)))
    (_ : cell m (fp + 64) = cell m (fp + 24) + cell m (fp + 17))
    (_ : cell m (cell m (fp + 64)) = cell m (fp + 65))
    (_ : In m (cell m (fp + 64)))
    (c11x9 : cell m (cell m (fp + 67) + 2) = cell m (fp + 58))
    (_ : In m (cell m (fp + 67) + 2))
    (c11x10 : cell m (cell m (fp + 67) + 3) = cell m (fp + 62))
    (_ : In m (cell m (fp + 67) + 3))
    (c11x11 : cell m (cell m (fp + 67) + 4) = 0)
    (_ : In m (cell m (fp + 67) + 4))
    (c12x0 : cell m (cell m (fp + 67) + 5) = natToF sub)
    (_ : In m (cell m (fp + 67) + 5))
    (c12x1 : cell m (cell m (fp + 67) + 6) = natToF (2 ^ sub))
    (_ : In m (cell m (fp + 67) + 6))
    (c12x2 : cell m (cell m (fp + 67) + 7) = cell m (fp + 50))
    (_ : In m (cell m (fp + 67) + 7))
    (c12x3 : cell m (cell m (fp + 67) + 8) = cell m (fp + 48))
    (_ : In m (cell m (fp + 67) + 8))
    (c12x4 : cell m (cell m (fp + 67) + 9) = cell m (fp + 63))
    (_ : In m (cell m (fp + 67) + 9))
    (_ : cell m (cell m (fp + 67) + 10) = cell m (fp + 65))
    (_ : In m (cell m (fp + 67) + 10))
    (c12p :  sh.queryBits.getD sh.rounds 0 < 31 ∧ cell m (cell m (fp + 67) + 10) = natToF (sh.queryBits.getD sh.rounds 0) ∧ sub < 10 ∧ cell m (cell m (fp + 67) + 5) = natToF sub ∧ (cell m (cell m (fp + 67) + 6) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 67) + 6) = natToF k))
    (c12k : Stir.Spec permute m heights (cell m (fp + 67)))
    (c13x0 : cell m (cell m (fp + 67) + 11) = cell m (fp + 66))
    (_ : In m (cell m (fp + 67) + 11))
    (c13x1 : cell m (cell m (fp + 67) + 12) = cell m (fp + 68))
    (_ : In m (cell m (fp + 67) + 12))
    (c13x2 : cell m (cell m (fp + 67) + 13) = cell m (fp + 69))
    (_ : In m (cell m (fp + 67) + 13))
    (c13x3 : cell m (fp + 70) = cell m (fp + 40) + cell m (fp + 17))
    (c13x4 : cell m (cell m (fp + 70)) = cell m (fp + 68))
    (_ : In m (cell m (fp + 70)))
    (c13x5 : cell m (cell m (fp + 70)) = cell m (fp + 71))
    (_ : In m (cell m (fp + 70)))
    (c13x8 : cell m (cell m (fp + 72) + 2) = 0)
    (_ : In m (cell m (fp + 72) + 2))
    (c13x9 : cell m (cell m (fp + 72) + 3) = cell m (fp + 60))
    (_ : In m (cell m (fp + 72) + 3))
    (c13x10 : cell m (cell m (fp + 72) + 4) = cell m (fp + 69))
    (_ : In m (cell m (fp + 72) + 4))
    (c13x11 : cell m (cell m (fp + 72) + 5) = cell m (fp + 71))
    (_ : In m (cell m (fp + 72) + 5))
    (c14x0 : cell m (cell m (fp + 72) + 6) = cell m (fp + 19))
    (_ : In m (cell m (fp + 72) + 6))
    (_ : cell m (cell m (fp + 72) + 7) = cell m (fp + 17))
    (_ : In m (cell m (fp + 72) + 7))
    (_ : cell m (cell m (fp + 72) + 8) = cell m (fp + 20))
    (_ : In m (cell m (fp + 72) + 8))
    (c14x3 : cell m (cell m (fp + 72) + 9) = cell m (fp + 62))
    (_ : In m (cell m (fp + 72) + 9))
    (c14p : ∃ k, lo ≤ k ∧ k < hi ∧ cell m (cell m (fp + 72) + 6) = natToF k)
    (c14k : Finals.Spec m lo hi K₃ (cell m (fp + 72)))
    (c15x2 : cell m (cell m (fp + 73) + 2) = cell m (fp + 66))
    (_ : In m (cell m (fp + 73) + 2))
    (c15x3 : cell m (cell m (fp + 73) + 3) = cell m (fp + 19))
    (_ : In m (cell m (fp + 73) + 3))
    (c15x4 : cell m (cell m (fp + 73) + 4) = cell m (fp + 54))
    (_ : In m (cell m (fp + 73) + 4))
    (c15k : PlainSumcheck.Spec permute m (cell m (fp + 73)))
    (c16x0 : cell m (cell m (fp + 73) + 5) = cell m (fp + 9))
    (_ : In m (cell m (fp + 73) + 5))
    (c16x1 : cell m (cell m (fp + 73) + 6) = cell m (fp + 74))
    (_ : In m (cell m (fp + 73) + 6))
    (c16x2 : cell m (cell m (fp + 73) + 7) = cell m (fp + 13))
    (_ : In m (cell m (fp + 73) + 7))
    (c16x3 : cell m (cell m (fp + 57) + 1) = cell m (fp + 74))
    (_ : In m (cell m (fp + 57) + 1))
    (_ : cell m (fp + 75) = 5 * cell m (fp + 3))
    (c16x5 : cell m (cell m (fp + 76)) = cell m (fp + 10))
    (_ : In m (cell m (fp + 76)))
    (c16x8 : cell m (cell m (fp + 77) + 2) = 0)
    (_ : In m (cell m (fp + 77) + 2))
    (c16x9 : cell m (cell m (fp + 77) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 77) + 3))
    (c16x10 : cell m (cell m (fp + 77) + 4) = cell m (fp + 35))
    (_ : In m (cell m (fp + 77) + 4))
    (_ : cell m (cell m (fp + 77) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 77) + 5))
    (c17x0 : cell m (cell m (fp + 77) + 6) = cell m (fp + 76))
    (_ : In m (cell m (fp + 77) + 6))
    (c17x1 : cell m (cell m (fp + 77) + 7) = cell m (fp + 34))
    (_ : In m (cell m (fp + 77) + 7))
    (c17k : Concat.Spec m K₄ (cell m (fp + 77)))
    (c18x0 : cell m (fp + 79) = cell m (fp + 76) + cell m (fp + 17))
    (c18x1 : cell m (cell m (fp + 79) + 1) = cell m (fp + 78))
    (_ : In m (cell m (fp + 79) + 1))
    (c18x4 : cell m (cell m (fp + 80) + 2) = 0)
    (_ : In m (cell m (fp + 80) + 2))
    (c18x5 : cell m (cell m (fp + 80) + 3) = cell m (fp + 38))
    (_ : In m (cell m (fp + 80) + 3))
    (c18x6 : cell m (cell m (fp + 80) + 4) = cell m (fp + 19))
    (_ : In m (cell m (fp + 80) + 4))
    (c18x7 : cell m (cell m (fp + 80) + 5) = cell m (fp + 17))
    (_ : In m (cell m (fp + 80) + 5))
    (c18x8 : cell m (cell m (fp + 80) + 6) = cell m (fp + 78))
    (_ : In m (cell m (fp + 80) + 6))
    (c18k : Last.Spec m K₅ (cell m (fp + 80)))
    (c19x0 : cell m (cell m (fp + 29)) = cell m (fp + 81))
    (_ : In m (cell m (fp + 29)))
    (_ : cell m (fp + 82) = 5 * cell m (fp + 81))
    (c19x4 : cell m (cell m (fp + 84) + 2) = 0)
    (_ : In m (cell m (fp + 84) + 2))
    (c19x5 : cell m (cell m (fp + 84) + 3) = cell m (fp + 83))
    (_ : In m (cell m (fp + 84) + 3))
    (c19x6 : cell m (cell m (fp + 84) + 4) = cell m (fp + 10))
    (_ : In m (cell m (fp + 84) + 4))
    (c19x7 : cell m (cell m (fp + 84) + 5) = cell m (fp + 3))
    (_ : In m (cell m (fp + 84) + 5))
    (_ : cell m (cell m (fp + 84) + 6) = cell m (fp + 29))
    (_ : In m (cell m (fp + 84) + 6))
    (c19x9 : cell m (cell m (fp + 84) + 7) = cell m (fp + 6))
    (_ : In m (cell m (fp + 84) + 7))
    (c19x10 : cell m (cell m (fp + 84) + 8) = cell m (fp + 81))
    (_ : In m (cell m (fp + 84) + 8))
    (c19p : ∃ k, 1 ≤ k ∧ k < 33 ∧ cell m (cell m (fp + 84) + 5) = natToF k)
    (c19k : Oods.Spec m K₆ (cell m (fp + 84)))
    (_ : cell m (fp + 85) = fp + 86)
    (c20x3 : cell m (cell m (fp + 91) + 2) = cell m (fp + 83))
    (_ : In m (cell m (fp + 91) + 2))
    (c20x4 : cell m (cell m (fp + 91) + 3) = cell m (fp + 7))
    (_ : In m (cell m (fp + 91) + 3))
    (c20x5 : cell m (cell m (fp + 91) + 4) = cell m (fp + 85))
    (_ : In m (cell m (fp + 91) + 4))
    (c20x6 : cell m (cell m (fp + 91) + 5) = cell m (fp + 81))
    (_ : In m (cell m (fp + 91) + 5))
    (_ : cell m (cell m (fp + 91) + 5) = 512 ∨ ∃ k, 1 ≤ k ∧ k < 400 ∧ cell m (cell m (fp + 91) + 5) = natToF k)
    (c20k : DotEE.Spec m (cell m (fp + 91)))
    (_ : cell m (fp + 92) = 3 * cell m (fp + 34))
    (c21x1 : cell m (cell m (fp + 93)) = cell m (fp + 3))
    (_ : In m (cell m (fp + 93)))
    (c21x2 : cell m (cell m (fp + 93) + 1) = cell m (fp + 10))
    (_ : In m (cell m (fp + 93) + 1))
    (c21x3 : cell m (cell m (fp + 93) + 2) = cell m (fp + 85))
    (_ : In m (cell m (fp + 93) + 2))
    (c21x6 : cell m (cell m (fp + 94) + 2) = 0)
    (_ : In m (cell m (fp + 94) + 2))
    (c21x7 : cell m (cell m (fp + 94) + 3) = cell m (fp + 41))
    (_ : In m (cell m (fp + 94) + 3))
    (c21x8 : cell m (cell m (fp + 94) + 4) = cell m (fp + 39))
    (_ : In m (cell m (fp + 94) + 4))
    (c21x9 : cell m (cell m (fp + 94) + 5) = cell m (fp + 40))
    (_ : In m (cell m (fp + 94) + 5))
    (c21x10 : cell m (cell m (fp + 94) + 6) = cell m (fp + 93))
    (_ : In m (cell m (fp + 94) + 6))
    (_ : cell m (cell m (fp + 94) + 7) = cell m (fp + 35))
    (_ : In m (cell m (fp + 94) + 7))
    (c22x0 : cell m (cell m (fp + 94) + 8) = cell m (fp + 17))
    (_ : In m (cell m (fp + 94) + 8))
    (_ : cell m (cell m (fp + 94) + 9) = cell m (fp + 29))
    (_ : In m (cell m (fp + 94) + 9))
    (_ : cell m (cell m (fp + 94) + 10) = cell m (fp + 20))
    (_ : In m (cell m (fp + 94) + 10))
    (c22p :  ∃ r ≤ sh.rounds, cell m (cell m (fp + 94) + 2) = natToF r ∧ cell m (cell m (fp + 94) + 8) = natToF sh.rounds ∧ Listed m sh.folds (cell m (cell m (fp + 94) + 7)) ∧ Listed m sh.oods (cell m (cell m (fp + 94) + 9)) ∧ Listed m sh.queries (cell m (cell m (fp + 94) + 10)) ∧ cell m (cell m (cell m (fp + 94) + 6) + 3 * cell m (cell m (fp + 94) + 2)) = natToF (sh.left r))
    (c22k : Carry.Spec m sh K₇ (cell m (fp + 94)))
    (c23x0 : cell m (fp + 95) = 3 * cell m (fp + 17))
    (c23x1 : cell m (fp + 96) = cell m (fp + 93) + cell m (fp + 95))
    (c23x2 : cell m (cell m (fp + 96) + 2) = cell m (fp + 11))
    (_ : In m (cell m (fp + 96) + 2))
    (_ : cell m (fp + 100) = 7 * cell m (fp + 19))
    (c23i : ℕ)
    (_ : lo ≤ c23i)
    (c23lt : c23i < hi)
    (c23a : cell m (fp + 19) = natToF c23i)
    (c23t :  cell m (cell m (fp + 38) + cell m (fp + 17) + 1) = cell m (fp + 98) ∧ CoeffEval m c23i (cell m (fp + 60)) (cell m (fp + 98)) (cell m (fp + 12))) :
    Spec permute m heights cut first less sub lo hi sh op fp := by
  obtain ⟨-, e17, hf, e19⟩ := c7p
  have h46 : cell m (fp + 46) = cell m (fp + 43) + 4 * natToF sh.rounds := by rw [c8x0, c1x1, e17]
  have h57 : cell m (fp + 57) = cell m (fp + 38) + natToF sh.rounds := by rw [c10x3, e17]
  have q62 : cell m (fp + 62) = natToF (sh.queries.getD sh.rounds 0) :=
    WhirRounds.Listed.at c1t op.ok.queries.1 e17 c11x2 c11x3
  have lo0 : 0 < sh.oods.length := Nat.zero_lt_of_lt op.ok.oods.1
  have ho : Listed m sh.oods (cell m (fp + 29)) := by
    rw [← c4x0]
    exact c3k
  have o81 : cell m (fp + 81) = natToF (sh.oods.getD 0 0) :=
    WhirRounds.Listed.at ho lo0 (i := 0) rfl (add_zero _).symm c19x0
  have bd := op.bounds
  have top := op.top
  have ek : c23i = sh.left (sh.rounds + 1) :=
    natToF_inj (by omega) (by omega) (c23a.symm.trans e19)
  refine ⟨cell m (fp + 41), cell m (fp + 38), cell m (fp + 39), cell m (fp + 40), cell m (fp + 43), cell m (fp + 76), cell m (fp + 83), cell m (fp + 85), cell m (fp + 93), cell m (fp + 55), cell m (fp + 59), cell m (fp + 72), cell m (fp + 73), cell m (fp + 77), cell m (fp + 80), cell m (fp + 84), cell m (fp + 91), cell m (fp + 94), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨c6x2, c6x3, c6x4, c6x6.trans c6x5, c6x9, c6x10, c6x11, c7x0, c7x1, c7x2, c7k⟩
  · exact ⟨by rw [c8x9, ← c8x1, h46], c8x10, by rw [c8x11, ← c8x3, h46], c9k,
      by rw [c10x1, ← c10x4, h57]⟩
  · exact ⟨c10x7.trans c10x0.symm, c10k⟩
  · exact ⟨c11x9.trans c11x0.symm, c11x10.trans q62, c11x11, c12x0, c12x1,
      by rw [c12x2, ← c8x4, h46], by rw [c12x3, ← c8x2, h46], by rw [c12x4, ← c11x4, h57],
      c12p.2.1, c12k, by rw [c13x1, ← c13x4, c13x3, e17]⟩
  · exact ⟨c13x8, c13x9.trans c11x1.symm, c13x10.trans c13x2.symm,
      c13x11.trans (c13x5.symm.trans (c13x4.trans c13x1.symm)), c14x0.trans e19,
      c14x3.trans q62, c14k⟩
  · exact ⟨c15x2.trans c13x0.symm, c15x3.trans e19, c15x4.trans c10x2.symm, c15k,
      by rw [c16x1, ← c16x3, h57], c16x0.symm, c16x2.symm⟩
  · exact ⟨c16x5, c16x8, c16x9, by rw [c16x10]; exact hf, c17x0,
      by rw [c17x1, c5x0, e17, natToF_succ], c17k, c18x4, c18x5, c18x6.trans e19,
      c18x7.trans e17, by rw [c18x8, ← c18x1, c18x0, e17], c18k⟩
  · exact ⟨c19x4, c19x5, c19x6, c19x7.trans hnv, c19x9, c19x10.trans o81, c19k, c20x3, c20x4,
      c20x5, c20x6.trans o81, c20k⟩
  · exact ⟨c21x1.trans hnv, c21x2, c21x3, c21x6, c21x7, c21x8, c21x9, c21x10, c22x0.trans e17,
      c22k, by rw [← c23x2, c23x1, c23x0, e17]⟩
  · rw [c11x1, ← e17, c23t.1, ← ek]
    exact c23t.2

end Open

end ZkGuest
