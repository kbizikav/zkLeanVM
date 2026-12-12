module

public import ZkGuest.Sumcheck
public import ZkGuest.Loop

@[expose] public section

/-!
# The sumchecks whose count of rounds is the caller's

`sumcheck_verify` with its helper, and `sumcheck_verify_with_grinding` (whir.py), of degree two:
each a loop of rounds (`tools/gen_guest.py`, `sumloop`). The states and the targets go from round
to round through an array, two cells a round; the challenges are written from the first round's
up. With grinding, a proof of work is between a round's polynomial and its challenge.
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (permute : List F → List F) (m : Memory)

/-- **A round of sumcheck with a proof of work**: as `Round`, but the challenge is the rate of
the state at `new`, after the proof of work on the state that has absorbed the polynomial. -/
def GRound (deg b : ℕ) (fs target new target' r : F) : Prop :=
  ∃ tp mid, Received permute m ((5 * (deg + 1) + 7) / 8) fs mid tp
    ∧ (∀ i, 5 * (deg + 1) ≤ i → i < 8 * ((5 * (deg + 1) + 7) / 8) → cell m (tp + natToF i) = 0)
    ∧ (efs m tp (deg + 1)).headD 0 + Verifier.sum (efs m tp (deg + 1)) = ef m target
    ∧ Ground permute m b mid new
    ∧ ef m target' = evalUnivariate (efs m tp (deg + 1)) (ef m (new + 8))
    ∧ ef m r = ef m (new + 8)

/-- A round with a proof of work, from what its instructions say. -/
theorem ground_of {deg k b : ℕ} {fs T mid new T' R S c : F} (hones : Ones m) (h32 : ef m 32 = 1)
    (hdeg : deg < 32) (hr : Received permute m k fs mid c) (hk : k = (5 * (deg + 1) + 7) / 8)
    (hz : ∀ i, 5 * (deg + 1) ≤ i → i < 8 * k → cell m (c + natToF i) = 0)
    (hsum : ef m S = extVal m .dotProduct true 37 c 0 (deg + 1))
    (hadd : ef m T = ef m S + ef m c) (hg : Ground permute m b mid new)
    (hh : HornerAt m (ef m (new + 8)) c deg (c + natToF (5 * deg)) T')
    (hcopy : ef m R = ef m (new + 8) * ef m 32) : GRound permute m deg b fs T new T' R := by
  subst hk
  have hhead : (efs m c (deg + 1)).headD 0 = ef m c := by
    simp [efs, List.range_succ_eq_map, natToF_zero]
  refine ⟨c, mid, hr, hz, ?_, hg, ?_, by rw [hcopy, h32, mul_one]⟩
  · rw [hadd, hsum, extVal_ones m hones c (deg + 1) 0 (by omega), sum_eq, hhead, add_comm]
    simp only [efs, Nat.zero_add]
  · rw [HornerAt.eval m hh, evalUnivariate_efs]

/-- The round `i`, of the kind `R`: its states and targets are in the array at `carry`, two
cells a round, and its challenge is the `i`-th at `ch`. -/
def RoundAt (R : F → F → F → F → F → Prop) (carry ch i : F) : Prop :=
  R (cell m (carry + 2 * i)) (cell m (carry + 2 * i + 1)) (cell m (carry + 2 * i + 2))
    (cell m (carry + 2 * i + 3)) (ch + 5 * i)

/-- **A sumcheck of `n` rounds** of the kind `R`, from the state at `fs` and the target at
`target` to those at `new` and `target'`, the challenges at `ch`. -/
def Summed (R : F → F → F → F → F → Prop) (n fs target new target' ch : F) : Prop :=
  ∃ carry k, n = natToF k ∧ cell m carry = fs ∧ cell m (carry + 1) = target
    ∧ cell m (carry + 2 * n) = new ∧ cell m (carry + 2 * n + 1) = target'
    ∧ ∀ j < k, RoundAt m R carry ch (natToF j)

variable {m} in
/-- A round's states, targets and challenge are where the array and the round say. -/
theorem roundAt_of {R : F → F → F → F → F → Prop} {carry ch i d p fs T new T' r q : F}
    (e0 : d = 2 * i) (e1 : p = carry + d) (g0 : cell m p = fs) (g1 : cell m (p + 1) = T)
    (g2 : cell m (p + 2) = new) (g3 : cell m (p + 3) = T') (e2 : q = 5 * i) (e3 : r = ch + q)
    (h : R fs T new T' r) : RoundAt m R carry ch i := by
  subst e0 e1 e2 e3 g0 g1 g2 g3
  exact h

/-- Horner's rule on three coefficients, as a round of degree two runs it. -/
theorem horner2 {x : EF} {c a b a' out : F} (h1 : ef m a = ef m (c + 10) * x)
    (h2 : ef m b = ef m a + ef m (c + 5)) (h3 : ef m a' = ef m b * x)
    (h4 : ef m out = ef m a' + ef m c) : HornerAt m x c 2 (c + natToF (5 * 2)) out :=
  .succ m h1 h2 (.succ m h3 (by simpa only [Nat.mul_zero, natToF_zero, add_zero] using h4)
    (.zero m))

namespace GroundRounds

/-! A loop's frame has the round at 2, the array of states and targets at 3, the challenges at 4,
the bits of the proof of work at 5, and the count of rounds at 6; the next turn's is at `K`. -/

/-- The bits of the proof of work are `b`. -/
def Inv (_ : List F → List F) (m : Memory) (b : ℕ) (_ : F) (fp : F) : Prop :=
  cell m (fp + 5) = natToF b

/-- The loop leaves at the count of rounds. -/
def Exit (_ : List F → List F) (m : Memory) (_ : ℕ) (_ : F) (fp : F) : Prop :=
  cell m (fp + 2) = cell m (fp + 6)

/-- **A turn**: the frame's round, and the next turn has the frame's values, one round on. -/
def Body (permute : List F → List F) (m : Memory) (b : ℕ) (K : F) (fp : F) : Prop :=
  RoundAt m (GRound permute m 2 b) (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 2))
    ∧ cell m (cell m (fp + K) + 2) = cell m (fp + 2) + 1
    ∧ cell m (cell m (fp + K) + 3) = cell m (fp + 3)
    ∧ cell m (cell m (fp + K) + 4) = cell m (fp + 4)
    ∧ cell m (cell m (fp + K) + 5) = cell m (fp + 5)
    ∧ cell m (cell m (fp + K) + 6) = cell m (fp + 6)

/-- **What a loop leaves**: the rounds from the frame's to the count. -/
def Spec (permute : List F → List F) (m : Memory) (b : ℕ) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 6) = cell m (fp + 2) + natToF k ∧ ∀ j < k,
    RoundAt m (GRound permute m 2 b) (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 2) + natToF j)

variable (b : ℕ) (K : F) {fp : F}

theorem exit_z
    (_ : m.size ≤ 2 ^ 26) (_ : Ones m) (_ : ef m 32 = 1) (b' : ℕ) (_ : b' < 31)
    (_ : Inv permute m b K fp)
    (c0x0 : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 6))
    (c0x1 : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (c0x2 : 1 = cell m (fp + 10) + cell m (fp + 9))
    (c0x3 : 0 = cell m (fp + 10) * cell m (fp + 7))
    (cz : cell m (fp + 9) = 0) : Exit permute m b K fp :=
  eq_of_test c0x0 c0x1 c0x2 c0x3 cz

theorem body_o
    (_ : m.size ≤ 2 ^ 26) (hones : Ones m) (h32 : ef m 32 = 1) (b' : ℕ) (_ : b' < 31)
    (inv : Inv permute m b K fp)
    (_ : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 6))
    (_ : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (_ : 1 = cell m (fp + 10) + cell m (fp + 9))
    (_ : 0 = cell m (fp + 10) * cell m (fp + 7))
    (_ : cell m (fp + 9) = 1)
    (e0 : cell m (fp + 11) = 2 * cell m (fp + 2))
    (e1 : cell m (fp + 12) = cell m (fp + 3) + cell m (fp + 11))
    (g0 : cell m (cell m (fp + 12)) = cell m (fp + 13))
    (_ : In m (cell m (fp + 12)))
    (g1 : cell m (cell m (fp + 12) + 1) = cell m (fp + 14))
    (_ : In m (cell m (fp + 12) + 1))
    (r2 : cell m (cell m (fp + 15) + 2) = cell m (fp + 13))
    (_ : In m (cell m (fp + 15) + 2))
    (rk : Received permute m 2 (cell m (cell m (fp + 15) + 2)) (cell m (cell m (fp + 15) + 3))
      (cell m (cell m (fp + 15) + 4)))
    (r3 : cell m (cell m (fp + 15) + 3) = cell m (fp + 16))
    (_ : In m (cell m (fp + 15) + 3))
    (r4 : cell m (cell m (fp + 15) + 4) = cell m (fp + 17))
    (_ : In m (cell m (fp + 15) + 4))
    (z : cell m (cell m (fp + 17) + 15) = 0)
    (_ : In m (cell m (fp + 17) + 15))
    (es : cell m (fp + 18) = fp + 19)
    (hsum : ef m (fp + 19) = extVal m ExtensionOp.dotProduct true 37 (cell m (fp + 17)) 0 3)
    (hadd : ef m (cell m (fp + 14)) = ef m (cell m (fp + 18)) + ef m (cell m (fp + 17)))
    (k2 : cell m (cell m (fp + 25) + 2) = cell m (fp + 16))
    (_ : In m (cell m (fp + 25) + 2))
    (_ : cell m (cell m (fp + 25) + 3) = cell m (fp + 5))
    (_ : In m (cell m (fp + 25) + 3))
    (gk : Ground permute m b (cell m (cell m (fp + 25) + 2)) (cell m (cell m (fp + 25) + 4)))
    (k4 : cell m (cell m (fp + 25) + 4) = cell m (fp + 24))
    (_ : In m (cell m (fp + 25) + 4))
    (st : cell m (fp + 26) = cell m (fp + 24))
    (er : cell m (fp + 27) = cell m (fp + 26) + 8)
    (ea : cell m (fp + 28) = fp + 29)
    (e39 : cell m (fp + 39) = cell m (fp + 17) + 10)
    (e40 : cell m (fp + 40) = fp + 41)
    (h1 : ef m (fp + 41) = ef m (cell m (fp + 39)) * ef m (cell m (fp + 27)))
    (e46 : cell m (fp + 46) = cell m (fp + 17) + 5)
    (h2 : ef m (fp + 29) = ef m (cell m (fp + 40)) + ef m (cell m (fp + 46)))
    (e47 : cell m (fp + 47) = fp + 48)
    (h3 : ef m (fp + 48) = ef m (cell m (fp + 28)) * ef m (cell m (fp + 27)))
    (e53 : cell m (fp + 53) = cell m (fp + 28) + 5)
    (h4 : ef m (fp + 34) = ef m (cell m (fp + 47)) + ef m (cell m (fp + 17)))
    (e54 : cell m (fp + 54) = cell m (fp + 53))
    (eq : cell m (fp + 56) = 5 * cell m (fp + 2))
    (ech : cell m (fp + 55) = cell m (fp + 4) + cell m (fp + 56))
    (hcopy : ef m (cell m (fp + 55)) = ef m (cell m (fp + 27)) * ef m 32)
    (g2 : cell m (cell m (fp + 12) + 2) = cell m (fp + 26))
    (_ : In m (cell m (fp + 12) + 2))
    (g3 : cell m (cell m (fp + 12) + 3) = cell m (fp + 54))
    (_ : In m (cell m (fp + 12) + 3))
    (i1 : cell m (fp + 57) = cell m (fp + 2) + 1)
    (n2 : cell m (cell m (fp + K) + 2) = cell m (fp + 57))
    (_ : In m (cell m (fp + K) + 2))
    (n3 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (n4 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (n5 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5))
    (n6 : cell m (cell m (fp + K) + 6) = cell m (fp + 6))
    (_ : In m (cell m (fp + K) + 6)) :
    Body permute m b K fp ∧ Inv permute m b K (cell m (fp + K)) := by
  rw [r2, r3, r4] at rk
  rw [es] at hadd
  rw [e39, er, st] at h1
  rw [e40, e46] at h2
  rw [ea, er, st] at h3
  rw [e47] at h4
  rw [er, st] at hcopy
  rw [k2, k4] at gk
  have r : GRound permute m 2 b (cell m (fp + 13)) (cell m (fp + 14)) (cell m (fp + 24)) (fp + 34) (cell m (fp + 55)) :=
    ground_of permute m hones h32 (by decide) rk rfl
      (by intro i h1 h2; interval_cases i; exact z) hsum hadd gk
      (horner2 m h1 h2 h3 h4) hcopy
  exact ⟨⟨roundAt_of e0 e1 g0 g1 (g2.trans st)
    (g3.trans (by simp only [e54, e53, ea, add_assoc]; rfl)) eq ech r,
    n2.trans i1, n3, n4, n5, n6⟩, n5.trans inv⟩

theorem spec (h : ∃ k, (∀ j < k, Body permute m b K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit permute m b K ((fun fp => cell m (fp + K))^[k] fp)) : Spec permute m b K fp := by
  obtain ⟨k, fr, h0, nx, hb, he⟩ := frames h
  subst h0
  have nx : ∀ j, cell m (fr j + K) = fr (j + 1) := nx
  have h2 : ∀ j ≤ k, cell m (fr j + 2) = cell m (fr 0 + 2) + natToF j :=
    iter_count (f := fun j => cell m (fr j + 2)) fun j hj => by
      show cell m (fr (j + 1) + 2) = cell m (fr j + 2) + 1
      rw [← nx]
      exact (hb j hj).2.1
  have hc : ∀ c : F, (∀ j < k, cell m (cell m (fr j + K) + c) = cell m (fr j + c)) →
      ∀ j ≤ k, cell m (fr j + c) = cell m (fr 0 + c) := fun c hc =>
    iter_const (f := fun j => cell m (fr j + c)) fun j hj => by
      show cell m (fr (j + 1) + c) = cell m (fr j + c)
      rw [← nx]
      exact hc j hj
  have h3 := hc 3 fun j hj => (hb j hj).2.2.1
  have h4 := hc 4 fun j hj => (hb j hj).2.2.2.1
  have hn := hc 6 fun j hj => (hb j hj).2.2.2.2.2
  refine ⟨k, ?_, fun j hj => ?_⟩
  · rw [← hn k le_rfl, ← h2 k le_rfl]
    exact he.symm
  · have h := (hb j hj).1
    rw [h2 j hj.le, h3 j hj.le, h4 j hj.le] at h
    exact h

end GroundRounds

namespace PlainRounds

/-! A loop's frame has the round at 2, the array of states and targets at 3, the challenges at 4,
and the count of rounds at 5; the next turn's is at `K`. -/

/-- The loop leaves at the count of rounds. -/
def Exit (_ : List F → List F) (m : Memory) (_ : F) (fp : F) : Prop :=
  cell m (fp + 2) = cell m (fp + 5)

/-- **A turn**: the frame's round, and the next turn has the frame's values, one round on. -/
def Body (permute : List F → List F) (m : Memory) (K : F) (fp : F) : Prop :=
  RoundAt m (Round permute m 2) (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 2))
    ∧ cell m (cell m (fp + K) + 2) = cell m (fp + 2) + 1
    ∧ cell m (cell m (fp + K) + 3) = cell m (fp + 3)
    ∧ cell m (cell m (fp + K) + 4) = cell m (fp + 4)
    ∧ cell m (cell m (fp + K) + 5) = cell m (fp + 5)

/-- **What a loop leaves**: the rounds from the frame's to the count. -/
def Spec (permute : List F → List F) (m : Memory) (_ : F) (fp : F) : Prop :=
  ∃ k, cell m (fp + 5) = cell m (fp + 2) + natToF k ∧ ∀ j < k,
    RoundAt m (Round permute m 2) (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 2) + natToF j)

variable (K : F) {fp : F}

theorem exit_z
    (_ : Ones m) (_ : ef m 32 = 1)
    (c0x0 : cell m (fp + 2) = cell m (fp + 6) + cell m (fp + 5))
    (c0x1 : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (c0x2 : 1 = cell m (fp + 9) + cell m (fp + 8))
    (c0x3 : 0 = cell m (fp + 9) * cell m (fp + 6))
    (cz : cell m (fp + 8) = 0) : Exit permute m K fp :=
  eq_of_test c0x0 c0x1 c0x2 c0x3 cz

theorem body_o
    (hones : Ones m) (h32 : ef m 32 = 1)
    (_ : cell m (fp + 2) = cell m (fp + 6) + cell m (fp + 5))
    (_ : cell m (fp + 8) = cell m (fp + 6) * cell m (fp + 7))
    (_ : 1 = cell m (fp + 9) + cell m (fp + 8))
    (_ : 0 = cell m (fp + 9) * cell m (fp + 6))
    (_ : cell m (fp + 8) = 1)
    (e0 : cell m (fp + 10) = 2 * cell m (fp + 2))
    (e1 : cell m (fp + 11) = cell m (fp + 3) + cell m (fp + 10))
    (g0 : cell m (cell m (fp + 11)) = cell m (fp + 12))
    (_ : In m (cell m (fp + 11)))
    (g1 : cell m (cell m (fp + 11) + 1) = cell m (fp + 13))
    (_ : In m (cell m (fp + 11) + 1))
    (r2 : cell m (cell m (fp + 14) + 2) = cell m (fp + 12))
    (_ : In m (cell m (fp + 14) + 2))
    (rk : Received permute m 2 (cell m (cell m (fp + 14) + 2)) (cell m (cell m (fp + 14) + 3))
      (cell m (cell m (fp + 14) + 4)))
    (r3 : cell m (cell m (fp + 14) + 3) = cell m (fp + 15))
    (_ : In m (cell m (fp + 14) + 3))
    (r4 : cell m (cell m (fp + 14) + 4) = cell m (fp + 16))
    (_ : In m (cell m (fp + 14) + 4))
    (z : cell m (cell m (fp + 16) + 15) = 0)
    (_ : In m (cell m (fp + 16) + 15))
    (es : cell m (fp + 17) = fp + 18)
    (hsum : ef m (fp + 18) = extVal m ExtensionOp.dotProduct true 37 (cell m (fp + 16)) 0 3)
    (hadd : ef m (cell m (fp + 13)) = ef m (cell m (fp + 17)) + ef m (cell m (fp + 16)))
    (st : cell m (fp + 23) = cell m (fp + 15))
    (er : cell m (fp + 24) = cell m (fp + 23) + 8)
    (ea : cell m (fp + 25) = fp + 26)
    (e39 : cell m (fp + 36) = cell m (fp + 16) + 10)
    (e40 : cell m (fp + 37) = fp + 38)
    (h1 : ef m (fp + 38) = ef m (cell m (fp + 36)) * ef m (cell m (fp + 24)))
    (e46 : cell m (fp + 43) = cell m (fp + 16) + 5)
    (h2 : ef m (fp + 26) = ef m (cell m (fp + 37)) + ef m (cell m (fp + 43)))
    (e47 : cell m (fp + 44) = fp + 45)
    (h3 : ef m (fp + 45) = ef m (cell m (fp + 25)) * ef m (cell m (fp + 24)))
    (e53 : cell m (fp + 50) = cell m (fp + 25) + 5)
    (h4 : ef m (fp + 31) = ef m (cell m (fp + 44)) + ef m (cell m (fp + 16)))
    (e54 : cell m (fp + 51) = cell m (fp + 50))
    (eq : cell m (fp + 53) = 5 * cell m (fp + 2))
    (ech : cell m (fp + 52) = cell m (fp + 4) + cell m (fp + 53))
    (hcopy : ef m (cell m (fp + 52)) = ef m (cell m (fp + 24)) * ef m 32)
    (g2 : cell m (cell m (fp + 11) + 2) = cell m (fp + 23))
    (_ : In m (cell m (fp + 11) + 2))
    (g3 : cell m (cell m (fp + 11) + 3) = cell m (fp + 51))
    (_ : In m (cell m (fp + 11) + 3))
    (i1 : cell m (fp + 54) = cell m (fp + 2) + 1)
    (n2 : cell m (cell m (fp + K) + 2) = cell m (fp + 54))
    (_ : In m (cell m (fp + K) + 2))
    (n3 : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + K) + 3))
    (n4 : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + K) + 4))
    (n5 : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + K) + 5)) :
    Body permute m K fp := by
  rw [r2, r3, r4] at rk
  rw [es] at hadd
  rw [e39, er, st] at h1
  rw [e40, e46] at h2
  rw [ea, er, st] at h3
  rw [e47] at h4
  rw [er, st] at hcopy
  have r : Round permute m 2 (cell m (fp + 12)) (cell m (fp + 13)) (cell m (fp + 15)) (fp + 31) (cell m (fp + 52)) :=
    round_of permute m hones h32 (by decide) rk rfl
      (by intro i h1 h2; interval_cases i; exact z) hsum hadd
      (horner2 m h1 h2 h3 h4) hcopy
  exact ⟨roundAt_of e0 e1 g0 g1 (g2.trans st)
    (g3.trans (by simp only [e54, e53, ea, add_assoc]; rfl)) eq ech r,
    n2.trans i1, n3, n4, n5⟩

theorem spec (h : ∃ k, (∀ j < k, Body permute m K ((fun fp => cell m (fp + K))^[j] fp))
    ∧ Exit permute m K ((fun fp => cell m (fp + K))^[k] fp)) : Spec permute m K fp := by
  obtain ⟨k, fr, h0, nx, hb, he⟩ := frames h
  subst h0
  have nx : ∀ j, cell m (fr j + K) = fr (j + 1) := nx
  have h2 : ∀ j ≤ k, cell m (fr j + 2) = cell m (fr 0 + 2) + natToF j :=
    iter_count (f := fun j => cell m (fr j + 2)) fun j hj => by
      show cell m (fr (j + 1) + 2) = cell m (fr j + 2) + 1
      rw [← nx]
      exact (hb j hj).2.1
  have hc : ∀ c : F, (∀ j < k, cell m (cell m (fr j + K) + c) = cell m (fr j + c)) →
      ∀ j ≤ k, cell m (fr j + c) = cell m (fr 0 + c) := fun c hc =>
    iter_const (f := fun j => cell m (fr j + c)) fun j hj => by
      show cell m (fr (j + 1) + c) = cell m (fr j + c)
      rw [← nx]
      exact hc j hj
  have h3 := hc 3 fun j hj => (hb j hj).2.2.1
  have h4 := hc 4 fun j hj => (hb j hj).2.2.2.1
  have hn := hc 5 fun j hj => (hb j hj).2.2.2.2
  refine ⟨k, ?_, fun j hj => ?_⟩
  · rw [← hn k le_rfl, ← h2 k le_rfl]
    exact he.symm
  · have h := (hb j hj).1
    rw [h2 j hj.le, h3 j hj.le, h4 j hj.le] at h
    exact h

end PlainRounds

namespace GroundSumcheck

/-- **What `sumcheck_verify_with_grinding` leaves**: the rounds the cell at 3 counts, each with
its proof of work, from the state at 2 and the target at 4; the state after them is at 6, the
challenges at 7 and the last target at 8. -/
def Spec (permute : List F → List F) (m : Memory) (b : ℕ) (fp : F) : Prop :=
  Summed m (GRound permute m 2 b) (cell m (fp + 3)) (cell m (fp + 2)) (cell m (fp + 4))
    (cell m (fp + 6)) (cell m (fp + 8)) (cell m (fp + 7))

theorem of (b : ℕ) {K fp : F}
    (_ : m.size ≤ 2 ^ 26) (_ : Ones m) (_ : ef m 32 = 1) (b' : ℕ) (_ : b' < 31)
    (_ : cell m (fp + 5) = natToF b')
    (_ : cell m (fp + 9) = 5 * cell m (fp + 3))
    (_ : cell m (fp + 10) = cell m (fp + 3) + 1)
    (_ : cell m (fp + 11) = 2 * cell m (fp + 10))
    (g0 : cell m (cell m (fp + 12)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 12)))
    (g1 : cell m (cell m (fp + 12) + 1) = cell m (fp + 4))
    (_ : In m (cell m (fp + 12) + 1))
    (a2 : cell m (cell m (fp + 13) + 2) = 0)
    (_ : In m (cell m (fp + 13) + 2))
    (a3 : cell m (cell m (fp + 13) + 3) = cell m (fp + 12))
    (_ : In m (cell m (fp + 13) + 3))
    (a4 : cell m (cell m (fp + 13) + 4) = cell m (fp + 7))
    (_ : In m (cell m (fp + 13) + 4))
    (_ : cell m (cell m (fp + 13) + 5) = cell m (fp + 5))
    (_ : In m (cell m (fp + 13) + 5))
    (a6 : cell m (cell m (fp + 13) + 6) = cell m (fp + 3))
    (_ : In m (cell m (fp + 13) + 6))
    (k : GroundRounds.Spec permute m b K (cell m (fp + 13)))
    (e14 : cell m (fp + 14) = 2 * cell m (fp + 3))
    (e15 : cell m (fp + 15) = cell m (fp + 12) + cell m (fp + 14))
    (l0 : cell m (cell m (fp + 15)) = cell m (fp + 6))
    (_ : In m (cell m (fp + 15)))
    (l1 : cell m (cell m (fp + 15) + 1) = cell m (fp + 8))
    (_ : In m (cell m (fp + 15) + 1)) : Spec permute m b fp := by
  obtain ⟨k, hk, hr⟩ := k
  rw [a2, zero_add, a6] at hk
  rw [e15, e14] at l0 l1
  exact ⟨_, k, hk, g0, g1, l0, l1, fun j hj => by
    have h := hr j hj
    rwa [a2, zero_add, a3, a4] at h⟩

end GroundSumcheck

namespace PlainHelper

/-- **What `sumcheck_verify_helper` leaves**: the rounds the cell at 3 counts, from the state at
2 and the target at 4, the challenges at 5; the state after them is at 6 and the last target at
7. -/
def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  Summed m (Round permute m 2) (cell m (fp + 3)) (cell m (fp + 2)) (cell m (fp + 4))
    (cell m (fp + 6)) (cell m (fp + 7)) (cell m (fp + 5))

theorem of {K fp : F}
    (_ : Ones m) (_ : ef m 32 = 1)
    (_ : cell m (fp + 8) = cell m (fp + 3) + 1)
    (_ : cell m (fp + 9) = 2 * cell m (fp + 8))
    (g0 : cell m (cell m (fp + 10)) = cell m (fp + 2))
    (_ : In m (cell m (fp + 10)))
    (g1 : cell m (cell m (fp + 10) + 1) = cell m (fp + 4))
    (_ : In m (cell m (fp + 10) + 1))
    (a2 : cell m (cell m (fp + 11) + 2) = 0)
    (_ : In m (cell m (fp + 11) + 2))
    (a3 : cell m (cell m (fp + 11) + 3) = cell m (fp + 10))
    (_ : In m (cell m (fp + 11) + 3))
    (a4 : cell m (cell m (fp + 11) + 4) = cell m (fp + 5))
    (_ : In m (cell m (fp + 11) + 4))
    (a5 : cell m (cell m (fp + 11) + 5) = cell m (fp + 3))
    (_ : In m (cell m (fp + 11) + 5))
    (k : PlainRounds.Spec permute m K (cell m (fp + 11)))
    (e12 : cell m (fp + 12) = 2 * cell m (fp + 3))
    (e13 : cell m (fp + 13) = cell m (fp + 10) + cell m (fp + 12))
    (l0 : cell m (cell m (fp + 13)) = cell m (fp + 6))
    (_ : In m (cell m (fp + 13)))
    (l1 : cell m (cell m (fp + 13) + 1) = cell m (fp + 7))
    (_ : In m (cell m (fp + 13) + 1)) : Spec permute m fp := by
  obtain ⟨k, hk, hr⟩ := k
  rw [a2, zero_add, a5] at hk
  rw [e13, e12] at l0 l1
  exact ⟨_, k, hk, g0, g1, l0, l1, fun j hj => by
    have h := hr j hj
    rwa [a2, zero_add, a3, a4] at h⟩

end PlainHelper

namespace PlainSumcheck

/-- **What `sumcheck_verify` leaves**: as its helper, the state after the rounds at 5, the
challenges at 6 and the last target at 7. -/
def Spec (permute : List F → List F) (m : Memory) (fp : F) : Prop :=
  Summed m (Round permute m 2) (cell m (fp + 3)) (cell m (fp + 2)) (cell m (fp + 4))
    (cell m (fp + 5)) (cell m (fp + 7)) (cell m (fp + 6))

theorem of {fp : F}
    (_ : Ones m) (_ : ef m 32 = 1)
    (_ : cell m (fp + 8) = 5 * cell m (fp + 3))
    (a2 : cell m (cell m (fp + 9) + 2) = cell m (fp + 2))
    (_ : In m (cell m (fp + 9) + 2))
    (a3 : cell m (cell m (fp + 9) + 3) = cell m (fp + 3))
    (_ : In m (cell m (fp + 9) + 3))
    (a4 : cell m (cell m (fp + 9) + 4) = cell m (fp + 4))
    (_ : In m (cell m (fp + 9) + 4))
    (a5 : cell m (cell m (fp + 9) + 5) = cell m (fp + 6))
    (_ : In m (cell m (fp + 9) + 5))
    (k : PlainHelper.Spec permute m (cell m (fp + 9)))
    (a6 : cell m (cell m (fp + 9) + 6) = cell m (fp + 5))
    (_ : In m (cell m (fp + 9) + 6))
    (a7 : cell m (cell m (fp + 9) + 7) = cell m (fp + 7))
    (_ : In m (cell m (fp + 9) + 7)) : Spec permute m fp := by
  rw [PlainHelper.Spec, a2, a3, a4, a5, a6, a7] at k
  exact k

end PlainSumcheck

end ZkGuest
