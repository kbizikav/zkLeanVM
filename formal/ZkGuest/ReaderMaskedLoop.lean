module

public import ZkGuest.MaskedSum
public import ZkGuest.ReaderSumcheck
public import ZkGuest.ReaderPrefix

@[expose] public section

/-! An execution may loop beyond the first representative of its field counter. Only the prefix up to the requested count is used. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def block (a : F) (i : ℕ) := a + 4 * natToF i

def padRow (a : F) (d i : ℕ) := a + natToF (5 * (i * (d + 1)))

def checkAt (a : F) (n i : ℕ) := a + natToF (5 * (n - 1 - i))

def Loop (m : Memory) (d n : ℕ) (carry ch pads : F) :=
  ∀ i < n, MaskedRounds.Trial Poseidon.permute m d carry ch pads (natToF n) (natToF i)

variable {m : Memory} {carry ch pads : F} {d n : ℕ}

theorem block_succ (a : F) (i : ℕ) : block a (i + 1) = block a i + 4 := by
  rw [block, block, natToF_add, show natToF 1 = 1 from rfl, mul_add, mul_one, add_assoc]

theorem trial_at (h : Loop m d n carry ch pads) (i : ℕ) (hi : i < n) :
    let p := block carry i
    let mask := padRow pads d i
    let r := checkAt ch n i
    Round Poseidon.permute m d (cell m p) (cell m (p + 1))
      (cell m (p + 4)) (cell m (p + 5)) r ∧
    ef m (cell m (p + 6)) = ef m (cell m (p + 2)) + MaskedRounds.maskSumAt m mask d ∧
    ef m (cell m (p + 7)) = ef m (cell m (p + 3)) +
      evalUnivariate (efs m mask (d + 1)) (ef m r) := by
  have rev : natToF n - 1 - natToF i = natToF (n - 1 - i) := by
    have eq : natToF n = natToF (n - 1 - i) + natToF i + natToF 1 := by
      rw [← natToF_add, ← natToF_add]; congr 1; omega
    rw [eq, show natToF 1 = 1 from rfl, add_sub_cancel_right, add_sub_cancel_right]
  have trial := h i hi
  dsimp only [MaskedRounds.Trial] at trial
  rw [rev, mul_comm (natToF (d + 1))] at trial
  simp only [block, checkAt, padRow, natToF_mul, show natToF 5 = 5 from rfl]
  exact trial

theorem Loop.rounds (h : Loop m d n carry ch pads) (i k : ℕ) (count : i + k = n) :
    Rounds Poseidon.permute m d k (cell m (block carry i)) (cell m (block carry i + 1))
      (cell m (block carry n)) (cell m (block carry n + 1)) ch := by
  induction k generalizing i with
  | zero => rw [Nat.add_zero] at count; subst i; exact ⟨rfl, rfl⟩
  | succ k ih =>
    have step := (trial_at h i (by omega)).1
    have rest := ih (i + 1) (by omega)
    rw [block_succ, add_assoc (block carry i) 4 1, show (4 : F) + 1 = 5 from rfl] at rest
    rw [checkAt, show n - 1 - i = k by omega] at step
    exact ⟨_, _, step, rest⟩

def totals (m : Memory) (pads ch : F) (d n i : ℕ) : EF × EF :=
  (MaskedRounds.maskSumAt m (padRow pads d i) d,
   evalUnivariate (efs m (padRow pads d i) (d + 1)) (ef m (checkAt ch n i)))

theorem Loop.totals (h : Loop m d n carry ch pads)
    (zero : ef m (cell m (carry + 2)) = 0) (init : ef m (cell m (carry + 3)) = 0)
    (k : ℕ) (le : k ≤ n) :
    ef m (cell m (block carry k + 2)) = ((List.range k).map fun i => (totals m pads ch d n i).1).sum ∧
    ef m (cell m (block carry k + 3)) = ((List.range k).map fun i => (totals m pads ch d n i).2).sum := by
  induction k with
  | zero => simp [block, natToF_zero, zero, init]
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨_, u, v⟩ := trial_at h k le
    simp only [block_succ, add_assoc (block carry k) 4, show (4 : F) + 2 = 6 from rfl,
      show (4 : F) + 3 = 7 from rfl, u, v, a, b, List.range_succ, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]
    exact ⟨rfl, rfl⟩

end ZkGuest.Reader.Masked
