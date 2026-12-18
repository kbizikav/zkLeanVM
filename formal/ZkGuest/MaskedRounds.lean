module

public import ZkGuest.Sumcheck
public import ZkGuest.Count
public import ZkGuest.Receipt

@[expose] public section

/-! Each masked sumcheck round carries the transcript and target, the mask sum at zero and one, and its value at the challenge. -/

namespace ZkGuest.MaskedRounds

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable (π : List F → List F) (m : Memory)

def maskSumAt (m : Memory) (a : F) (d : ℕ) : EF :=
  let xs := efs m a (d + 1)
  xs.headD 0 + Verifier.sum xs

def Trial (d : ℕ) (carry ch masks n i : F) : Prop :=
  let p := carry + 4 * i
  let mask := masks + 5 * (natToF (d + 1) * i)
  let rand := ch + 5 * (n - 1 - i)
  Round π m d (cell m p) (cell m (p + 1)) (cell m (p + 4)) (cell m (p + 5)) rand ∧
  ef m (cell m (p + 6)) = ef m (cell m (p + 2)) + maskSumAt m mask d ∧
  ef m (cell m (p + 7)) = ef m (cell m (p + 3)) +
    evalUnivariate (efs m mask (d + 1)) (ef m rand)

theorem checked {d k : ℕ} {carry ch masks n i p fs t new c s r mask out u v : F}
    (hones : Ones m) (one : ef m 32 = 1) (deg : d < 32)
    (addr : p = carry + 4 * i) (input : cell m p = fs) (target : cell m (p + 1) = t)
    (read : Receipt π m k fs new c) (size : k = (5 * (d + 1) + 7) / 8)
    (zero : ∀ j, 5 * (d + 1) ≤ j → j < 8 * k → cell m (c + natToF j) = 0)
    (sum : ef m s = extVal m .dotProduct true 37 c 0 (d + 1))
    (add : ef m t = ef m s + ef m c)
    (rand : r = ch + 5 * (n - 1 - i)) (copy : ef m r = ef m (new + 8) * ef m 32)
    (loc : mask = masks + 5 * (natToF (d + 1) * i))
    (ms : ef m u = extVal m .dotProduct true 37 mask 0 (d + 1))
    (ma : ef m v = ef m u + ef m mask)
    (state : cell m (p + 4) = new)
    (poly : HornerAt m (ef m (new + 8)) c d (c + natToF (5 * d)) (cell m (p + 5)))
    (advance : ef m (cell m (p + 6)) = ef m (cell m (p + 2)) + ef m v)
    (maskEval : HornerAt m (ef m (new + 8)) mask d (mask + natToF (5 * d)) out)
    (eval : ef m (cell m (p + 7)) = ef m (cell m (p + 3)) + ef m out) :
    Trial π m d carry ch masks n i := by
  dsimp only [Trial]
  rw [← addr, ← loc, ← rand, input, target, state, advance, eval]
  refine ⟨round_of π m hones one deg read.1 size zero sum add poly copy, ?_, ?_⟩
  · have head : (efs m mask (d + 1)).headD 0 = ef m mask := by
      simp [efs, List.range_succ_eq_map, natToF_zero]
    rw [maskSumAt, head, ma, ms, extVal_ones m hones _ _ _ (by omega), sum_eq, add_comm (ef m mask)]
    simp only [efs, Nat.zero_add]
  · rw [copy, one, mul_one, HornerAt.eval m maskEval, evalUnivariate_efs]

def Exit (_ : List F → List F) (m : Memory) (_ : ℕ) (_ fp : F) : Prop :=
  cell m (fp + 2) = cell m (fp + 6)

def Body (d : ℕ) (K fp : F) : Prop :=
  Counts m K [3, 4, 5, 6] (fun f => Trial π m d (cell m (f + 3)) (cell m (f + 4))
    (cell m (f + 5)) (cell m (f + 6)) (cell m (f + 2))) fp

def Spec (d : ℕ) (_ fp : F) : Prop :=
  ∃ k, cell m (fp + 6) = cell m (fp + 2) + natToF k ∧
    ∀ j < k, Trial π m d (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5))
      (cell m (fp + 6)) (cell m (fp + 2) + natToF j)

variable (d : ℕ) (K : F) {fp : F}

theorem exit_z (_ : m.size ≤ 2 ^ 26 ∧ Ones m ∧ ef m 32 = 1 ∧ ef m 8 = 0)
    (a : cell m (fp + 2) = cell m (fp + 7) + cell m (fp + 6))
    (b : cell m (fp + 9) = cell m (fp + 7) * cell m (fp + 8))
    (c : 1 = cell m (fp + 10) + cell m (fp + 9))
    (e : 0 = cell m (fp + 10) * cell m (fp + 7)) (z : cell m (fp + 9) = 0) :
    Exit π m d K fp := eq_of_test a b c e z

theorem body_o (_ : m.size ≤ 2 ^ 26 ∧ Ones m ∧ ef m 32 = 1 ∧ ef m 8 = 0)
    (step : Trial π m d (cell m (fp + 3)) (cell m (fp + 4))
      (cell m (fp + 5)) (cell m (fp + 6)) (cell m (fp + 2)))
    (count : cell m (cell m (fp + K) + 2) = cell m (fp + 2) + 1)
    (a : cell m (cell m (fp + K) + 3) = cell m (fp + 3))
    (b : cell m (cell m (fp + K) + 4) = cell m (fp + 4))
    (c : cell m (cell m (fp + K) + 5) = cell m (fp + 5))
    (e : cell m (cell m (fp + K) + 6) = cell m (fp + 6)) : Body π m d K fp := by
  refine ⟨step, count, ?_⟩
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> assumption

theorem spec (h : ∃ k, (∀ j < k, Body π m d K ((fun f => cell m (f + K))^[j] fp))
    ∧ Exit π m d K ((fun f => cell m (f + K))^[k] fp)) : Spec π m d K fp := by
  apply counts_spec (n := 6) (consts := [3, 4, 5, 6]) (by simp) _ h
  intro g same step
  rw [← same 3 (by simp), ← same 4 (by simp), ← same 5 (by simp), ← same 6 (by simp)]
  exact step

end ZkGuest.MaskedRounds
