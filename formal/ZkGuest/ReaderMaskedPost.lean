module

public import ZkGuest.ReaderMaskedRead

@[expose] public section

/-! The two accumulators record the constant part and the negated pad contribution of the affine relation. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def cubeTotal (m : Memory) (pads : F) (d n : ℕ) :=
  ((List.range n).map fun i => MaskedRounds.maskSumAt m (padRow pads d i) d).sum

def atTotal (m : Memory) (pads ch : F) (d n : ℕ) :=
  ((List.range n).map fun i => (totals m pads ch d n i).2).sum

variable {m : Memory} {fp : F} {d n : ℕ}

theorem loop_at (h : MaskedRounds.Spec Poseidon.permute m d 0 (cell m (fp + 42)))
    (count : cell m (fp + 3) = natToF n) (small : n < P)
    (start : cell m (cell m (fp + 42) + 2) = 0)
    (carry : cell m (cell m (fp + 42) + 3) = cell m (fp + 41))
    (ch : cell m (cell m (fp + 42) + 4) = cell m (fp + 8))
    (mask : cell m (cell m (fp + 42) + 5) = cell m (fp + 7))
    (steps : cell m (cell m (fp + 42) + 6) = cell m (fp + 3)) :
    Loop m d n (cell m (fp + 41)) (cell m (fp + 8)) (cell m (fp + 7)) := by
  obtain ⟨k, eq, run⟩ := h
  rw [steps, count, start, zero_add] at eq
  have le := le_of_natToF small eq.symm
  intro i hi
  have turn := run i (lt_of_lt_of_le hi le)
  rw [carry, ch, mask, steps, count, start, zero_add] at turn
  exact turn

def SumData (m : Memory) (fp : F) (d n : ℕ) : Prop :=
  ∃ eps value last,
    Span m (cell m (fp + 2)) (cell m (fp + 11)) false false (sumCells d n)
      (sentSum n d) (eps, value, (efs m (cell m (fp + 8)) n).reverse, last) ∧
    ef m (cell m (fp + 9)) = eps * ef m (cell m (fp + 4)) - value ∧
    ef m (cell m (fp + 10)) = eps * ef m (cell m (fp + 5)) -
      EF.ofBase (cell m (fp + 6)) * cubeTotal m (cell m (fp + 7)) d n ∧
    ef m (cell m (fp + 12)) = eps.inv * last ∧
    ef m (cell m (fp + 13)) = eps.inv * atTotal m (cell m (fp + 7)) (cell m (fp + 8)) d n

theorem sum_data (zeros : cells m 8 8 = List.replicate 8 0)
    (zero : ef m 8 = 0) (one : ef m 32 = 1)
    (count : cell m (fp + 3) = natToF n) (positive : 0 < n) (small : n < P)
    (post : MaskedSum.Post Poseidon.permute m d fp) : SumData m fp d n := by
  obtain ⟨ptr, pos, old, next, eps, src, read, dst, val, x, y, z, f, t, _, _, fs, a, b, c,
    start, carry, ch, mask, steps, run, stride, mul, add, w, stop, idx, arg, half, addr,
    scale, rel, inv, unit, check, last, out, lastVal, eval, pad, padVal, ret⟩ := post
  have loop := loop_at run count small start carry ch mask steps
  have rounds := loop.rounds 0 n (by omega)
  obtain ⟨sum, atEval⟩ := loop.totals (by rw [b, zero]) (by rw [c, zero]) n le_rfl
  have endAddr : cell m (fp + 55) = block (cell m (fp + 41)) n := by
    rw [stop, stride, count]; rfl
  rw [← endAddr, ret, last, show block (cell m (fp + 41)) 0 = cell m (fp + 41) by
    simp [block, natToF_zero], fs, a, f, t] at rounds
  rw [← endAddr, idx] at sum
  rw [← endAddr, eval] at atEval
  rw [src, ptr, dst, val] at read
  rw [← unit, one] at check
  replace check := check.symm
  have ne : ef m (fp + 23) ≠ 0 := left_ne_zero_of_mul_eq_one check
  have inverse : (ef m (fp + 23)).inv = ef m (fp + 65) := by
    rw [EF_inv_eq, inv_eq_of_mul_eq_one_right check]
  have index : cell m (fp + 15 + 16) = cell m (cell m (fp + 2) + 16) := by
    rw [add_assoc, old]
    exact next
  have span := checked_sum zeros pos index (single read x y z) rounds positive
    (by rw [add_assoc]; exact ne)
  rw [add_assoc fp 15 8] at span
  refine ⟨ef m (fp + 23), _, _, span, ?_, ?_, ?_, ?_⟩
  · rw [eps, ptr, add_assoc] at mul
    rw [t] at add
    exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact add.symm.trans mul))
  · rw [eps, ptr, add_assoc] at w
    rw [arg, half, sum] at scale
    rw [addr, scale] at rel
    exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact rel.symm.trans w))
  · rw [out, lastVal, inv, inverse, mul_comm]
  · rw [pad, padVal, inv, inverse, atEval, mul_comm]; rfl

end ZkGuest.Reader.Masked
