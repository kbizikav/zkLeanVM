module

public import ZkGuest.ReaderMaskedCaller

@[expose] public section

/-! A pad index consists of eleven leading ones followed by a six-bit row and a five-bit column. The final three variables are evaluated at zeta. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp p : F}

theorem ones_prefix (m : Memory) (p : F) (n k : ℕ) :
    eqAtIndex (efs m p (n + k)) (2 ^ n - 1) n = (efs m p n).prod := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have bound : 0 < 2 ^ n := Nat.two_pow_pos n
    have bits : ((2 ^ (n + 1) - 1) >>> n) = 1 := by
      rw [Nat.shiftRight_eq_div_pow, pow_succ]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [Nat.succ_add, first_ef _ _ (n + k), first_ef _ _ n, eqAtIndex_cons,
      bits, ite_eq_left (by decide), eqAtIndex_sub _ (by rw [pow_succ]; omega),
      show 2 ^ (n + 1) - 1 - 2 ^ n = 2 ^ n - 1 by rw [pow_succ]; omega,
      List.prod_cons, ih]

def padCoefficient (p z : List EF) (i : ℕ) :=
  eqAtIndex p (4192256 + i) 22 * eqPoly z (p.drop 22)

theorem pad_selector (m : Memory) (p : F) (z : List EF) (r j : ℕ)
    (hr : r < 56) (hj : j < 32) :
    padCoefficient (efs m p 25) z (32 * r + j) =
      eqAtIndex (efs m (p + 85) 5) j 5 *
        (eqAtIndex (efs m (p + 55) 6) r 6 * (eqPoly z (efs m (p + 110) 3) * (efs m p 11).prod)) := by
  have high := selector_split m p 11 6 8 (2 ^ 11 - 1) (i := r) (by omega)
  have low := selector_split m p 17 5 3 ((2 ^ 11 - 1) * 2 ^ 6 + r) (i := j) hj
  rw [ones_prefix m p 11 (6 + 8)] at high
  rw [high] at low
  have last : (efs m p 25).drop 22 = efs m (p + 110) 3 := by
    rw [show 25 = 22 + 3 from rfl, efs_add, List.drop_left' (length_efs _ _ _)]
    rfl
  rw [padCoefficient, last, show 4192256 + (32 * r + j) =
    ((2 ^ 11 - 1) * 2 ^ 6 + r) * 2 ^ 5 + j by omega, low,
    show 5 * natToF 11 = 55 from rfl, show 5 * natToF 17 = 85 from rfl]
  ring

theorem pad_checked (h : PadWeights.Post Poseidon.permute m fp) (ones : Ones m)
    {j : ℕ} (hj : j < 1768) :
    pad m (cell m (fp + 2)) j =
      padCoefficient (efs m (cell m (fp + 4)) 25) (efs m (cell m (fp + 3)) 3) j := by
  obtain ⟨z, eq, hi, ptr, scale, rp, rArg, row, rOut, cp, cArg, col, cOut,
    start, base, pads, rows, factor, spec⟩ := h
  have x := eqProd_of m (by decide) eq
  rw [reverse_eq, z] at x
  rw [x, prod_of m ones (by decide) (by decide) hi] at scale
  rw [rArg, rOut, rp] at row
  rw [cArg, cOut, cp] at col
  have hr : j / 32 < 56 := by omega
  have hc : j % 32 < 32 := by omega
  have pc := spec start (j / 32) hr (j % 32) hc
  rw [base, pads, rows, factor, ptr, scale, ← show natToF 32 = 32 from rfl,
    ← natToF_mul, ← natToF_add, Nat.div_add_mod, ← show natToF 5 = 5 from rfl,
    ← natToF_mul, ← natToF_mul, selector_entry row (by omega), selector_entry col hc] at pc
  have actual := pad_selector m (cell m (fp + 4)) (efs m (cell m (fp + 3)) 3) (j / 32) (j % 32) hr hc
  rw [Nat.div_add_mod] at actual
  exact pc.trans actual.symm

theorem fold_pad (h : PadWeights.Call.Post Poseidon.permute m fp) (ones : Ones m)
    {j : ℕ} (hj : j < 1768) :
    pad m (cell m (fp + 123)) j = padCoefficient (foldPoint m fp) (padAt m true fp) j := by
  obtain ⟨base, zeta, point, call, _⟩ := afterFacts h 9
  have value := pad_checked call ones hj
  rw [base, zeta, point] at value
  exact value

end ZkGuest.Reader.Masked
