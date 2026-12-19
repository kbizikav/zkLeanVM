module

public import ZkSolidity.Sumcheck
public import ZkLeanVM.Terminal.Whir
import ZkSolidity.TranscriptProof
import ZkLeanVM.Poly

@[expose] public section

namespace ZkSolidity.Polynomial

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

theorem horner_eq (cs : List EF) (x : EF) : horner cs x = evalUnivariate cs x := by
  rw [horner, List.foldl_reverse]
  rfl

/-- Starting with the constant term counts it twice, once at zero and once at one. -/
theorem sum_eq (cs : List EF) (c : EF) : cs.foldl (· + ·) c = c + sum cs := by
  rw [ZkLeanVM.sum_eq]
  induction cs generalizing c with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem accumulate_eq (xs : List EF) (x : EF) : accumulate xs x = horner xs x := by
  have acc (a b : EF) :
      (xs.foldl (fun (t, p) y => (p*y + t, p*x)) (a,b)).1 = b * evalUnivariate xs x + a := by
    induction xs generalizing a b with
    | nil => simp [evalUnivariate]
    | cons y ys ih =>
      rw [List.foldl_cons, ih]
      simp only [evalUnivariate, List.foldr_cons]
      ring
  rw [accumulate, acc, one_mul, add_zero, horner_eq]

private theorem zip_coefficients (p a b : List EF) (x : EF) (len : a.length = b.length) :
    evalMultilinearByCoeffs (List.zipWith (fun low high => high*x + low) a b) p =
      evalMultilinearByCoeffs b p * x + evalMultilinearByCoeffs a p := by
  induction p generalizing a b with
  | nil =>
    cases a <;> cases b <;> simp_all [evalMultilinearByCoeffs]
  | cons r rs ih =>
    simp only [evalMultilinearByCoeffs, List.length_zipWith, len, Nat.min_self, List.take_zipWith,
      List.drop_zipWith]
    rw [ih _ _ (by simp [len]), ih _ _ (by simp [len])]
    ring

theorem coefficients_eq (values point : List EF) (len : values.length = 2 ^ point.length) :
    coefficients values point = evalMultilinearByCoeffs values point := by
  induction point generalizing values with
  | nil => rfl
  | cons x point ih =>
    rw [List.length_cons, pow_succ, Nat.mul_two] at len
    have half : values.length / 2 = 2 ^ point.length := by omega
    have lo : (values.take (values.length / 2)).length = 2 ^ point.length := by
      rw [List.length_take]; omega
    have hi : (values.drop (values.length / 2)).length = 2 ^ point.length := by
      rw [List.length_drop]; omega
    rw [evalMultilinearByCoeffs, ← add_comm, ← zip_coefficients point _ _ x (lo.trans hi.symm),
      ← ih _ (by rw [List.length_zipWith, lo, hi, Nat.min_self])]
    rfl

theorem sumcheck_replays (hash : Hash) (target : EF) (n degree bits : Nat) :
    Replays (sumcheck hash target n degree bits)
      (ZkLeanVM.Terminal.sumcheck (hashK hash) target n degree bits) := by
  unfold sumcheck ZkLeanVM.Terminal.sumcheck
  apply Replays.bind _ (fun _ => Replays.pure _)
  apply Replays.range
  intro _ _ acc
  apply (readExtension_replays (degree + 1)).bind
  intro cs
  rw [sum_eq]
  apply (Replays.check _).bind
  intro _
  apply (grinding_replays _ _).bind
  intro _
  apply (sample_replays _).bind
  intro x
  rw [horner_eq]
  exact Replays.pure _

end ZkSolidity.Polynomial
