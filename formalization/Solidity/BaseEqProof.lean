module

public import Solidity.BaseEq
public import LeanVMStatement.Verifier.Poly
import LeanVM.Poly

@[expose] public section

namespace Solidity.BaseEq

open LeanVMStatement LeanVMStatement.Verifier
open LeanVM (eqPoly_cons eqPoly_nil_right)

private theorem drop_pairs (xs : List EF) (n : Nat) :
    (prepare xs).drop n = prepare (xs.drop (2*n)) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ]
    match xs with
    | [] => simp [prepare]
    | [r] => simp [prepare]
    | r :: s :: xs =>
      rw [prepare, List.drop_succ_cons, ih]
      rfl

theorem skip_eq (point : List EF) (k : Nat) :
    skip (prepare point) point k = prepare (point.drop k) := by
  unfold skip
  split
  · rw [drop_pairs, show 2 * (k / 2) = k by omega]
  · rfl

theorem evaluate_eq (point : List EF) (x : EF) {n : Nat} (len : point.length ≤ n) :
    evaluate (prepare point) x = eqPoly (expandFromUnivariate x n) point := by
  match point with
  | [] => rw [eqPoly_nil_right]; rfl
  | [r] =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [prepare, evaluate, expandFromUnivariate, eqPoly_cons, eqPoly_nil_right]
      ring
  | r :: s :: rest =>
    match n with
    | 0 | 1 => simp at len
    | n + 2 =>
      rw [prepare, coefficients]
      simp only [evaluate, expandFromUnivariate, eqPoly_cons]
      rw [evaluate_eq rest _ (n := n) (by simpa using len)]
      ring

end Solidity.BaseEq
