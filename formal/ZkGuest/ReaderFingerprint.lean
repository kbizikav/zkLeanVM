module

public import ZkGuest.ReaderPrefix
public import ZkLeanVM.Air

@[expose] public section

/-! A guest dot product consumes a prefix of the sixteen beta weights. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp a b : F} {n : ℕ}

/-- Each index counts conjunctions in the corresponding compiled frame postcondition. -/
scoped macro "afterFacts " h:ident n:num : term => do
  let mut e : Lean.Term := h
  for _ in [:n.getNat] do
    e ← `(($e).2)
  return e

theorem dot_weights (size : n ≤ 16) :
    dotSum m false a b n = Verifier.dotProduct (efs m b 16) (efs m a n) := by
  have pref := ZkLeanVM.Air.dotProduct_append (efs m a n) (efs m b 16) []
  have len : (efs m a n).length = n := by simp [efs]
  rw [List.append_nil, ZkLeanVM.Air.dotProduct_nil_right, add_zero, len,
    show (efs m b 16).take n = efs m b n by
      conv => lhs; rw [← Nat.add_sub_of_le size, efs_add]
      exact List.take_left' (by simp [efs])] at pref
  rw [pref, dotSum, Verifier.dotProduct, Verifier.sum, efs, efs, List.zipWith_map,
    List.zipWith_self, ← List.sum_eq_foldl]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [ExtensionOp.term, extA, zero_add, Bool.false_eq_true, ↓reduceIte]
  rw [mul_comm]

structure Weights (m : Memory) (fp : F) : Prop where
  one : ef m 32 = 1
  gamma : ef m (cell m (fp + 45)) = gammaAt m false fp
  beta : efs m (cell m (fp + 69)) 16 = evalEq (betaAt m false fp)
  last : ef m (cell m (fp + 277)) = (evalEq (betaAt m false fp)).getLastD 0

theorem Weights.fingerprint (w : Weights m fp) {buffer result : F} {tag : EF} (size : n ≤ 16)
    (h : ef m result = dotSum m false buffer (cell m (fp + 69)) n
      + tag * ef m (cell m (fp + 277))) :
    ef m result = fingerPrint tag (efs m buffer n) (evalEq (betaAt m false fp)) := by
  rw [h, dot_weights size, w.beta, w.last, fingerPrint, mul_comm tag]

theorem pair_efs (a : F) :
    efs m a 2 = [ef m a, ef m (a + 5)] := by
  rw [first_ef m a 1, first_ef m (a + 5) 0]
  rfl

end ZkGuest.Reader
