module

public import ZkGuest.ReaderPrefix
public import ZkLeanVM.Air

@[expose] public section

/-! A guest dot product consumes a prefix of the sixteen beta weights. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp a b : F} {n : ℕ}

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

set_option maxRecDepth 4000 in
theorem weights (h32 : ef m 32 = 1) (p1 : Rec1.Post Poseidon.permute m fp)
    (p2 : Rec2.Post Poseidon.permute m fp) : Weights m fp := by
  have gamma := (afterFacts p1 41).1
  have addr := (afterFacts p2 13).1
  have beta := (returned h32 p1).2.1
  refine ⟨h32, by rw [gamma]; rfl, beta, ?_⟩
  have len : (betaAt m false fp).length = 4 := by simp [betaAt, efs]
  rw [addr, Logup.getLastD_evalEq len, ← beta]
  simp [efs, List.getD]
  rfl

theorem Weights.fingerprint (w : Weights m fp) {buffer result : F} {tag : EF} (size : n ≤ 16)
    (h : ef m result = dotSum m false buffer (cell m (fp + 69)) n
      + tag * ef m (cell m (fp + 277))) :
    ef m result = fingerPrint tag (efs m buffer n) (evalEq (betaAt m false fp)) := by
  rw [h, dot_weights size, w.beta, w.last, fingerPrint, mul_comm tag]

theorem pair_efs (a : F) :
    efs m a 2 = [ef m a, ef m (a + 5)] := by
  rw [first_ef m a 1, first_ef m (a + 5) 0]
  rfl

theorem Weights.memory (w : Weights m fp) (p1 : Rec1.Post Poseidon.permute m fp)
    (p2 : Rec2.Post Poseidon.permute m fp) :
    ef m (cell m (fp + 100)) =
      fingerPrint 1 [mleOfIndex (lastN (busClaims m fp).2.1 19), fieldAt m fp 84]
        (evalEq (betaAt m false fp)) := by
  obtain ⟨base, arg, dim, iota, iout, tag, loc, value, coeff, hash, out, _⟩ := afterFacts p1 85
  obtain ⟨k, hk, count, idx⟩ := iota
  rw [dim] at count
  have same : k = 19 := natToF_inj (by unfold P; omega) (by decide) count.symm
  subst k
  rw [arg, iout, base, iota_eval] at idx
  obtain ⟨buf, a, b, eq⟩ := hash
  rw [loc, idx] at a
  rw [value] at b
  rw [tag, coeff, out, ← (afterFacts p2 13).1, show EF.ofBase 1 = (1 : EF) from rfl] at eq
  rw [w.fingerprint (by decide) eq, pair_efs, a, b]
  have suf : lastN (busClaims m fp).2.1 19 = efs m (cell m (fp + 73) + 20) 19 :=
    last_efs m (cell m (fp + 73)) 4 19
  rw [suf]
  rfl

theorem code_padding (p2 : Rec2.Post Poseidon.permute m fp) :
    fieldAt m fp 311 = mleOfZerosThenOnes (2 ^ 17) (lastN (busClaims m fp).2.1 18) := by
  obtain ⟨start, arg, len, spec, out, _⟩ := afterFacts p2 23
  rcases spec with ⟨eq, _⟩ | ⟨_, _, buf, base, _, _, _, _, _, val⟩
  · rw [len] at eq
    exact absurd eq (by decide)
  have suf : lastN (busClaims m fp).2.1 18 = efs m (cell m (fp + 312)) 18 := by
    rw [start]
    exact last_efs m (cell m (fp + 73)) 5 18
  rw [len, out, show (18 - 17 - 1 : F) = 0 from rfl, add_zero, base, arg, sub_sub_cancel] at val
  rw [suf, first_ef _ _ 17, mleOfZerosThenOnes, show (efs m _ 17).length = 17 by simp [efs]]
  norm_num [mleOfZerosThenOnes_zero]
  exact val

end ZkGuest.Reader
