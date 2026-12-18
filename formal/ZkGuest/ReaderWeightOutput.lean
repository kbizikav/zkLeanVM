module

public import ZkGuest.ReaderCarrySum

@[expose] public section

/-! The opening routine accumulates the out-of-domain and STIR weights. The caller adds its own statement weights. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp init ood go gd w gw starts gc gl : F} {x : List F}
  {opened : F → Prop} {history : History} {a : Arrays}

def openingPoint (m : Memory) (fp : F) := efs m (cell m (openingFrame m fp + 10)) 24

def stackWeight (m : Memory) (fp : F) (x : List F) :=
  Verifier.dotProduct (terms (openingPoint m fp) (stack m fp x))
    (efs m (cell m (fp + 4851) + 5) 253)

theorem initial_weight (call : OpeningCall m fp opened)
    (h : Open.OodSum m liftShape (openingFrame m fp) ood init go gd) :
    roundWeights (openingPoint m fp) (openingBatch m fp x).1 (openingBatch m fp x).2 =
      stackWeight m fp x + ef m init := by
  obtain ⟨z, dest, point, count, arg, len, ⟨k, hk, checks⟩,
    src, coeff, out, size, spec⟩ := h
  rw [len, z, zero_add] at hk
  have one : 1 ≤ k := le_of_natToF (by decide) hk.symm
  have factor := checks 0 one
  rw [z, natToF_zero, zero_add, mul_zero, add_zero, add_zero, dest, count, point, arg,
    call.point] at factor
  have val := ClaimReduction.dot m (k := 1) (by decide) size spec
  rw [src, coeff, call.weights, out, dot_ext, Whir.dotProduct_comm] at val
  have singleton (a : F) : efs m a 1 = [ef m a] := by simp [efs, natToF_zero]
  have first := commitment_terms (ev := cell m (fp + 44)) (r := cell m (fp + 42))
    (n := 24) (by decide) factor
  rw [parsedAt, singleton, singleton] at first
  change terms (openingPoint m fp) (commitmentAt m fp false).oodsConstraints = _ at first
  change roundWeights _ (efs m (cell m (fp + 4851)) (1 + 253)) (initialBatch m fp x) = _
  rw [weights_eq, initialBatch, terms_append, first, efs_add m _ 1 253,
    split_dot (by simp [length_efs]), ← val, add_comm]
  rfl

def FinalEquation (m : Memory) (fp : F) (x : List F) : Prop :=
  ef m (cell m (openingFrame m fp + 13)) =
    (stackWeight m fp x + ef m (cell m (openingFrame m fp + 11))) *
      ef m (cell m (openingFrame m fp + 12))

theorem checked_output (call : OpeningCall m fp opened)
    (concat : Open.Concatenation m liftShape (openingFrame m fp) a.rands starts gc gl)
    (first : Open.OodSum m liftShape (openingFrame m fp) ood init go gd)
    (rest : Open.Weights m liftShape (openingFrame m fp) a.combs a.points a.stirs init w gw)
    (eq : FinalEquation m fp x) (saved : List.Forall₂ (recorded m a) (List.range 4) history) :
    CheckedWeight (openingBatch m fp x :: history) (finalChallenges m a)
      (ef m (cell m (openingFrame m fp + 12))) (ef m (cell m (openingFrame m fp + 13))) := by
  obtain ⟨initial, start, rows, done⟩ := weight_rows a rest
  rw [full_point a concat, ← initial]
  refine ⟨_, _, _, weight_sum_eq rows _ (stackWeight m fp x) ?_ saved, ?_⟩
  · rw [initial, start]
    exact initial_weight call first
  · rw [done]
    exact eq

end ZkGuest.Reader
