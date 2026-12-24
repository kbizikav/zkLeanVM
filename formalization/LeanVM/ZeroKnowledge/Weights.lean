module

public import LeanVM.ZeroKnowledge.Correctness
public import LeanVM.ZeroKnowledge.Table
public import LeanVM.Whir.ZkSound

@[expose] public section

/-!
# The public weights of all batches

The verifier updates the target from the answers. The table weights depend
only on the query points and public challenges. This is why the ordinary
round polynomials can be fixed before drawing any opening randomness.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir

variable {c : WhirConfig}

/-- A dummy prefix suffices for recovering the weights. -/
def dummy (c : WhirConfig) : Prefix c := ⟨0, 0, 0, 0⟩

def Same (a b : Relation) : Prop := a.terms = b.terms ∧ a.challenges = b.challenges

def AffineWeights (n : ℕ) (a : Relation) : Prop :=
  Aff n (fun y => tW a.terms (a.challenges ++ y))

private theorem coords (d : Draws c) (rho : OOD c) (pre : Prefix c) (i : Switch c) :
    (answers d rho pre i).map Prod.fst =
      List.ofFn (rho i) ++ (List.ofFn (d.positions.oracle i.castSucc)).map
        (domPt (c.oracle i.val).logHeight) := by
  simp only [answers, swAnswers, List.map_append, List.map_map, Function.comp_def]
  congr 1
  · exact List.map_fst_zip (by simp)
  · have h := congrArg (List.map (domPt (c.oracle i.val).logHeight))
      (List.map_fst_zip (l₁ := List.ofFn (d.positions.oracle i.castSucc))
        (l₂ := List.ofFn (folded i.castSucc (d.gammas i.castSucc) pre.first pre.next)) (by simp))
    rw [List.map_map] at h
    exact h

private theorem sw_same (m k skip : ℕ) (nu : EF) :
    ∀ (xs ys : List (EF × EF × ℕ)) (a b : List EF × List Term × EF × EF),
      xs.map Prod.fst = ys.map Prod.fst → a.2.1 = b.2.1 → a.2.2.2 = b.2.2.2 →
      (xs.foldl (swStep m k skip nu) a).2.1 = (ys.foldl (swStep m k skip nu) b).2.1
  | [], [], _, _, _, h, _ => h
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp at h
  | x :: xs, y :: ys, a, b, h, ht, hc => by
    obtain ⟨hx, hh⟩ := List.cons.inj h
    exact sw_same m k skip nu xs ys _ _ hh (by simp only [swStep, ht, hx, hc])
      (by simp only [swStep, hc])

private theorem same_switch {a b : Relation} (h : Same a b) (d : Draws c)
    (rho : OOD c) (v w : Prefix c) (i : Switch c) :
    Same (switchRel d rho v a i) (switchRel d rho w b i) := by
  refine ⟨?_, h.2⟩
  simp only [switchRel, swRel, h.1, h.2]
  exact congrArg (b.terms ++ ·) (sw_same _ _ _ _ _ _ _ _ (by rw [coords, coords]) rfl rfl)

private theorem same_batch {a b : Relation} (h : Same a b) (d : Draws c)
    (v w : Prefix c) (i : Round c) : Same (replayBatch d v a i) (replayBatch d w b i) := by
  simp only [Same, replayBatch, Batch.finish, batchRel, h.1, h.2, and_self]

theorem same_weights (d : Draws c) (rho : OOD c) (start : Relation) (v w : Prefix c)
    (i : Switch c) : Same (afterSwitch d rho start v i) (afterSwitch d rho start w i) := by
  have h (j : Round c) : Same (current d rho start v j.val) (current d rho start w j.val) := by
    induction j using Fin.induction with
    | zero => exact same_batch (a := start) (b := start) ⟨rfl,rfl⟩ d v w 0
    | succ j ih =>
      rw [Fin.val_succ, current_succ, current_succ]
      exact same_batch (same_switch ih d rho v w j) d v w j.succ
  exact same_switch (h i.castSucc) d rho v w i

private theorem aff_batch (d : Draws c) (pre : Prefix c) (i : Round c) (hc : Fits c)
    {rel : Relation} (ha : AffineWeights (c.oracle i.val).vars rel) :
    AffineWeights ((c.oracle i.val).vars - (c.oracle i.val).fold) (replayBatch d pre rel i) := by
  let o := c.oracle i.val
  have h : Aff (o.fold + (o.vars - o.fold)) (fun y => tW rel.terms (rel.challenges ++ y)) := by
    rw [Nat.add_sub_cancel' (show o.fold ≤ o.vars from hc i)]
    exact ha
  have hs := (h.shift (List.length_ofFn (f := d.gammas i))).mul_const (d.eps i)
  simpa only [AffineWeights, replayBatch, Batch.finish, batchRel, tW_scale, List.append_assoc,
    mul_comm (d.eps i)] using hs

private theorem aff_switch (d : Draws c) (rho : OOD c) (pre : Prefix c) (i : Switch c)
    {rel : Relation} (ha : AffineWeights (c.oracle (i.val + 1)).vars rel) :
    AffineWeights (c.oracle (i.val + 1)).vars (switchRel d rho pre rel i) := by
  simp only [AffineWeights, switchRel, swRel, tW_append]
  exact Aff.add ha (aff_terms _ (terms_sw_fold _ _ _ _ _ (fun _ _ => ⟨rfl, rfl, rfl⟩) _ _
    (fun _ ht => absurd ht List.not_mem_nil)))

theorem current_affine (d : Draws c) (rho : OOD c) (pre : Prefix c) (hc : Fits c)
    {start : Relation} (ha : AffineWeights c.numVariables start) (j : Round c) :
    AffineWeights (c.oracle (j.val + 1)).vars (current d rho start pre j.val) := by
  induction j using Fin.induction with
  | zero =>
    rw [next_vars]
    exact aff_batch d pre 0 hc (rel := start) (by rw [Fin.val_zero, oracle_vars_zero]; exact ha)
  | succ j ih =>
    rw [Fin.val_succ, next_vars, current_succ]
    exact aff_batch d pre j.succ hc (aff_switch d rho pre j ih)

theorem weights_affine (d : Draws c) (rho : OOD c) (pre : Prefix c) (hc : Fits c)
    {start : Relation} (ha : AffineWeights c.numVariables start) (i : Switch c) :
    AffineWeights (c.oracle (i.val + 1)).vars (afterSwitch d rho start pre i) :=
  aff_switch d rho pre i (current_affine d rho pre hc ha i.castSucc)

end LeanVM.ZeroKnowledge.Opening
