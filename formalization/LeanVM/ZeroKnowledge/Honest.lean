module

public import LeanVM.ZeroKnowledge.Plain
public import LeanVM.ZeroKnowledge.Weights

@[expose] public section

/-!
# The honest opening from a single committed table

The masked batch prover uses the ordinary product polynomials and the mask
coefficients. The weights are public, so the ordinary data need not depend
on the opening coins.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir LeanVM.Fs

variable {c : WhirConfig}

def weights (d : Draws c) (rho : OOD c) (start : Relation) (i : Round c) : Relation :=
  Fin.cases start (afterSwitch d rho start (dummy c)) i

def ordinaryTails (d : Draws c) (rho : OOD c) (start : Relation) (t : List F) :
    Plain c := fun i =>
  Batch.product (c.oracle i.val).vars (weights d rho start i) (table d t i.val) (d.gammas i)

def honest (d : Draws c) (rho : OOD c) (start : Relation) (t : List F) : Input c :=
  fromTable d t (ordinaryTails d rho start t)

private theorem batch (d : Draws c) (rho : OOD c) (hc : Fits c) {t : List F}
    (ht : t.length = 2 ^ c.numVariables) {start : Relation}
    (ha : AffineWeights c.numVariables start) (i : Round c) {rel : Relation}
    (hs : Same rel (weights d rho start i)) :
    Batch.Ordinary (c.oracle i.val).vars (c.oracle i.val).fold rel
      (table d t i.val) (List.ofFn (foldedTable d t i))
      (ordinaryTails d rho start t i) (d.gammas i) := by
  have hw : AffineWeights (c.oracle i.val).vars (weights d rho start i) := by
    clear hs
    induction i using Fin.cases with
    | zero => rw [Fin.val_zero, oracle_vars_zero]; exact ha
    | succ i => exact weights_affine d rho (dummy c) hc ha i
  rw [folded_table d hc ht, table_step, Batch.Ordinary, hs.1, hs.2]
  exact Batch.product_correct (d.gammas i) (hc i) (table_length d hc ht i) hw

/-- Neither final-relation correctness nor agreement of opened rows is a premise here. -/
theorem honest_correct (d : Draws c) (rho : OOD c) (hc : Fits c) {t : List F}
    (ht : t.length = 2 ^ c.numVariables) {start : Relation}
    (he : start.masks = []) (ha : AffineWeights c.numVariables start)
    (hr : RelAt c.numVariables start (t.map EF.ofBase) []) :
    Correct d rho start (honest d rho start t) := by
  refine Ordinary.correct ⟨he, fromTable_encoding d hc ht _, ?_, ?_⟩
  · refine ⟨t.map EF.ofBase, by rw [oracle_vars_zero]; exact hr, fun _ _ _ => ?_⟩
    exact batch d rho hc ht ha 0 (rel := start) ⟨rfl, rfl⟩
  · intro b e o r i
    let pre := beforeBase d rho (honest d rho start t) b e o r
    change Batch.Ordinary _ _ (afterSwitch d rho start pre i)
      (List.ofFn (foldedTable d t i.castSucc)) _ _ _
    rw [folded_table d hc ht]
    exact batch d rho hc ht ha i.succ (same_weights d rho start pre (dummy c) i)

end LeanVM.ZeroKnowledge.Opening
