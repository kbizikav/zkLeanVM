module

public import ZkGuest.ReaderMaskedPadSelector

@[expose] public section

/-! The weight of the original relation is fixed by the checked selectors. The opening subroutine must supply only the contribution from its later switches. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir

variable {m : Memory} {fp : F} {l : Ledger}

theorem pad_sum (h : PadWeights.Call.Post Poseidon.permute m fp) (ones : Ones m)
    (l : Ledger) (cov : List EF) (len : cov.length ≤ 1768) :
    tW (cov.zipIdx.map fun x => (padClaim m fp l).term x.2 x.1 25) (foldPoint m fp) =
      padDot (pad m (cell m (fp + 123))) cov.toArray := by
  have size : (padAt m true fp).length = 3 := length_efs _ _ _
  rw [← ldot_toArray, ldot, tW, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have index : x.2 < 1768 := lt_of_lt_of_le (by simpa using List.snd_lt_of_mem_zipIdx hx) len
  simp only [Function.comp_def, PadClaim.term, padClaim, pad_cells, size, List.drop_zero,
    Term.evaluate, Bool.false_eq_true, ↓reduceIte, fold_pad h ones index, padCoefficient]
  rw [mul_assoc]
  rfl

theorem initial_weight (b : Blocks m fp) (h : MaskedEnd.Checked Poseidon.permute m fp)
    (state : LedgerAt m fp 43 1768 l) (ones : Ones m) :
    tW (startRelation m fp l (openingAlpha m fp)).terms (foldPoint m fp) =
      stackWeight m fp + fieldAt m fp 17867 := by
  have len : (padClaim m fp l).covector.length = 1768 := by
    rw [padClaim, Array.length_toList, (finish_values h.inputs.air.batch state).1]
  have bound : ((padClaim m fp l).batched (openingAlpha m fp)).1.length ≤ 1768 := by
    simp only [batched_eq, List.length_zipWith, len]
    exact Nat.min_le_right _ _
  simp only [startRelation, startRel, (checks b).2]
  rw [tW_append, statement_sum b, pad_sum h.call ones _ _ bound,
    (start_outputs b h.inputs state).2]

theorem total_weight (b : Blocks m fp) (dir : Directories m fp)
    (h : MaskedEnd.Checked Poseidon.permute m fp) (state : LedgerAt m fp 43 1768 l)
    (ones : Ones m) (one : ef m 32 = 1) :
    fieldAt m fp 17876 = fieldAt m fp 17875 *
      (fieldAt m fp 17874 +
        tW (startRelation m fp l (openingAlpha m fp)).terms (foldPoint m fp)) := by
  rw [initial_weight b h state ones, caller_equation b dir h one]

end ZkGuest.Reader.Masked
