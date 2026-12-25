module

public import Guest.Parameters
public import LeanVM.ZeroKnowledge.Sampler

@[expose] public section

/-!
# Parameters for simulating the masked Step proof

The reader fixes the dimensions and the WHIR schedule. The simulator is generic in both,
so its hypotheses and error bounds are checked here for the Step.
-/

namespace Guest.Reader

open LeanVMStatement.Verifier LeanVM.ZeroKnowledge

/-- The masked reader checks these dimensions and uses 17 bytecode coordinates. -/
def stepShape : Piop.Shape :=
  let dims := dimensions true
  Piop.shape (dims.getD 1 0).val 17 (List.zip tables ((dims.drop 2).map (·.val)))

theorem step_height_pos : 0 < stepShape.height := by decide +kernel

theorem step_fold_pos : ∀ i : Opening.Round stepConfig, 0 < (stepConfig.oracle i.val).fold := by
  decide +kernel

theorem step_fits : Opening.Fits stepConfig := by
  unfold Opening.Fits
  decide +kernel

theorem step_error_lt : LeanVM.ZeroKnowledge.error stepShape stepConfig < 1 / 2 ^ 121 := by
  decide +kernel

end Guest.Reader
