module

public import Guest.Parameters
public import LeanVM.ZeroKnowledge.Sampler

@[expose] public section

/-!
# Parameters for simulating the masked Step proof

The reader fixes the dimensions and WHIR schedule. Checking them here keeps
the generic simulator independent of the compiled guest. The public shape
and bounds retain their names under `Results` for clients of `Results.ZeroKnowledge`.
-/

open LeanVMStatement.Verifier LeanVM.ZeroKnowledge

namespace Results

open Guest.Reader (dimensions stepConfig)

/-- The masked reader checks these dimensions and uses 17 bytecode coordinates. -/
def stepShape : Piop.Shape :=
  let dims := dimensions true
  Piop.shape (dims.getD 1 0).val 17 (List.zip tables ((dims.drop 2).map (·.val)))

theorem step_error_lt : error stepShape stepConfig < 1 / 2 ^ 121 := by decide +kernel

/-- Base-field elements per tape and the total bit length of the random input. -/
theorem step_randomness :
    (Block.challenges stepShape stepConfig).width = 140 ∧
    (Block.coins stepShape stepConfig).width = 36060 ∧
    (Block.joint stepShape stepConfig).width * Bits.width = 6371200 := by decide +kernel

end Results

namespace Guest.Reader

open Results (stepShape step_randomness)

theorem step_height_pos : 0 < stepShape.height := by decide +kernel

theorem step_fold_pos : ∀ i : Opening.Round stepConfig, 0 < (stepConfig.oracle i.val).fold :=
  by decide +kernel

theorem step_fits : Opening.Fits stepConfig := by
  unfold Opening.Fits
  decide +kernel

/-- The reduction bias applies to every random word, including the verifier's draws. -/
theorem step_sample_error_lt :
    LeanVM.ZeroKnowledge.error stepShape stepConfig +
      (Block.joint stepShape stepConfig).width * Bits.bias < 1 / 2 ^ 121 := by
  simp only [Block.joint, Block.prod, step_randomness.1, step_randomness.2.1]
  decide +kernel

end Guest.Reader
