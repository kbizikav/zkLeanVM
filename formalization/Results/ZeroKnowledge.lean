module

public import LeanVM.ZeroKnowledge.Sampler
public import Guest.Parameters

@[expose] public section

/-!
# The direct masked proof read by the Step reader

This bound concerns the public-coin field messages. See `ZeroKnowledge.md` for the
experiment, the correctness premises and the boundary with the compiled proof.
-/

namespace Results

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge Guest.Reader

/-- The masked reader checks these dimensions and uses 17 bytecode coordinates. -/
def stepShape : Piop.Shape :=
  let dims := dimensions true
  Piop.shape (dims.getD 1 0).val 17 (List.zip tables ((dims.drop 2).map (·.val)))

theorem step_error_lt : error stepShape stepConfig < 1 / 2 ^ 121 := by decide +kernel

/-- Statistical simulation for the step row, for well-formed true queries on the table. -/
theorem step_algebraic_zk (p : Public stepShape stepConfig)
    (w : Tape stepShape stepConfig → Prover stepShape)
    (ok : ∀ a, Good a → Valid a p (w a))
    (test : Tape stepShape stepConfig → View stepShape stepConfig → ℚ)
    (ht : ∀ a v, 0 ≤ test a v ∧ test a v ≤ 1) :
    |avg (fun a => real a p (w a) (test a)) -
      avg (fun a => simulation a p (test a))| < 1 / 2 ^ 121 :=
  lt_of_le_of_lt (algebraic_zk p w (by decide +kernel) (by decide +kernel)
    (by unfold Opening.Fits; decide +kernel) ok test ht) step_error_lt

/-- 140 elements for the public tape and 36,060 for the simulator. -/
theorem step_randomness :
    (Block.challenges stepShape stepConfig).width = 140 ∧
    (Block.coins stepShape stepConfig).width = 36060 ∧
    (Block.joint stepShape stepConfig).width * Bits.width = 6371200 := by decide +kernel

/-- The same bound with a fixed number of independent random bits, including reduction bias. -/
theorem step_sample_zk (p : Public stepShape stepConfig)
    (w : Tape stepShape stepConfig → Prover stepShape)
    (ok : ∀ a, Good a → Valid a p (w a))
    (test : Tape stepShape stepConfig → View stepShape stepConfig → ℚ)
    (ht : ∀ a v, 0 ≤ test a v ∧ test a v ≤ 1) :
    |avg (fun a => real a p (w a) (test a)) -
      avg (fun seed => Function.uncurry test (sample p seed))| < 1 / 2 ^ 121 :=
  lt_of_le_of_lt (sample_zk p w (by decide +kernel) (by decide +kernel)
    (by unfold Opening.Fits; decide +kernel) ok test ht) (by
      change error stepShape stepConfig + (↑((Block.challenges stepShape stepConfig).width +
        (Block.coins stepShape stepConfig).width) : ℚ) * Bits.bias < _
      rw [step_randomness.1, step_randomness.2.1]
      decide +kernel)

end Results
