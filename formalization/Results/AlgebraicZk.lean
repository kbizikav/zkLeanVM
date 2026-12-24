module

public import Guest.StepZeroKnowledge

@[expose] public section

/-! # Statistical simulation of the masked Step field messages -/

namespace Results

open LeanVM.Fs LeanVM.ZeroKnowledge Guest.Reader

/-- With independent public coins, the test sees the verifier tape, execution
messages and WHIR opening together. `Valid` requires true, well-formed
opening claims whenever replay reaches WHIR. See `ZeroKnowledge.md` for
the experiment and its boundary with the compiled proof. -/
theorem step_algebraic_zk (p : Public stepShape stepConfig)
    (w : Tape stepShape stepConfig → Prover stepShape)
    (ok : ∀ a, Good a → Valid a p (w a))
    (test : Tape stepShape stepConfig → View stepShape stepConfig → ℚ)
    (ht : ∀ a v, 0 ≤ test a v ∧ test a v ≤ 1) :
    |avg (fun a => real a p (w a) (test a)) -
      avg (fun a => simulation a p (test a))| < 1 / 2 ^ 121 :=
  lt_of_le_of_lt (algebraic_zk p w step_height_pos step_fold_pos step_fits ok test ht)
    step_error_lt

end Results
