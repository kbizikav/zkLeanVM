module

public import Guest.StepZeroKnowledge

@[expose] public section

/-! # Statistical simulation of the masked Step field messages -/

namespace Results

open LeanVM.Fs LeanVM.ZeroKnowledge Guest.Reader

/-- The test sees the verifier's coins, the execution messages and the WHIR
opening together. `Valid` says that the claims passed to the opening are
well-formed and true whenever the verifier gets that far. `ZeroKnowledge.md`
describes the two experiments and what they leave out of the Rust proof. -/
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
