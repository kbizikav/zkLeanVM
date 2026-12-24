module

public import Results.AlgebraicZk

@[expose] public section

/-! # Executable simulation of the masked Step field messages -/

namespace Results

open LeanVM.Fs LeanVM.ZeroKnowledge Guest.Reader

/-- Under the assumptions of `step_algebraic_zk`, `sample` computes the verifier's
coins and the whole view from 6,371,200 independent bits. The bound includes the
bias from reducing the random words to field elements. -/
theorem step_sample_zk (p : Public stepShape stepConfig)
    (w : Tape stepShape stepConfig → Prover stepShape)
    (ok : ∀ a, Good a → Valid a p (w a))
    (test : Tape stepShape stepConfig → View stepShape stepConfig → ℚ)
    (ht : ∀ a v, 0 ≤ test a v ∧ test a v ≤ 1) :
    |avg (fun a => real a p (w a) (test a)) -
      avg (fun seed => Function.uncurry test (sample p seed))| < 1 / 2 ^ 121 :=
  lt_of_le_of_lt (sample_zk p w step_height_pos step_fold_pos step_fits ok test ht)
    step_sample_error_lt

end Results
