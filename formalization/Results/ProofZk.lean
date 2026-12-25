module

public import Guest.StepZeroKnowledge
public import LeanVM.Hiding.HonestStep

@[expose] public section

/-! # Zero knowledge of the whole Step proof -/

namespace Results

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge
  LeanVM.ZeroKnowledge.Opening LeanVM.Hiding Guest.Reader

set_option synthInstance.maxSize 1024

/-- In the random-permutation model, the honest prover's Step proof, with its salted Merkle trees
and Fiat–Shamir, followed by any distinguisher `D` that calls the permutation at most `QD` times,
satisfies `f` as often as the simulator's, which sees only the public data, up to `NE / P^8` and
`stepError`. The prover `w` commits its table, then computes each input of the argument from the
challenges read before it. The starting capacity is drawn independently of the table, as a fresh
answer of the permutation is. `Valid` (`ok`) is the prover's completeness on each line of
challenges the proof reads (`readOf`). `stepError` adds the sponge's terms, `shownBound` per salted
leaf and the algebraic simulation's error, below `2^-121` for the Step (`step_error_lt`). -/
theorem step_proof_zk (program : Piop.Instance) (shape : program.shape = stepShape) (dims : List F)
    (w : StepProver stepShape) {β : Type} (D : List Event → Comp β) {f : β → ℚ}
    (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1)
    {M QD NE N : ℕ} (hD : ∀ τ, Free.QueryCostAtMost permutationCallCost (D τ) QD)
    (r₀ : Half) (E₀ : Edges) (hE₀ : Inj E₀)
    (ok : ∀ R, let sd := readOf stepShape stepConfig program shape dims R
      Good (tapeOf (s := stepShape) (c := stepConfig) sd) →
        Valid (tapeOf sd) (publicOf (c := stepConfig) program shape sd) (w.on sd))
    (hfit : ShapesFit M (stepTrees stepConfig true))
    (hNE : E₀.length + costOfShapes (stepTrees stepConfig true) ≤ NE) (hN : NE + QD ≤ N)
    (hNL : N + costS (stepPat stepShape stepConfig program shape dims) < stateCount)
    (hM : N + (M + 1) < stateCount) :
    Ex anyState (fun u =>
      |Ex (uniformC (ProverCoins stepShape stepConfig)) (fun ω =>
          Ex (saltsOf (stepTrees stepConfig true)) fun σss =>
          Ex (((realRun (schedTalk r₀ (honestProver program shape dims w) ω σss) (capS u) []
            >>= D).interp lazyPermutation).run E₀) (fun p => f p.1))
        - Ex (((stepSim (c := stepConfig) program shape dims r₀ >>= fun p =>
            liftC (statesC p.2.length) >>= fun us =>
            withEdges (stepEdges (capS u) p.2 us).2 (D p.1)).interp lazyPermutation).run E₀)
            (fun p => f p.1)|)
      ≤ NE / (P : ℚ) ^ 8 + stepError (s := stepShape) (c := stepConfig) program shape dims M QD NE N :=
  step_zk_fresh_honest program shape dims w D hf hD r₀ E₀ hE₀ step_height_pos step_fold_pos step_fits
    ok hfit (by decide +kernel) (by decide +kernel) (by decide +kernel) hNE hN hNL hM

end Results
