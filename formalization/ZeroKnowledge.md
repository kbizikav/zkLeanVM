# Zero knowledge of the Step proof

[`Results.step_proof_zk`](Results/ProofZk.lean) proves, in the random-permutation model, that the Step proof the verifier reads can be simulated from the public data alone, for the Step reader's [dimensions](Guest/Reader.lean) and [WHIR config](Guest/Parameters.lean). It covers the masked field elements, the salted Merkle trees and Fiat–Shamir together. The prover is the honest one written in Lean: it commits its table, then computes each input of the argument from the challenges read before it. The theorem assumes only that it is complete (`Valid`). The error is `NE / P^8` plus `stepError`.

The proof has three parts: the [algebraic simulation](#algebraic-simulation) of the field elements, [salted leaves](#salted-leaves) and [Fiat–Shamir](#fiat-shamir). [The whole proof](#the-whole-proof) joins them. [Scope and gaps](#scope-and-gaps) lists what it leaves out.

## Algebraic simulation

[`algebraic_zk`](LeanVM/ZeroKnowledge/Security.lean) proves that the field elements of a masked proof can be simulated without the witness, for uniform verifier challenges. Its error is `error s c`, below `2^-121` for the Step ([`step_error_lt`](Guest/StepZeroKnowledge.lean)).

### Experiment definitions

Review [`LeanVM/ZeroKnowledge/Security.lean`](LeanVM/ZeroKnowledge/Security.lean): `Public`, `Prover`, `Valid`, `real`, `simulator`, and `View`.

Program, public input, memory/table sizes, and opening config are public and fixed. Challenges are independent of the prover's masks. The bound averages over the challenge *tape*:
- the common pad evaluation point (3 extension-field elements),
- one challenge per masked line,
- all out-of-domain (OOD) points.

All other verifier challenges and query positions may be fixed arbitrarily (repeated query positions are allowed).

- **`real`**: runs the masked prover with private unmasked execution values, sumcheck polynomials, and a table holding the sampled pad cells. These may depend on the tape, except that unmasked values may not depend on the pads (a line polynomial may depend on its own line challenge). Execution messages fix the claims passed to the [honest opening](LeanVM/ZeroKnowledge/Honest.lean), using the same table throughout.
- **`simulator`**: takes only public inputs, the tape, and fresh coins (no witness, table, or pads). It samples execution messages, derives the opening claims the way the verifier does, and samples a consistent opening.
- **Distinguisher**: any function `test : Tape → View → ℚ` valued in `[0, 1]`, unbounded in computation. It sees the tape, execution messages, and full [opening disclosure](LeanVM/ZeroKnowledge/Disclosure.lean) (opened rows, OOD answers, sumcheck messages, blind claim, final coefficients, mask polynomials, blinding rows). On rejected execution messages, both experiments output `(pre, none)`.

#### `Valid` hypothesis

`algebraic_zk` assumes `Valid` for every tape outside the exceptional set, and `step_proof_zk` for every line of challenges the proof reads outside it: whenever the verifier accepts the execution messages and proceeds to opening,
- the table has the configured length and claim dimensions satisfy `PadClaim.fits`,
- the opening claims hold on the table after pad corrections, and the pads satisfy [`ZkHoldsW`](LeanVM/Fs/Zk.lean).

These are purely deterministic conditions; [Start](LeanVM/ZeroKnowledge/Start.lean) and [Correctness](LeanVM/ZeroKnowledge/Correctness.lean) derive the remaining honest-opening invariants from them. The generic theorem also requires positive execution height, positive fold lengths, and a consistent folding schedule, discharged for the Step in [`Guest/StepZeroKnowledge.lean`](Guest/StepZeroKnowledge.lean).

For the prover's pad layout, instantiate `table := Piop.stack data unused` (with `data` ending at the pad region start); [`Piop.stack_pad`](LeanVM/ZeroKnowledge/Cells.lean) proves the verifier's weighted sum recovers each pad index.

The Lean proof does not verify that every Rust execution satisfies `Valid`, that proving succeeds, or that a prover cannot abort and retry after seeing challenges.

### Proof outline

1. **Uniform pads** ([`PadRank.lean`](LeanVM/ZeroKnowledge/PadRank.lean)): each pad evaluates 8 random base-field cells at the shared 3-coordinate point. Outside the exceptional set, a 4-dimensional subspace containing `1` multiplied by a non-base element spans the prime-degree-5 extension, so each pad is uniform and distinct pads are independent.
2. **Uniform execution messages** ([`Messages.lean`](LeanVM/ZeroKnowledge/Messages.lean), [`Piop.lean`](LeanVM/ZeroKnowledge/Piop.lean)): sealed values, lines, and masked sumchecks (without constant coefficients) are jointly uniform. [`Ledger.lean`](LeanVM/ZeroKnowledge/Ledger.lean) reconstructs constant coefficients and runs [`zkArgumentP`](LeanVM/Fs/CodeZk.lean) with independent challenges instead of hashing.
3. **Blinded zero rows** ([`Rows.lean`](LeanVM/ZeroKnowledge/Rows.lean), [`Whir.lean`](LeanVM/ZeroKnowledge/Whir.lean)): interpolation over distinct query points shows opened rows match rows of a blinded zero codeword, even with repeated queries. Elimination proceeds from the last oracle backwards because each code switch reuses the previous oracle's randomness.
4. **Final reveal** ([`Base.lean`](LeanVM/ZeroKnowledge/Base.lean)): reveals `blind + gamma * secret`, which is uniform. The simulator samples this sum first, subtracts `gamma` times the public target and opened rows to form the blind claim and blind rows, and finishes with the plain sumcheck over the revealed table and public weights.

For any tape outside the exceptional set, `real` and `simulator` induce identical distributions. [`Error.lean`](LeanVM/ZeroKnowledge/Error.lean) bounds the exceptional set (bad pad point, or zero line challenge / OOD point). With `P = 2130706433` (`|EF| = P^5`), 19 GKR layers (21 line challenges), and 4 OOD points:

```text
(3 + (1 + 1/P)^2) / P^4 + (21 + 4) / P^5  ≈ 1.94073 × 10^-37
```

### Sampler and cost

[`sample`](LeanVM/ZeroKnowledge/Sampler.lean) runs the simulator on a fixed bit string, which gives the tape and the simulator's coins ([`Tape.lean`](LeanVM/ZeroKnowledge/Tape.lean) proves each element is consumed exactly once). [`Bits.lean`](LeanVM/ZeroKnowledge/Bits.lean) reduces one 176-bit word modulo `P` per element, with bias `≤ P / 2^176` per word, and `sample_zk` adds that bias to the simulation's error.

Running time is not formalized in Lean; from inspecting the code:
- Ledger checking performs one multilinear evaluation linear in the public bytecode length; the remaining loops follow the public schedule and never allocate the `2^25`-element private table.
- A column with `q` queries takes `O(q^2 + q log(1 + offset))` field operations (Horner + binary powering in [`Rows.lean`](LeanVM/ZeroKnowledge/Rows.lean)). Oracle 0 has 64 columns × 160 queries.
- With `r` final variables, the blind claim sums over `2^r` points and the final [sumcheck](LeanVM/ZeroKnowledge/Plain.lean) evaluates `3(2^r - 1)` points (`r = 3` for Step: 8 and 21 points).

For a growing family of instances, polynomial-time simulation also requires the schedule (column counts, final table size) to remain polynomial.

## Salted leaves

[`LeanVM.Hiding.leaves_hide`](LeanVM/Hiding/Commit.lean) proves, in the random-permutation model the soundness proofs use, that the digests of salted leaves hide their rows. A leaf is a row followed by at least 4 uniform field elements, hashed as the verifier hashes it (`spongeHash` on its chunks of 8, last to first, so the salt is absorbed first). Any computation given the digests, with at most `Q` permutation calls, tells two choices of `L` rows apart with probability about `2·L·Q/P^4`, plus terms in `1/P^8` and `1/P^16`. The computation may build the Merkle tree, open other leaves and do anything else with the digests.

The proof replaces one leaf at a time ([`ex_many`](LeanVM/Hiding/Many.lean)). The sponge's answers are first made independent and uniform, then removed from the permutation's table ([`ex_hidden`](LeanVM/Hiding/Hidden.lean)). The removal costs the probability that the computation queries one of their edges, which the salt keeps at `1/P^4` per query.

## Fiat–Shamir

[`LeanVM.Hiding.fiat_shamir_sponge`](LeanVM/Hiding/Programming.lean) proves, in the same model, that the verifier's duplex sponge may be programmed. In that sponge, a message of 8 elements overwrites the rate and the state is permuted (`observe`). A challenge is the rate of the state just permuted (`sampleRate`). Proof of work permutes nonces `0, 1, …` until one gives the required zero bits.

The prover is a program that sends messages, reads the rates after them and the nonces found, and may call the permutation, as it does to hash Merkle trees. The theorem compares its run, followed by any computation on the permutation, with an ideal run. The ideal run draws every state the sponge reaches uniformly, runs the prover's calls on a table without those edges, and gives them to the computation that follows. The two differ by the chance that the prover's own calls hit an input of the sponge's leading block, whose starting capacity the prover may know, plus terms in `1/P^8` and `1/P^16`.

The proof runs the two side by side, call by call ([`ex_sponge`](LeanVM/Hiding/Programming.lean)), until the ideal run goes wrong: a state it draws meets the table. The prover sees only rates in the ideal run, so the capacities may be drawn once it is over, and they meet the table only by chance ([`ex_ideal_factor`](LeanVM/Hiding/Programming.lean), [`ex_bad_caps`](LeanVM/Hiding/Sponge.lean)).

[`fiat_shamir_zk`](LeanVM/Hiding/Programming.lean) turns a simulator of the interactive protocol, with uniform challenges and the prover's own permutation calls, into a simulator of the non-interactive proof, which draws the sponge's states and programs the permutation with them.

The model's proof of work returns the smallest nonce that works, and the prover stops when none of `P` nonces works. Rust's search runs on several threads and may return another nonce that works.

## The whole proof

[`LeanVM.Hiding.step_zk`](LeanVM/Hiding/StepZk.lean) proves zero knowledge of the proof the verifier reads, in the random-permutation model. The prover is a tree of moves in the verifier's order (`zkBodyP`, `zkArgumentP`, `verifyZkWhirP`): messages, duplexes, challenges read from the rate, proof of work, Merkle trees of salted rows, and openings ([`StepWire.lean`](LeanVM/Hiding/StepWire.lean)). Its messages are the algebraic model's view on the challenges it reads. The simulator draws uniform states, simulates the view on the challenges their rates give, and sends the moves that view fixes, its trees holding the rows the view opens (`viewRows`) and no others.

The prover is any one that is complete (`Valid`), whose moves depend only on the challenges before them (`hcausal`), and whose trees hold the rows `viewRows` reads from the view at the leaves it opens (`hrows`). The honest prover has the last two properties: [`step_zk_honest`](LeanVM/Hiding/HonestStep.lean) and `step_zk_fresh_honest` need only its completeness, and [`Results.step_proof_zk`](Results/ProofZk.lean) states the latter for the Step. It computes each message and tree from the coins and the challenges read before it (`Seg.stepH`): the argument's inputs are a function of the challenges read so far (`StepProver`), each taken when it is sent (`inputOf`). Its trees hold the real codewords of the table, the masks and the blinds (`honestRows`). The error (`stepError`) adds up:
- the algebraic simulation's error ([`step_bad`](LeanVM/Hiding/StepZk.lean)): each challenge is read from a rate no challenge read before, so the tape is uniform. This needs sealed values, an AIR degree above one, and columns, which the Step has;
- `shownBound` per leaf of the salted trees;
- the sponge's terms in `1/P^8` and `1/P^16`;
- the chance that the table, at the end of the prover's run, holds an input of the sponge's leading block. [`step_zk_fresh`](LeanVM/Hiding/StepZk.lean) bounds it by `NE / P^8` on average over a starting capacity drawn independently of the table, as a fresh answer of the permutation is.

## Scope and gaps

The Rust prover was compared with the Lean definitions by reading the code, not by running both on the same inputs:

| Lean | Rust |
| --- | --- |
| `Pad.eval` on 8 uniform base cells at the shared point | `prove_execution.rs`: cells drawn by rejection sampling, `pad_zeta` sampled after the commitment |
| `seal_uniform` (`values + pads`) | `ZkProver::seal` |
| `Line.sent` | `ZkProver::line`: coefficients plus pads, then `t`, then `values + t * direction` |
| `Batch.sent` (tails `eps * plain + 2^(n-1-i) * mask`, scalar `eps * claim + total`) | `ZkProver::sumcheck` and its `add_sumcheck_polynomial`; the transcript drops each constant coefficient |
| `Piop.messages` order: top line, GKR layers, sealed values, AIR sumcheck, AIR line | `prove_gkr_quotient_zk`, `prove_generic_logup_zk`, the masked branch of `prove_execution_inner` |
| `Opening.real`, `Opening.disclose` | `ZkWhirConfig::prove` in `whir/src/zk.rs` |

When there are pads, `ZkProver` refuses any other transcript write and any sumcheck outside `ZkProver::sumcheck`, so a new protocol step cannot send a plain value without failing.

The lift and terminal proofs that wrap a Step proof are computed from it and public data alone, so they reveal nothing more: a distinguisher of `step_zk` can compute them itself, counting their permutation calls among its queries.

Not covered by the Lean proofs:
- that the Rust prover computes what the honest prover `Seg.stepH` does, beyond the comparison above, and that it is complete (`Valid`)
- a starting capacity that the table already holds inputs of, beyond the term `step_zk` leaves for it
- byte serialization of the proof
- prover RNG (modeled as ideal randomness; Rust uses `rand::rng()`, and draws each tree's salts from a ChaCha seed)
- implementation bugs and timing side channels
- malicious verifier challenges
- public data (program, public inputs, dimensions)

## Running checks

Run from `formalization/`:

```sh
./check-all.sh lean
lake build Results.ProofZk
lake env lean --run cli/ZeroKnowledgeCheck.lean
```

`./check-all.sh guest` also runs the last two commands. [`cli/ZeroKnowledgeCheck.lean`](cli/ZeroKnowledgeCheck.lean) runs `sample` on fixed input with synthetic bytecode of length `2^21` (matching the Step's shape, no Rust vectors) and checks:
- output length: 10,240 base-field + 6,200 extension-field elements (41,240 base elements total),
- final opening equations with both repeated and distinct query positions,
- that rejected execution messages yield no opening.

It prints view-generation time and total time including checks (both exclude Lean startup).
