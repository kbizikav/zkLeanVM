# Zero knowledge of the Step proof

[`Results.step_proof_zk`](Results/ProofZk.lean) proves, in the random-permutation model, that the Step proof read by the verifier can be simulated from public data alone for the Step reader's [dimensions](Guest/Reader.lean) and [WHIR config](Guest/Parameters.lean). The theorem covers the masked field elements, salted Merkle trees, and Fiat–Shamir together. It applies to the Lean honest prover (`honestProver`): the prover commits its table, then computes each argument input from the challenges read so far, assuming only completeness (`Valid`). The distinguishing advantage is at most `NE / P^8 + stepError`.

The proof combines three pieces: [algebraic simulation](#algebraic-simulation) of the field elements, [salted leaves](#salted-leaves), and [Fiat–Shamir](#fiat-shamir). [The whole proof](#the-whole-proof) joins them, and [Scope and gaps](#scope-and-gaps) lists what remains outside the proof.

## Algebraic simulation

[`algebraic_zk`](LeanVM/ZeroKnowledge/Security.lean) proves that the field elements of a masked proof can be simulated without the witness under uniform verifier challenges. Its error bound `error s c` is below `2^-121` for the Step ([`step_error_lt`](Guest/StepZeroKnowledge.lean)).

### Experiment definitions

The review surface is [`LeanVM/ZeroKnowledge/Security.lean`](LeanVM/ZeroKnowledge/Security.lean): `Public`, `Prover`, `Valid`, `real`, `simulator`, and `View`.

The program, public input, memory/table sizes, and opening config are public and fixed, and verifier challenges are independent of the prover's masks. The bound averages over the challenge *tape*:
- the common pad evaluation point (3 extension-field elements),
- one challenge per masked line, and
- all out-of-domain (OOD) points.

All other verifier challenges and query positions may be fixed arbitrarily (repeated query positions are permitted).

- **`real`**: runs the masked prover with private unmasked execution values, sumcheck polynomials, and a table containing the sampled pad cells. These may depend on the tape, except that unmasked values may not depend on the pads (a line polynomial may depend on its own line challenge). The execution messages determine the claims passed to the [honest opening](LeanVM/ZeroKnowledge/Honest.lean), using the same table throughout.
- **`simulator`**: receives only public inputs, the tape, and fresh coins (no witness, table, or pads). It samples execution messages, computes the opening claims as the verifier does, and samples a consistent opening.
- **Distinguisher**: any computationally unbounded function `test : Tape → View → ℚ` taking values in `[0, 1]`. It sees the tape, execution messages, and full [opening disclosure](LeanVM/ZeroKnowledge/Disclosure.lean) (opened rows, OOD answers, sumcheck messages, blind claim, final coefficients, mask polynomials, and blinding rows). If execution messages are rejected, both experiments output `(pre, none)`.

#### `Valid` hypothesis

`algebraic_zk` assumes `Valid` on every tape outside the exceptional set, while `step_proof_zk` assumes it only on challenge lines produced by `readOf` outside that set. Whenever the verifier accepts the execution messages and proceeds to opening:
- the table has the configured length and the claim dimensions satisfy `PadClaim.fits`, and
- the opening claims hold on the table after pad corrections, and the pads satisfy [`ZkHoldsW`](LeanVM/Fs/Zk.lean).

These conditions are purely deterministic; [`Start`](LeanVM/ZeroKnowledge/Start.lean) and [`Correctness`](LeanVM/ZeroKnowledge/Correctness.lean) derive the remaining honest-opening invariants from them. The generic theorem also requires positive execution height, positive fold lengths, and a consistent folding schedule, all discharged for the Step in [`Guest/StepZeroKnowledge.lean`](Guest/StepZeroKnowledge.lean).

For the concrete pad layout, instantiate `table := Piop.stack data unused` (with `data` ending where the pad region begins); [`Piop.stack_pad`](LeanVM/ZeroKnowledge/Cells.lean) shows that the verifier's weighted sum recovers each pad index.

The proof does not establish that every Rust execution satisfies `Valid`, that proving succeeds, or that a prover cannot abort and retry after observing challenges.

### Proof outline

1. **Uniform pads** ([`PadRank.lean`](LeanVM/ZeroKnowledge/PadRank.lean)): each pad evaluates 8 random base-field cells at the shared 3-coordinate point. Outside the exceptional set, a 4-dimensional subspace containing `1` multiplied by a non-base element spans the degree-5 extension (5 is prime), so each pad is uniform and distinct pads are independent.
2. **Uniform execution messages** ([`Messages.lean`](LeanVM/ZeroKnowledge/Messages.lean), [`Piop.lean`](LeanVM/ZeroKnowledge/Piop.lean)): sealed values, lines, and masked sumchecks (dropping constant coefficients) are jointly uniform. [`Ledger.lean`](LeanVM/ZeroKnowledge/Ledger.lean) reconstructs the constant coefficients and runs [`zkArgumentP`](LeanVM/Fs/CodeZk.lean) with independent challenges instead of hashing.
3. **Blinded zero rows** ([`Rows.lean`](LeanVM/ZeroKnowledge/Rows.lean), [`Whir.lean`](LeanVM/ZeroKnowledge/Whir.lean)): interpolation over distinct query points shows that opened rows match a blinded zero codeword, even with repeated queries. Elimination proceeds backward from the last oracle because each code switch reuses the previous oracle's randomness.
4. **Final reveal** ([`Base.lean`](LeanVM/ZeroKnowledge/Base.lean)): the prover reveals the uniform value `blind + gamma * secret`. The simulator samples this sum first, subtracts `gamma` times the public target and opened rows to form the blind claim and blind rows, and finishes with the plain sumcheck over the revealed table and public weights.

For every tape outside the exceptional set, `real` and `simulator` induce identical distributions. [`Error.lean`](LeanVM/ZeroKnowledge/Error.lean) bounds the probability of landing in the exceptional set (a bad pad point, or a zero line challenge or OOD point). With `P = 2130706433` (`|EF| = P^5`), 19 GKR layers (21 line challenges), and 4 OOD points:

```text
(3 + (1 + 1/P)^2) / P^4 + (21 + 4) / P^5  ≈ 1.94073 × 10^-37
```

### Sampler and cost

[`sample`](LeanVM/ZeroKnowledge/Sampler.lean) drives the simulator from a fixed bit string supplying both the tape and the simulator's coins ([`Tape.lean`](LeanVM/ZeroKnowledge/Tape.lean) proves each element is consumed exactly once). [`Bits.lean`](LeanVM/ZeroKnowledge/Bits.lean) reduces one 176-bit word modulo `P` per element, introducing bias `≤ P / 2^176` per word; `sample_zk` adds this bias to the simulation error.

Running time is not formalized in Lean. From code inspection:
- Ledger checking performs one multilinear evaluation linear in the public bytecode length; the remaining loops follow the public schedule and never allocate the `2^25`-element private table.
- A column with `q` queries takes `O(q^2 + q log(1 + offset))` field operations (Horner's method plus binary powering in [`Rows.lean`](LeanVM/ZeroKnowledge/Rows.lean)). Oracle 0 has 64 columns × 160 queries.
- With `r` final variables, the blind claim sums over `2^r` points and the final [sumcheck](LeanVM/ZeroKnowledge/Plain.lean) evaluates `3(2^r - 1)` points (`r = 3` for the Step: 8 and 21 points).

For a growing family of instances, polynomial-time simulation also requires the schedule (column counts and final table size) to remain polynomial.

## Salted leaves

[`LeanVM.Hiding.leaves_hide`](LeanVM/Hiding/Commit.lean) proves, in the same random-permutation model used for soundness, that salted leaf digests hide their rows. Each leaf consists of a row followed by at least 4 uniform field elements, with total length `8 * (n + 1)`, hashed by `spongeHash` over eight-element chunks from last to first so that the salt is absorbed first. Given the digests of `L` leaves, any computation making at most `Q` permutation calls from an injective initial table `E` distinguishes two choices of rows with probability at most `2 * L * saltedBound E (1/P^4) n (L * (n + 1) + Q) N`, whose leading term is `2 * L * (2|E| + L(n + 1) + Q) / P^4` plus `1/P^8` and `1/P^16` terms. The distinguisher is free to build the Merkle tree, open other leaves, and perform arbitrary operations on the digests.

The proof swaps out one leaf at a time ([`ex_many`](LeanVM/Hiding/Many.lean)): each sponge output is first replaced by an independent uniform value and then removed from the permutation table ([`ex_hidden`](LeanVM/Hiding/Hidden.lean)). Removal costs the probability that the computation hits one of the hidden edges, which the salt keeps at `1/P^4` per query.

## Fiat–Shamir

[`LeanVM.Hiding.fiat_shamir_sponge`](LeanVM/Hiding/Programming.lean) proves, in the same model, that the verifier's duplex sponge can be programmed. Each eight-element message overwrites the rate before permuting (`observe`), each challenge reads the resulting rate (`sampleRate`), and proof of work permutes nonces `0, 1, …` until one produces the required low zero bits.

A prover (`Talk`) sends messages, observes rates and winning nonces, and may also query the permutation directly (for example, to build Merkle trees). The theorem compares the real run followed by a distinguisher with an ideal run that samples every sponge state uniformly, answers the prover's permutation calls from a table excluding those sponge edges, and hands the programmed edges to the distinguisher. Their difference is bounded by the probability that the prover's own calls hit an input of the sponge's leading block (whose starting capacity the prover may know), plus terms in `1/P^8` and `1/P^16`.

The coupling runs both executions step by step ([`ex_sponge`](LeanVM/Hiding/Programming.lean)) until a sampled ideal state collides with the table. Because the prover observes only rates during the ideal run, the capacities can be deferred and drawn after the prover finishes, hitting the table only by chance ([`ex_ideal_factor`](LeanVM/Hiding/Programming.lean), [`ex_bad_caps`](LeanVM/Hiding/Sponge.lean)).

[`fiat_shamir_zk`](LeanVM/Hiding/Programming.lean) lifts any simulator of the interactive protocol (with uniform challenges and prover permutation queries) to a simulator of the non-interactive proof that samples sponge states and programs the permutation with them.

In the model, proof of work returns the smallest valid nonce and stops if none of `P` nonces succeeds. The Rust prover searches across multiple threads and may return a different valid nonce.

## The whole proof

[`LeanVM.Hiding.step_zk`](LeanVM/Hiding/StepZk.lean) establishes zero knowledge for the complete Step proof read by the verifier in the random-permutation model. The prover is modeled as a move tree in the verifier's order (`zkBodyP`, `zkArgumentP`, `verifyZkWhirP`): messages, duplex steps, challenges read from rates, proof of work, salted Merkle trees, and openings ([`StepWire.lean`](LeanVM/Hiding/StepWire.lean)). Its messages form the algebraic model's view on the challenges it reads. The simulator samples uniform sponge states, simulates the view on the challenges derived from their rates, and emits the corresponding moves, storing only the rows opened by the view (`viewRows`).

`step_zk` applies to any prover that is complete (`Valid`), causal (`hcausal`: each move depends only on challenges read earlier), and consistent with opened leaves (`hrows`: each opened leaf holds the row `viewRows` reads from the view). For the honest prover, which computes messages and trees from its coins and prior challenges (`Seg.stepH`), takes each argument input from the challenges read so far (`StepProver`, `inputOf`), and commits the actual codewords for the table, masks, and blinds (`honestRows`), causality and leaf consistency hold by construction. So [`step_zk_honest`](LeanVM/Hiding/HonestStep.lean) and `step_zk_fresh_honest` assume only completeness, and [`Results.step_proof_zk`](Results/ProofZk.lean) specializes `step_zk_fresh_honest` to the Step parameters.

[`stepError`](LeanVM/Hiding/StepZk.lean) sums:
- the algebraic simulation error ([`step_bad`](LeanVM/Hiding/StepZk.lean)), since every challenge is read from a distinct fresh rate so the tape is uniform (requiring sealed values, AIR degree `> 1`, and columns, all satisfied by the Step);
- `shownBound` for each leaf across the salted trees (`stepTrees`);
- the sponge programming terms in `1/P^8` and `1/P^16`.

Beyond `stepError`, `step_zk` retains the probability that the permutation table at the end of the prover's run contains an input from the sponge's leading block (`BlockHit`). [`step_zk_fresh`](LeanVM/Hiding/StepZk.lean) and `step_proof_zk` average over a starting capacity drawn independently of the table (like a fresh permutation output), bounding that term by `NE / P^8`.

## Scope and gaps

The Rust prover was checked against the Lean definitions by code inspection rather than differential execution on shared inputs:

| Lean | Rust |
| --- | --- |
| `Pad.eval` on 8 uniform base cells at the shared point | `prove_execution.rs`: cells drawn by rejection sampling, `pad_zeta` sampled after commitment |
| `seal_uniform` (`values + pads`) | `ZkProver::seal` |
| `Line.sent` | `ZkProver::line`: coefficients plus pads, then `t`, then `values + t * direction` |
| `Batch.sent` (tails `eps * plain + 2^(n-1-i) * mask`, scalar `eps * claim + total`) | `ZkProver::sumcheck` and `add_sumcheck_polynomial`; the transcript drops each constant coefficient |
| `Piop.messages` order: top line, GKR layers, sealed values, AIR sumcheck, AIR line | `prove_gkr_quotient_zk`, `prove_generic_logup_zk`, masked branch of `prove_execution_inner` |
| `Opening.real`, `Opening.disclose` | `ZkWhirConfig::prove` in `whir/src/zk.rs` |

Once pads are active, `ZkProver` rejects any other transcript write and any sumcheck outside `ZkProver::sumcheck`, preventing a new protocol step from accidentally emitting an unmasked value.

Because the Lift and terminal proofs wrapping a Step proof are computed from that Step proof and public data alone, they leak no additional information: a distinguisher in `step_zk` or `step_proof_zk` can construct them itself while counting their permutation calls in its query budget.

Not covered by the Lean proofs:
- equivalence between the Rust prover and `Seg.stepH` beyond the table above, and completeness (`Valid`) of the Rust prover
- a starting capacity whose leading-block inputs already appear in `E₀` (left as the `BlockHit` term in `step_zk`; averaged away to `NE / P^8` in `step_zk_fresh` and `step_proof_zk`)
- parallel proof-of-work nonce selection in Rust versus sequential smallest-nonce search in the model
- byte serialization of the proof
- prover randomness (modeled as ideal uniform coins; Rust uses `rand::rng()` and derives each tree's salts from a ChaCha seed)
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

`./check-all.sh guest` also runs the last two commands. [`cli/ZeroKnowledgeCheck.lean`](cli/ZeroKnowledgeCheck.lean) executes `sample` on fixed inputs with synthetic bytecode of length `2^21` (matching the Step shape, with no Rust vectors) and verifies:
- output size: 10,240 base-field + 6,200 extension-field elements (41,240 base elements total),
- final opening equations with both repeated and distinct query positions, and
- that rejected execution messages produce no opening.

It reports view-generation time and total time including checks (both excluding Lean startup).
