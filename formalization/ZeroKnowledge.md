# What the zero-knowledge proof covers

[Results.step_algebraic_zk](Results/AlgebraicZk.lean) bounds the statistical
distance between two **joint field-message views** of a masked direct proof.
It uses the Step reader's [dimensions](Guest/Reader.lean) and
[WHIR parameters](Guest/Parameters.lean).
The bound is strictly below `2^-121` under the hypotheses below. It measures the
simulation error of this projection. It gives no security level for a deployed system.

## The two experiments

Start with [Public, Prover, Valid, real and simulator](LeanVM/ZeroKnowledge/Security.lean).
The program, public input, memory and table sizes, opening configuration and other
public parameters are fixed. Verifier coins are independent of the fresh prover
randomness. The theorem averages over a uniform tape of three extension elements
for the shared pad point, one challenge per line and all out-of-domain (OOD) points.
The other verifier draws may be fixed arbitrarily, including repeated query positions.

* In `real`, private data provide ordinary execution values, sumcheck polynomials
  and a table built from the sampled pad cells. The data can depend on the verifier
  tape. The ordinary values are independent of the fresh pads. Each line polynomial
  can depend on its own random direction. The masked execution messages determine
  the initial opening claims. The [honest opening](LeanVM/ZeroKnowledge/Honest.lean)
  uses the same table throughout.
* `simulator` takes the public data, verifier tape and its own random coins. It has
  no argument for the trace, witness, committed table or actual pads. It generates
  the masked execution messages, computes opening claims by the same public replay,
  and generates a consistent hiding opening.
* The test can inspect the verifier tape, **all** execution messages and the entire
  [opening disclosure](LeanVM/ZeroKnowledge/Disclosure.lean) together. This includes
  opened row values, OOD answers, sumcheck messages, the blind claim, final revealed
  coefficients, mask polynomials and blinding rows. A failed execution replay yields
  the execution fields and `none` in both experiments. The bound holds for every
  rational test in `[0,1]`, including every indicator function, with no computational
  restriction on the test.

### Correctness premise

For each good tape and every choice of pad cells for which replay reaches WHIR,
`Valid` requires a table of the configured size, matching statement dimensions,
`PadClaim.fits` and [ZkHoldsW](LeanVM/Fs/Zk.lean). The last condition says that
the weighted table queries are true with the specified pad corrections and that
the pads satisfy the ledger's linear equation. These are deterministic conditions.
[Start](LeanVM/ZeroKnowledge/Start.lean) and [Correctness](LeanVM/ZeroKnowledge/Correctness.lean)
derive the opening identities, including the last folded rows, from these conditions.
The generic theorem also requires positive execution height, positive fold lengths
and a consistent folding schedule. [StepZeroKnowledge](Guest/StepZeroKnowledge.lean)
checks these conditions and the numerical bounds for Step.

For the concrete layout, take `Prover.table := Piop.stack data unused`, where
`data` ends at the start of the aligned pad region and `unused` fills its suffix.
[Piop.stack_pad](LeanVM/ZeroKnowledge/Cells.lean) proves that the verifier's
weighted sum over this table returns precisely the pad spent at each index.
The simulation allows any table function satisfying `Valid`.

This is conditional on the execution front end. There is no proof here that
every Rust execution produces inputs satisfying `Valid`, or that an execution
succeeds. In particular, the theorem does not condition on success after sampling
coins. A separate argument would be needed for selective retries.

## Why the simulation works

1. [PadRank](LeanVM/ZeroKnowledge/PadRank.lean) proves that evaluating eight
   uniform base-field cells at a good common point gives a uniform extension
   element. The trilinear weights span the extension. A four-dimensional span
   containing 1 grows under multiplication by any non-base element because the
   field extension has prime degree five. Disjoint blocks are independent for
   this fixed point.
2. [Messages](LeanVM/ZeroKnowledge/Messages.lean) and [Piop](LeanVM/ZeroKnowledge/Piop.lean)
   show joint uniformity of sealed values, line coefficients and points, and
   masked sumcheck tails and initial sums. Constants are omitted on the wire.
   [Ledger](LeanVM/ZeroKnowledge/Ledger.lean) restores them and supplies the
   fields in order to the existing [zkArgumentP](LeanVM/Fs/CodeZk.lean) verifier
   tree. The interpreter supplies independent public samples and skips hashing.
3. [Rows](LeanVM/ZeroKnowledge/Rows.lean) proves that the opened symbols of
   a blinded code have the law of a blinded zero message. Interpolating on
   distinct nonzero query points proves this even with repetitions. The
   simulator evaluates the zero code directly. [Whir](LeanVM/ZeroKnowledge/Whir.lean)
   removes dependencies in reverse order, including the old randomness reused
   in a switch and the fresh high coefficients for OOD answers.
4. [Base](LeanVM/ZeroKnowledge/Base.lean) samples the final combined reveal
   uniformly. Subtracting the public mixing challenge times the target or
   the already opened rows gives the correlated blind claim and blind rows.
   The last plain sumcheck is computed on the revealed table and public weights.

For `P = 2130706433`, the extension has `P^5` elements. [Error](LeanVM/ZeroKnowledge/Error.lean)
charges for the common pad point once and for zero line or OOD challenges.
On every good fixed tape the two laws are exactly equal. Step has 19 GKR
layers, hence 21 line challenges, and four OOD samples. The bound is

```
(3 + (1 + 1/P)^2) / P^4 + (21 + 4) / P^5  ≈ 1.94073 × 10^-37.
```

## Sampling cost

[`sample`](LeanVM/ZeroKnowledge/Sampler.lean) builds one view from a flat random
input. [Tape](LeanVM/ZeroKnowledge/Tape.lean) partitions the input by explicit
bijections. For Step, 140 base elements supply the varying public draws and
36,060 supply the simulator. [Bits](LeanVM/ZeroKnowledge/Bits.lean) uses one
independent 176-bit word per element, reduced modulo `P`. The fixed input is
6,371,200 bits. A partial residue block contributes at most `P / 2^176` per
word. [Results.step_sample_zk](Results/ZeroKnowledge.lean) includes this bias
and still gives a bound below `2^-121`.

The simulator never evaluates the expectations in the theorem. Its cost can
be read from the following loops, counting operations in the fixed fields.

* Public replay includes a multilinear evaluation linear in the length of
  the public bytecode. The remaining loops follow the public argument and
  opening schedules. The private table of `2^25` elements is never built.
* For one column with `q` queries, evaluating the `q` blinding coefficients
  at each point takes `O(q² + q log(1 + offset))` field operations. The
  [compiled evaluator](LeanVM/ZeroKnowledge/Rows.lean) uses Horner evaluation
  and binary powering. The initial oracle has 64 columns with 160 queries each.
* With `r` final variables, the blind claim sums over `2^r` points. The final
  [quadratic sumcheck](LeanVM/ZeroKnowledge/Plain.lean) evaluates its summand
  at `3(2^r - 1)` points. Each summand evaluates the final table and a sum of
  public weight terms. For Step, `r = 3`, giving 8 and 21 points respectively.

This gives polynomial work in the explicit public data and message sizes for
the Step schedule. For an asymptotic family the schedule itself must have
polynomial size, including the column counts and final table. Lean verifies
the distribution and random input size. The above runtime analysis is
informal. A machine-checked running-time bound for a family of instances
remains open. See the [honest-verifier definition](https://cseweb.ucsd.edu/classes/fa02/cse208/lec3.html)
for the polynomial-time requirement.

## Boundary with the implementation

The intended correspondence is with the
[pad allocation and evaluation](../leanvm/crates/lean_prover/src/prove_execution.rs),
[masking transcript](../leanvm/crates/sub_protocols/src/zk_pads.rs),
[sumcheck compression](../leanvm/crates/backend/fiat-shamir/src/prover.rs)
and [hiding WHIR prover](../leanvm/crates/whir/src/zk.rs). This correspondence
has not been verified against the compiled program.

The view excludes Merkle roots, salts and authentication data, unopened code
symbols, Fiat–Shamir hash states, grinding, serialization, implementation
errors and timing. The proof idealizes independent randomness and makes no
claim about the implementation's pseudorandom generator. It does not cover
malicious verifier strategies, recursive wrappers or privacy of the public
program, inputs and dimensions. Extending the result to the serialized proof
requires a joint simulation of commitments and openings and a justification
for the transcript-dependent challenges.

## Checking

From this directory, run `./check-all.sh lean` for the core proof and its axiom
guards. `import Results.ZeroKnowledge` provides both Step theorems.
Run `lake build Results.ZeroKnowledge` to build them and
`lake env lean --run cli/ZeroKnowledgeCheck.lean` for the executable check with
`2^21` synthetic bytecode elements. Lean checks that the fixture has the
same shape as the two theorems. The first timer includes generation and
materialization of the entire view, including the varying verifier tape.
The check expects 10,240 base and 6,200 extension elements, equivalent to
41,240 base elements. The second timer also includes replay, distinct and
repeated position checks, the final opening equations and a failed replay.
Both exclude Lean startup. The fixture is independent of Rust test vectors.
