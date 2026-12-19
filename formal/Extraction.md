# Knowledge soundness of a single masked execution

[Proof index](README.md) · [Generic proof](ProofGuide.md) · [One-level recursion](OneLevel.md)

[`nonrecursive_knowledge_soundness`](ZkLeanVM/Extract/Reduction.lean)
uses an **executable, straight-line extractor** for the `direct` entry of
[`upstream_100_zk.json`](../prover/profiles/upstream_100_zk.json). It runs
the prover once without rewinding. At `Q = 2^40` permutation queries,
the probability that the program is well formed, the proof is accepted
and extraction fails is below `2^-60` in the random-permutation model.

## Statement

The prover chooses a program, public input and proof. The [experiment](ZkStatement/Soundness.lean)
samples the prover's coins and a uniform permutation on 16 KoalaBear
elements. The prover and verifier share that permutation. The VM uses
fixed [`Poseidon.permute`](ZkStatement/Poseidon.lean). On **every** path
`Q` bounds the prover's forward and inverse queries, including repeats.
Coin draws are free.

Let `E = extract Decoder.reference directRows`. Define `bad` to mean that
the program is well formed, the proof is accepted and `E` fails to return
a valid execution for this submission and the prover's own log. For
`2^30 ≤ Q ≤ 2^100` the theorem gives three conclusions.

1. `produceWitness Decoder.reference A` uses at most `Q` permutation
   queries. After the prover stops, extraction needs no further oracle
   calls or verifier run.
2. `Pr[bad] < Q / 2^100`. This bounds the joint event. A conditional
   failure rate among accepted proofs would also depend on acceptance
   probability.
3. For any predicate `S` on the program, input and proof,
   `Pr[acceptedSubmission S] < Pr[returnedWitness S] + Q / 2^100`.
   Both events require a well-formed program. The second game can also
   recover a valid execution from a rejected submission.

[`produceWitness_sound`](ZkLeanVM/Extract/Reduction.lean) certifies every
nonempty return without assuming acceptance. The same run produced the
submission and the log. The returned witness satisfies
[`Execution.Valid`](ZkStatement/Vm.lean). Several executions can satisfy
that relation, so this alone leaves the prover's actual history undetermined.

### Parameters and overhead

The [direct profile](ZkLeanVM/Extract/Direct.lean) enables execution
masking and hiding WHIR openings, with 22 grinding bits. The kernel
checks the 14 rows for 16 through 29 variables. The opening budget is
88,007 calls and an accepted proof has at most 93,319 chunks.

[`direct_knowledge_soundness`](ZkLeanVM/Extract/Sound.lean) works for any
certified decoder and any budget with the full `knowledgeError` expression.
For `Q ≤ 2^100`, `error_with_verifier` bounds it by
`0.991 × (Q + 8,481,932) / 2^100`. The additive overhead includes
verification. The [probability calculation](ProofGuide.md#whir-and-fiatshamir)
also accounts for permutation events and changes to the submitted roots.
For `Q ≥ 2^30` within that range, the simpler per-query estimate follows.

## Extractor

1. [`collect`](ZkLeanVM/Extract/Reduction.lean) records forward and inverse
   query pairs. Each index uses the oldest matching entry. `produceWitness_eq`
   connects these pairs to the full experiment transcript. Erasing the
   result preserves the adaptive query tree, including coins and every
   possible branch (`produceWitness_straight_line`).
2. `OnTape` connects the verifier's reads to submitted cells. The first
   padded chunk fixes the dimensions. The next eight cells give the root.
   The extractor selects a single row and opens the salted first commitment
   from the log. Missing openings use the same default as the soundness proof.
   If the root is absent, every row defaults to zero. The inverse NTT would
   return just the zero message. [`executionCandidates_eq`](ZkLeanVM/Extract/Execution.lean)
   justifies replaying that candidate directly. Some programs accept it.
3. A full inverse NTT interpolates all 64 columns. When all degree checks
   pass, any sufficiently close table has those polynomials
   ([`Transform.tryTable_eq`](ZkLeanVM/Extract/Transform.lean)).
   Otherwise the reference decoder uses Guruswami–Sudan with Lee–O’Sullivan
   interpolation and Roth–Ruckenstein root finding. The first oracle has
   base-field symbols. Sufficient agreement forces the close polynomial to
   have base-field coefficients. The joint agreement test retains whole rows
   while merging column lists. The extractor removes the masks after decoding.
4. `unpack` reads the memory and initial frame pointer out of each candidate.
   The first execution passing VM replay is returned. `extract_valid` holds for
   **every** successful return, including on an arbitrary log. [`Replay.run_eq`](ZkLeanVM/Extract/Replay.lean)
   proves equivalence to the statement's VM, including failed reads.
   [`extract_source`](ZkLeanVM/Extract/Source.lean) proves that the returned
   execution itself is recovered from a table that meets the checked row
   agreement threshold for the first word reconstructed from this log.

If the recovered memory or initial frame pointer is nonzero,
[`direct_coverage`](ZkLeanVM/Extract/Coverage.lean) proves that at least
363/2048 of the first word's row positions have nonzero payloads in the log.
In each of the 14 configurations, a nonzero column of degree below k can
match at most k − 1 zero rows among the required agreements. Positions can
share a path, so the bound does not count distinct queries.

### Classical choice and execution

The [generic `logExtractor`](ZkLeanVM/Fs/Experiment.lean) selects a
witness by classical choice. The direct [`extract`](ZkLeanVM/Extract/Execution.lean)
uses `List.find?` on computed candidates with VM replay. Lean's
`#print axioms` traverses proof dependencies as well as executable data,
so `Classical.choice` can appear in the dependency list of `produceWitness`.
There is no honest-prover, trusted-hardware or initial-capacity premise
in the direct theorem.

### When the recovered execution is determined

The probability bound uses the ordinary agreement threshold a. A stronger
deterministic result applies to a particular table of degree-below-k columns.
If the table agrees with at least N − (a − k) rows of the reconstructed first
word, every decoder candidate agrees with it on at least k rows. Distinct
columns cannot coincide on that many points. The masked coefficients count
towards k.

[`recover_direct`](ZkLeanVM/Extract/Recovery.lean) then identifies the only
possible output. The extractor returns the execution unpacked from that table
if the program is well formed and the execution passes VM replay. Otherwise
it returns nothing. [`direct_recovery_rate`](ZkLeanVM/Extract/Recovery.lean)
checks that agreement on 843/1024 of the rows suffices for all 14 configurations of this profile.
This is a condition on the log and the candidate table. Acceptance alone does
not imply that it holds.

## Work and scope

The [extractor bounds](ZkLeanVM/Extract/Cost.lean) and
[reference decoder bounds](ZkLeanVM/Extract/Reference.lean) use `N = 2^h`
for the selected first oracle's row count. The padded witness
table has `32N` entries and `11 ≤ h ≤ 24`. The bounds below cover unsuccessful
searches and malicious inputs. The program and public input are also scanned.

| Quantity | Kernel-checked bound | Lemmas |
| --- | --- | --- |
| Paid log entries | Q | [`paid_log_length_le`](ZkLeanVM/Extract/Reduction.lean) |
| Total map entries | 3Q | [`index_size_le`](ZkLeanVM/Extract/Log.lean) |
| Merkle lookups for the cached word, after one root lookup | 33N | `merkle_lookups` |
| Scalar decoder calls in list decoding | 64 | `decoding_cost` |
| Agreement tests including rejected pairs | ≤ 66,560 | `decoding_cost` |
| Candidate executions | ≤ 32 | `candidate_bounds` |
| Reference interpolation per column | at most 32 × 32 polynomials, each with ≤ 38N coefficients, ≤ 33² · 38N cancellation steps | `Reference.dimensions`, `Reference.workspace` |
| Reference prefix search per column | ≤ 31N child visits, ≤ 31 raw candidates before deduplication | `Reference.search`, `Reference.candidate_count` |
| Any residual on a prefix | ≤ 32 rows of ≤ 32N coefficients, field-root degree ≤ 31 | `Reference.residual` |
| Full pool, memory cells plus steps and one per candidate | 1,024N | `replay_size` |
| Instruction fetches plus requested extension terms | 2³⁴N | `replay_cost` |

These are query, loop and size bounds. The remaining polynomial-time argument
uses the implementations of the underlying operations. The keys have fixed
width. Tree insertion and lookup take polynomial work in the log length.
The field and its extension have fixed sizes. Direct interpolation uses
polynomial addition, products and division by linear factors on arrays of
length linear in N. Each reducer step scans a bounded matrix and applies a
monomial multiple of a row. Each search node performs polynomial substitutions
of bounded Y-degree and finite-field root splitting of bounded degree. Each
agreement test evaluates at most 64 degree-below-N polynomials on N points.
Together these give polynomial overhead in log length, program size and the
**padded trace size**. Machine instruction counts, stack sizes and wall-clock times
for damaged words remain outside the formal bounds.

The tests compare a second certified backend on short words. The interpolation
and root bounds above are specific to `Decoder.reference`.

The result concerns one Lean verifier. Instantiating its permutation with
a fixed hash, privacy of masking, recursive composition and application
rules each require separate arguments.

## Reproduction

From `formal/` run `./check-all.sh lean vectors`. The first target checks
proofs and axiom lists. The second compares Rust's profile and all 14
WHIR rows with the [checked table](ZkLeanVM/Extract/Direct.lean), verifies
Rust proofs and runs [`ExtractionCheck`](cli/ExtractionCheck.lean).

The extractor tests use synthetic queries because the proof file alone
does not include a private query log. They cover nonzero masks, repeated
and inverse queries, malformed headers, a long VM extension instruction
and two noisy columns. Both columns must agree on the same seven rows.
An empty log and a `2^26`-cell memory exercise the zero candidate with
both the original and a changed public input.
