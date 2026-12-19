# Knowledge soundness of a single masked execution

The entry point is [ZkLeanVM.Extract.nonrecursive_knowledge_soundness](ZkLeanVM/Extract/Reduction.lean).
It fixes the `direct` entry in [upstream_100_zk.json](../prover/profiles/upstream_100_zk.json).
Both masking flags are on. The actual grinding setting is 22.
All names below are in `ZkLeanVM.Extract` unless qualified.

## Statement

A prover chooses a program, public input and proof. It may
query a uniform random permutation on 16 KoalaBear elements in either direction.
Its coins are free. The budget `Q` bounds permutation calls along **every** path.
The verifier continues with the same permutation. The guest VM instruction
for Poseidon uses the fixed `ZkStatement.Poseidon.permute`.

Let `E = extract Decoder.reference directRows`. Let `bad` mean that the
program is well formed, the verifier accepts, and E fails to return a valid
execution on that very submission and the prover's own query log. For
`2^30 ≤ Q ≤ 2^100`, the kernel checks all three conclusions of `nonrecursive_knowledge_soundness`.

* `produceWitness Decoder.reference A` runs the prover once and uses at most Q
  permutation calls. After the prover stops it calls neither oracle nor verifier.
* `Pr[bad] < Q / 2^100`. The probability includes the prover's coins and
  the permutation. It is a **joint** probability. For example, at `Q = 2^40`
  the bound is strictly below `2^-60` (`failure_at_2_pow_40`).
* For any predicate S on the submitted program, input and proof,
  `Pr[acceptedSubmission S] < Pr[returnedWitness S] + Q / 2^100`. Both events include program
  well-formedness. The second game returns the submission and a valid witness.
  It can also recover an execution from a rejected submission.

[`produceWitness_sound`](ZkLeanVM/Extract/Reduction.lean) certifies every successful
return without any probability premise. The program is well formed, the execution
is valid, and the very same prover run produced the submitted program, public
input, proof and a log on which the extractor returns that execution.

[Sound.lean](ZkLeanVM/Extract/Sound.lean) proves `direct_knowledge_soundness` for every budget
with `knowledgeError directRoundError directOpeningCalls` and any certified decoding backend. For `Q ≤ 2^100`,
`error_with_verifier` bounds this error by `0.991 (Q + 8,481,932) / 2^100`. This includes
the verifier, permutation failures and the cost of keeping the first commitment
stable between the two stages. The cost bound for a single opening is 88,007
calls and the bound on an accepted proof is 93,319 chunks. All fractions are rational.

[Execution.Valid](ZkStatement/Vm.lean) requires a memory of size `2^κ` for
`16 ≤ κ ≤ 26` beginning with eight public field elements, a starting PC of zero, and a
successful run to the ending PC. The initial frame pointer is part of the
witness. The result guarantees **a** valid execution. It does not establish
uniqueness or the prover's actual history.

## Extractor

1. `collect` keeps forward and inverse query pairs. The oldest matching entry
   wins in each index. `produceWitness_eq` connects this implementation to the full
   transcript in the [experiment](ZkStatement/Soundness.lean).
   `produceWitness_straight_line` proves that erasing the return value leaves
   the same query tree as the prover, including its coins and every possible
   branch. The extractor does not rewind the prover.
2. `OnTape` connects the verifier's reads to submitted cells. The first
   padded chunk fixes the dimensions. The next eight cells give the root.
   The extractor selects a single row and opens the salted first commitment
   from the log. Missing openings use the same default as the soundness proof.
   If the root is absent, every row defaults to zero. The inverse NTT would
   return just the zero message. [`executionCandidates_eq`](ZkLeanVM/Extract/Execution.lean)
   justifies replaying that candidate directly. Some programs accept it.
3. A full inverse NTT interpolates all 64 columns. When all degree checks
   pass, any sufficiently close table has those polynomials (`Transform.tryTable_eq`).
   Otherwise the reference decoder uses Guruswami–Sudan with Lee–O’Sullivan
   interpolation and Roth–Ruckenstein root finding. The first oracle has
   base-field symbols. Sufficient agreement forces the close polynomial to
   have base-field coefficients. The joint agreement test retains whole rows
   while merging column lists. The extractor removes the masks after decoding.
4. `unpack` reads the memory and initial frame pointer out of each candidate.
   The first execution passing VM replay is returned. `extract_valid` holds for
   **every** successful return, including on an arbitrary log. `Replay.run_eq`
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

Lean's `#print axioms` follows proofs as well as executable data. It reports
`Classical.choice` among the transitive dependencies of `produceWitness`.
The code computes its candidates by interpolation and list decoding, then
uses `List.find?` with VM replay to select a witness. No success assumption
on the extractor, honest-prover restriction, trusted hardware or initial hash
equality is required.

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
checks that agreement on 843/1024 of the rows suffices for all 14 profiles.
This is a condition on the log and the candidate table. Acceptance alone does
not imply that it holds.

## Work and scope

Write `N = 2^h` for the selected first oracle's row count. The padded witness
table has `32N` entries and `11 ≤ h ≤ 24`. The bounds below cover unsuccessful
searches and malicious inputs. The program and public input are also scanned.

| Quantity | Kernel-checked bound | Lemmas |
| --- | --- | --- |
| Paid log entries and total map entries | Q and 3Q | `paid_log_length_le`, `index_size_le` |
| Merkle lookups for the cached word, after one root lookup | 33N | `merkle_lookups` |
| List decoder calls, agreement tests including rejected pairs, candidate executions | 64, 66,560, 32 | `decoding_cost`, `candidate_bounds` |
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
**padded trace size**. Machine instruction counts, stack sizes and wall-clock times for damaged
words remain outside the formal bounds.
The tests compare a second certified backend on short words. The detailed
interpolation and root bounds above are specific to `Decoder.reference`.

The result concerns one Lean verifier in the random-permutation model.
Instantiating that permutation with a fixed hash, zero-knowledge privacy,
recursive composition, the behavior of a particular guest, and contract
withdrawal rules each need separate arguments. [OneLevel.md](OneLevel.md) treats the
compiled Node and both immediate Lift children. Running Rust and Lean on
common vectors checks interoperability for those examples only.

## Reproduction

From `formal/` run `./check-all.sh lean` and `./check-all.sh vectors`.
The first checks proofs and axiom lists. The second compares the actual Rust
profile and all 14 WHIR rows against the checked data in
[Direct.lean](ZkLeanVM/Extract/Direct.lean), verifies Rust proofs, and runs
[ExtractionCheck.lean](cli/ExtractionCheck.lean). That check includes
a synthetic commitment with a nonzero masking coefficient, repeated and inverse
queries, rejected headers and a long VM extension instruction. It also checks
two noisy columns. Seven matching rows in each column suffice only when the
same seven rows agree. With an empty log and a 2^26-cell memory, replay
accepts the zero execution and rejects a changed public input. The public
proof alone does not contain the private prover query log.
