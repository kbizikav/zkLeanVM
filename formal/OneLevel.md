# One compiled Node and its two Lift executions

[one_level_knowledge_soundness](ZkGuest/Node/Knowledge.lean) relates a public
acceptance to the output of the extractor. [one_level_reduction_40](ZkGuest/Node/Reduction.lean)
bounds failures in the same run. Both apply to the example programs compiled
by Rust and checked by `./check-all.sh guest`.
Both child proofs use the **plain Lift** profile. Extraction stops at these
two Lift executions. The masked Step proofs inside the Lifts are outside this result.

## Statement

The terminal hash is a random oracle. The Poseidon VM instruction runs
`ZkStatement.Poseidon.permute`, the fixed implementation. The two budgets in
[TracedProver](ZkGuest/Node/Prover.lean) count different work.

* `Q` charges the setup and proposal one plus the input length per terminal
  hash, including repeats. The setup charge is 3,288,334,270. A submission
  must use the fixed root supplied by setup and satisfy `TInput.Small`.
* `q` bounds the explicit local Poseidon calls on each path. They may depend
  on all previous answers and coins. The extractor cannot observe a value
  computed outside that interface or hard-coded into the prover.

Acceptance requires the terminal verifier to accept and the submission to
have the specified node layout (`NodeInput`) for 23 variables, bytecode log
17 and the compiled Lift capacity. [readClaims](ZkGuest/Node/Game.lean) recovers
the paired Step and Lift claims from the two fixed statements. `readClaims_iff`
proves exact agreement with `NodeInput`. The extractor checks the eight-cell
input and this layout before constructing the hash index. The public region
then contains exactly 256 cells starting at 4096 (`public_region`).

The remaining capacity premise is
`Reader.capacityFor Reader.liftProfile Lift.program = some Node.liftCap`.
The guest check evaluates this equality. The theorem takes it as a hypothesis.

For every predicate S on the submission, the bound is

```text
Pr[accepted and S] ≤ Pr[returned a sound triple and S] + nodeError + localError.
```

[one_level_failure](ZkGuest/Node/Knowledge.lean) bounds the joint event of
acceptance and an empty result from the same run by the same sum. The
prover need not build an execution tree.

## The point where a local log becomes necessary

[Parent verification](ZkGuest/Node/Reduction.lean) also applies to an ordinary
terminal prover with **no** local trace interface. In `parent_verifies_both`
the probability of acceptance without recovering a valid parent, the two
accepted Lift proofs in that parent and all six true claims is at most
`nodeError` plus the success probability of the two-batch reduction test.
This bound has no term for extracting the two Lift executions or comparing
their record hashes. Recovering a Lift **execution** from its proof is
the additional step that uses the prover's local calls.

With an empty local log the extractor can stop before constructing the
terminal index. [failure_without_local_calls](ZkGuest/Node/Knowledge.lean)
proves that at q = 0 the joint failure probability equals the public
acceptance probability. This limitation of the log extractor applies even
when the proof is valid.

[public_prover_without_trace](ZkGuest/Node/Reduction.lean) extends the
observation to **every** budget q. For each terminal prover P there is a
traced prover B with exactly the same public computation. Its observation
adds an empty local log on every branch. The joint failure probability
for B equals the acceptance probability for P.

## What the extractor returns

[produceOneLevel](ZkGuest/Node/Prover.lean) runs the prover once. Erasing
the extra result gives back the original adaptive terminal query tree and
the original submission on every branch (`produceOneLevel_straight_line`).
The algorithm uses neither a second execution of the prover nor the public
verifier's extra queries.

1. [Terminal extraction](ZkLeanVM/Extract/Terminal.lean) indexes the recorded
   hash inputs by their encoded digests, reconstructs the first word and
   decodes it. The selected execution runs the compiled Node and matches
   the submitted 256 public cells at address 4096. These cells fix both
   reduced claims, even when another execution would also pass.
2. The two reader frames of **that execution** determine the two public
   inputs and first commitments. [Reader.liftProof](ZkGuest/ReaderFinish.lean)
   reads 9,264 cells and the 624-cell WHIR segment from the respective
   memory cursors. It recovers all 93 Merkle openings in query order,
   including repeated queries. Each opening uses the leaf and sibling
   offsets checked against the compiled program. Under the capacity
   equality and the corresponding bytecode claim, `Recursion.verify_lift`
   proves acceptance of that exact proof by the standalone verifier.
3. [extractOneLevel](ZkGuest/Node/Extract.lean) uses the first 16 cells
   from each frame, decodes both first words from a shared Poseidon log,
   replays both Lift programs and compares both records in full. On every
   return, even for a rejected submission, `extractOneLevel_valid` proves
   the three executions and record matches. `extractOneLevel_source` ties
   each returned execution to a sufficiently agreeing table from its own
   first commitment, with the same missing-row defaults as the verifier model.
4. [checkClaims](ZkGuest/Node/Output.lean) checks the exact Node input,
   evaluates the two public and four child bytecode claims, and runs
   both standalone Lift verifiers with the fixed permutation. It uses no
   terminal query and cannot change the log used for extraction.

[produceOneLevel_sound](ZkGuest/Node/Prover.lean) proves that **every**
nonempty output satisfies [OneLevel.Sound](ZkGuest/Node/Output.lean) and
comes from the recorded calls of that run. This implication needs no
acceptance, capacity equality or probability assumption. The two Lift
proofs can be reconstructed from the returned parent alone.
`OneLevel.Valid.endpoints` identifies the public statement on each side
and the Step capacity for that side, both at the Lift's leaf and at its
inner record. Since the capacities differ, `OneLevel.Valid.distinct`
rules out returning the same execution twice. This gives no uniqueness
of the execution for a given side. The conclusion uses the actual
executions and true claims directly, without any hypothesis on an
ideal family of descendants.

## Evidence in the recorded prefix

A failed lookup or a leaf of the wrong width contributes a zero row.
Both compiled programs require a field unit at address 32. Thus the
recovered table cannot be identically zero, even for zero public input.
[committed_coverage](ZkLeanVM/Extract/Coverage.lean) bounds how much of the
required agreement can come from zero rows. A nonzero column of degree
below k vanishes at most k − 1 times on the verifier's distinct points.

[OneLevel.FromLogs.coverage](ZkGuest/Node/Extract.lean) gives these
minimum numbers of nonzero rows at the three submitted roots.

| Execution | Row positions | Required agreement | k | Nonzero rows |
| --- | ---: | ---: | ---: | ---: |
| Node | 16,777,216 | 2,106,477 | 262,144 | ≥ 1,844,334 |
| Each Lift | 8,388,608 | 2,164,082 | 524,288 | ≥ 1,639,795 |

Different positions can share a path. These numbers count positions,
so they give no lower bound of that size on the number of distinct calls.
[decodeParent_eq and decodeLift_eq](ZkGuest/Node/Coverage.lean) justify
returning immediately when the corresponding first root is absent. This
skips interpolation and preserves the exact result on arbitrary logs.

[recover_one_level](ZkGuest/Node/Recovery.lean) also gives a deterministic
test for recovering a **specific** triple. Compare the first words obtained
from the log with encodings of the three execution tables. Use the two reader
frames of the proposed parent for the child commitments. With the correct
headers, these agreement counts suffice.

| Execution | Matching rows required | Maximum differing rows |
| --- | ---: | ---: |
| Node | 14,932,883 | 1,844,333 |
| Each Lift | 6,748,814 | 1,639,794 |

Each threshold forces at least k rows of overlap with every decoded candidate.
Thus every output equals that triple, and the triple is returned exactly when
it satisfies `OneLevel.Sound`. This stronger agreement is independent of the
hypotheses used for the probabilistic bound.

## Fixed Poseidon

`localError` measures a separate experiment. It selects the parent using
the proposal's log, before running the terminal verifier. It counts only
a selected terminal witness with one of these events.

* The Lift or paired Step reduction has a false child claim.
* A Lift verifier accepts the transcript from its frame but the log decoder
  returns no execution.
* A returned Lift has the expected record hash and a different record.

### Three tests on fixed Poseidon

[one_level_fixed](ZkGuest/Node/Reduction.lean) bounds `oneLevelError` by

```text
nodeError + reductionError + collisionError + liftError
```

Each of the last three terms is a success probability for a concrete test.
The algorithms submit two batches of bytecode claims and reduction proofs,
a pair of distinct 136-cell messages with equal hashes, or **one** Lift
proof with its original query log. In the last game the standalone
verifier must accept while the log decoder fails. When both proofs verify
and a child is missing, `submitLift` selects the left proof if its decoder
fails and the right proof otherwise. This incurs no factor of two.
None of these reductions gets the terminal verdict, makes extra terminal
queries or assumes the extraction of another Node. The tests require
separate bounds. In particular, an assumption about one Lift must account
for how a prover obtains earlier proofs and which of their calls are visible.

### Comparing the same three checks with one random permutation

[one_level_reduction](ZkGuest/Node/Reduction.lean) offers a second bound
for the same extractor. For `Q = q = 2^40`, Lean proves

```text
δ = 2^-59 + localGap
Pr[accepted and extractor returned none] < δ
Pr[accepted and S] < Pr[returned a sound triple and S] + δ
```

For any two budgets `Q, q ≤ 2^100`, [one_level_budget](ZkGuest/Node/Reduction.lean)
also proves the following upper bound on `oneLevelError`.

```text
(1 + 2^-32) × ((Q + 97,748,862,547) / 2^102 + (q + 558,678) / 2^100) + localGap
```

The first overhead is the terminal verifier's byte charge. The second
allows the local checks, including repeated calls. Q already includes setup.
The two budgets have different units and can be chosen independently.

The numerical part at `Q = q = 2^40` is bounded using two estimates.

| Event | Model | Bound |
| --- | --- | ---: |
| [Accepted Node without a selected parent witness](ZkGuest/Node/Sound.lean) | Terminal random oracle | < 2^-61 |
| [Any of the three local checks detects a failure](ZkGuest/Node/Joint.lean) | One random permutation | < 1.001 × 2^-60 |

In [joint_soundness](ZkGuest/Node/Joint.lean), the prover can make adaptive
queries in both directions. All inputs to the checks may be selected from
its output and its log. Each check uses the same permutation, including
the entries revealed by earlier checks.

1. The [batch test](ZkGuest/Node/Batch.lean) recomputes the challenges for
   the two reductions from the claims and 21 or 22 coefficient triples.
   It spends at most 146 calls. Its error at this budget is below `2^-112`.
2. The [collision test](ZkGuest/Node/Collision.lean) hashes two distinct
   136-cell messages with 34 more calls. The reduction picks the first
   unequal pair of records before hashing them. A collision is already
   included in the permutation failure term. In isolation, the ideal bound
   on this test is below `2^-163` (`record_collision_bound` and `collision_error_40`).
3. The [reader test](ZkGuest/Node/Readers.lean) checks both Lift proofs and
   reports failure if both verify but a decoder finds no execution. The
   accepting verifiers spend at most 558,498 more calls, including repeats.
   Both decoders only use the prover's prefix. The bound accounts for all
   558,678 additional calls that could change a first commitment after submission.

[Simulation](ZkGuest/Node/Simulation.lean) uses the same setup, proposal,
and terminal hash table in the two experiments. It enforces Q even on
branches reached only after switching the permutation. For fixed answers,
`fixed_outputs_eq` proves equality with the selected parent and local log
in the original run. Neither experiment has access to the terminal verdict.

`localGap` is the positive part of the fixed success probability of this
combined test minus the ideal one. The switch covers the explicit local
calls and the three public checks. The VM still runs fixed Poseidon.
**There is no proved small bound on this gap for fixed Poseidon.** A prover
can evaluate the public implementation outside the recorded interface.
Ordinary collision resistance addresses only the record collision.
The ideal bound alone gives no security level for a deployed Node.

At Q = q = 2^40, [localGap_without_trace](ZkGuest/Node/Reduction.lean)
gives a lower bound for the B above under the same Lift capacity equality.

```text
localGap B > Pr[P is accepted] − 2^-59
```

Thus a blanket small-gap hypothesis for all traced provers would also bound
ordinary public acceptance by a tiny probability. This concerns what this
extractor can observe. It says nothing about the validity of an execution
behind a proof generated elsewhere.

### Alternative bound on the fixed log

[local_bound](ZkGuest/Node/Knowledge.lean) relates the remaining term to one
reader family and two reduction keys. It charges 558,765 auxiliary calls
on top of q, including a shared marker for both roots. These calls are
only used in the analysis. [supportingLog](ZkGuest/Node/Sound.lean)
computes the calls for the two reductions, the standalone verifiers and
the record hashes. It retains the earliest occurrence of each edge.
`supporting_log` establishes the size and coverage for every valid
parent execution. `auditTrace` uses no terminal verdict or chosen witness.
The extractor uses only the prover's log, without those extra calls.
The comparison `fixedExcess` sums the positive differences in expected
soundness potential between the selected trace and replacing one answer
by a fresh answer at that position. This accounts for selection and
correlation. For `Q = q = 2^40`, `one_level_40` gives

```text
Pr[accepted and extraction failed] < 2^-59 + fixedExcess.
```

[ideal_reader_extraction](ZkGuest/Node/Knowledge.lean) separately bounds
failures supported by an adaptive random-permutation log. An independent
permutation need not reproduce a fixed VM execution. See also
[`fixed_replay_40`](ZkLeanVM/Chain/Bounds.lean).

## Work and checks

[index_bounds](ZkGuest/Node/Cost.lean) charges the full recorded hash log
including repeats. Its byte cost and the number of digest keys are each
at most Q. The two Lift decoders share at most 3q Poseidon index entries.
After one root lookup per commitment, [lookup_budget](ZkGuest/Node/Cost.lean)
charges at most 25 lookups per Node row and 27 per Lift row.
The terminal reader checks the expected
leaf size before converting bytes to field elements. This preserves the
entire candidate list, including on malformed logs (`terminalCandidates_eq`).

[DecoderBounds](ZkGuest/Node/Cost.lean) counts rejected joins and unsuccessful
searches. Each first oracle has 32 columns. With N rows for the corresponding
oracle, the bounds are

| Quantity | Node | Each Lift |
| --- | ---: | ---: |
| Rows N | 2^24 | 2^23 |
| Candidate executions | 789 | 48 |
| Agreement tests during list decoding | 19,323,399 | 72,960 |
| Interpolation matrix width | 796 | 50 |
| Coefficients per matrix entry | 112 N | 16 N |
| Root search visits per column | 795 N | 49 N |

Every candidate has at most `2^26` memory cells and `2^26 - 1` steps.
[replay_budget](ZkGuest/Node/Cost.lean) checks the compiled bytecode and
charges at most 512 extension terms per instruction. The three full pools
contain at most 885 candidates, hence at most `885 × 513 × (2^26 - 1)`
instruction fetches and extension terms combined. The output checks are charged separately.
[claim_checks_budget](ZkGuest/Node/Cost.lean) bounds the six evaluations
by 14,680,058 pair interpolations in total.
For any replayed parent, [proof_checks_budget](ZkGuest/Node/Cost.lean)
uses the Lift capacity equality to prove that the bytecode checks either
stop the algorithm before any standalone verification or both proofs
verify with at most 558,498 Poseidon calls **including repeats**.
[verifier_path_size](ZkLeanVM/Fs/Size.lean) applies to both the random
permutation table and the full sequence of verifier calls recorded before
deduplication. These counts do not predict wall time or peak RAM.

From `formal/`, run `./check-all.sh lean vectors guest`. The vectors establish
interoperability on examples. The Rust test writes the synthetic Node memory
and both raw Lift proofs to `guest.json` under the ignored vector directory.
[GuestExtractionCheck](cli/GuestExtractionCheck.lean) replays the parent,
compares both recovered transcripts and all openings against Rust and runs
the standalone verifiers. It checks both reductions, the 180 calls before the reader test and a
changed coefficient in each reduction. It rejects a missing statement value, reversed statements,
a changed statement mode, program prefix, region address or Lift evaluation.
It also exercises repeated calls, the hash budget, all five batches of paths, swapped records and empty transcripts.
The same valid proofs are tested with an empty log. Both decoders return
nothing and the joint test detects the missing executions.
This regression starts from the parent memory. Public proofs alone do
not contain the query logs required to extract the three executions.
