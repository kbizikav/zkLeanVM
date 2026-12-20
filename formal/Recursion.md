# Recursive composition beyond one Node

[Proof index](README.md) · [Compiled guests](Guest.md) · [One-level extraction](OneLevel.md)

The executable [one-level extractor](OneLevel.md) stops at the two Lift
executions. This page covers a different question. Given an accepted
terminal input, when do **two finite trees of valid Step executions**
exist? The proofs below separate the terminal error from the evidence
needed to follow descendants. They provide no efficient algorithm for
constructing arbitrary-depth trees from an accepted proof. The
[named-assumption bound](#named-assumptions-on-the-provers-own-log) uses
executions decoded from committed words of the prover's own log.

## What terminal evidence supplies

| Predicate | What it establishes |
| --- | --- |
| [`NodeEvidence C e st`](ZkLeanVM/Chain/Node.lean) | Execution `e` is valid on `st`, both of its table claims are true and `Chained C e st` holds. |
| [`NodeWitness`](ZkLeanVM/Chain/Node.lean) | The same execution has the claims and public region of the submitted terminal input. |
| [`Chained C e st`](ZkLeanVM/Chain/Tree.lean) | Every ideal family containing `e` yields both rule derivations. This implication can hold vacuously. |
| [`Covered C st`](ZkLeanVM/Chain/Node.lean) | A witness with `NodeEvidence` belongs to an ideal family. `derived_of_covered` gives both derivations. |
| [`ExecutionTree N b`](ZkGuest/ExecutionTree.lean) | A single terminal witness for `b` has matching Lift executions and finite Step trees, with true intermediate claims. |

An ideal family supplies child executions of strictly decreasing rank,
sound reductions and binding of the records read in that family.
[`chain_sound`](ZkLeanVM/Chain/Tree.lean) requires membership of the
execution carrying the claims. [`Chain.pr_not_derived`](ZkLeanVM/Chain/Node.lean)
charges a separate probability for evidence without coverage.

For the compiled Node, [`Node.Witness.claims_eq` and `read_region`](ZkGuest/Programs.lean)
identify the two claims and the submitted 256 cells at address 4096.
[`ExecutionTree.derived`](ZkGuest/ExecutionTree.lean) gives a derivation
for each rule. The converse needs care with these fixtures.
[`Fixture.derivable_iff`](ZkGuest/Fixture.lean) reduces both sample rules
to the length check on eight field elements. `Fixture.pr_not_derived`
therefore gives zero probability of acceptance without both derivations
using the length check alone. A concrete application needs its own rule
semantics. The VM execution and table claims still depend on
[terminal soundness](ProofGuide.md#terminal-verifier).

## Named assumptions on the prover's own log

[`Node.tree_of_log`](ZkGuest/Node/FixedTree.lean) works on the original
terminal experiment with a [`TracedProver`](ZkGuest/Node/Prover.lean).
The log is the prover's record of its calls to fixed Poseidon, newest
first. For the checked Lift and masked Step rows and the six compiled keys
it proves

```text
Pr[accepted and no ExecutionTree]
  ≤ nodeError(23, 17, 8, Q)
  + Pr[ReaderFault] + Pr[ReductionFault] + Pr[CollisionFault]
  + Pr[accepted and Unlogged].
```

At `Q = 2^40`, [`Node.tree_of_log_40`](ZkGuest/Node/FixedTree.lean)
replaces the first term by `2^-61`. The three faults are tests of the
record alone.

| Fault | The record contains |
| --- | --- |
| [`ReaderFault`](ZkLeanVM/Chain/FixedLog.lean) | An accepting Lift or Step verifier run in a suffix, while no committed word of the next shorter suffix decodes to a valid execution |
| [`ReductionFault`](ZkLeanVM/Chain/FixedLog.lean) | A reduction under one of the keys from a false input claim to a true output claim |
| [`CollisionFault`](ZkLeanVM/Chain/FixedLog.lean) | Sponge calls of two different records ending at one digest |

Their probabilities are the named assumptions about fixed Poseidon. Each
is a game on one record, and none compares the record with a random
permutation. Under a lazily sampled permutation `Good` excludes every
fault ([`Protocol.no_local_fault`](ZkLeanVM/Chain/FixedLog.lean)), so the
three cost at most `logError(q)` together
([`Protocol.pr_local_fault`](ZkLeanVM/Chain/FixedLog.lean)).

`Unlogged` holds when a Node witness exists but no witness has its calls
in the record (`LoggedCalls`). A prover can compute outside the recorded
interface, so this term is an assumption about the prover, not about
Poseidon. It is the requirement that the separate permutation experiment
below calls `Missing`, now checked against the log of the same fixed
function. The compiled capacity equality is not a premise. If a capacity
differed from the standalone verifier's, the reader's calls would not be
the verifier's and `Unlogged` would absorb the difference.

Neither depth nor acyclicity is assumed. A child is visited on a strictly
shorter suffix, which ranks the executions.
[`LoggedCalls.tree_of_safe`](ZkGuest/ExecutionTree.lean) is the
deterministic step, and `LoggedCalls.tree` for a good log follows from it.

### For an application

[`Protocol.pr_not_coversAll`](ZkLeanVM/Chain/FixedLog.lean) gives the same
bound for any programs with the bytecode truth predicate. The roots and
the log can be any functions of the outcome, and there can be several
roots. The conclusion `CoversAll C acc` supplies **one** ideal family that
contains a Node execution with both table claims true for every accepted
statement. An application that hashes what the executions read, such as
zERC20, assumes exactly this: `Programs.Ideal` for a family and a Node
execution in it for each statement the verifier took. `Ideal` is not
closed under unions, so a family for each statement would not do.

The family, `seenFrom`, holds the roots and executions decoded from
committed words of the log. With the terminal extractor's executions as
roots, collisions among what they read are found from the prover's output.
[`Protocol.ideal_of_safe`](ZkLeanVM/Chain/FixedLog.lean) is the
deterministic step. It needs no local fault and `CallsLogged`, the
abstract form of `LoggedCalls`.

## Tree existence with fixed Poseidon

[`Node.fixed_bound`](ZkGuest/Composition.lean) uses the original terminal
random-oracle experiment. For the specified Node layout, it proves

```text
Pr[accepted and no ExecutionTree]
  ≤ nodeError(N, 17, 8, Q) + Pr[accepted and Obstructed].
```

[`Obstructed`](ZkGuest/Obstruction.lean) requires a terminal witness
and an obstruction for **every** matching witness. Starting at one
witness, follow verified calls with true claims to possible valid child
executions. `tree_or_obstruction` covers four cases when no tree exists.

- A reader returns a true claim but its input has no valid child execution.
- A reduction hides a false claim at an exceptional challenge.
- Two different Step records or two different Lift records share a digest.
- A nonempty sequence of Steps returns to the same complete record.
  An infinite sequence repeats an eight-field input and yields a collision
  or a cycle.

For `N = 23` and `Q = 2^40`, [`nodeError_40`](ZkLeanVM/Chain/Bounds.lean)
puts the **terminal term alone** strictly between `2^-62` and `2^-61`.
Each hash costs its input length plus one. An [accepting challenge](ZkLeanVM/Terminal/Final.lean)
costs at least 33 units even on a cache hit. For `nodeTable 6 23`, setup
reserves 3,288,334,270 units. A proposal costing at most 1,096,223,293,506
for every possible root fits the remaining budget.

## Why an obstruction can coexist with a valid tree

[`Node.delta`](ZkGuest/Delta.lean) is the joint probability of acceptance
and obstruction. [`Fixture.delta_split`](ZkGuest/Extraction.lean) separates
two disjoint events on the same terminal coins.

```text
δ = Pr[accepted and a matching witness exists and no ExecutionTree]
  + Pr[accepted and Obstructed and an ExecutionTree exists].
```

The first term is `Fixture.extractionError`. The second can be positive
because reachability includes alternative executions even when the prover
never looked for them. Neither term is [`localGap`](OneLevel.md#statement),
which compares two experiments for one specific log extractor.

1. [`Fixture.Base.leaf`](ZkGuest/BaseRun.lean) runs the 214 instructions
   on each sample Step's zero-child path. Every record with a 21-coordinate
   point, a value, an eight-cell capacity and an eight-cell statement
   has a valid execution on its digest.
2. [`Fixture.unique_of_clear`](ZkGuest/Barrier.lean) shows that an
   unobstructed witness requires both Step records to be the only sized
   records with their digests. Different capacities require two distinct
   digests for each such public input.
3. [`Fixture.majority`](ZkGuest/Barrier.lean) shows that more than half
   of the `P^8` public inputs force every matching witness to be obstructed.
   For each such statement `s`, `point_delta_40` gives
   `δ > Pr[accepted and publicInput = s] − 2^-61`. The
   `completeness_barrier` result is conditional on high acceptance
   within budget for every statement. It establishes neither completeness
   nor an attack.

The [sample selection](ZkGuest/Selection.lean) prefers matching Lifts
and completes each Step with a valid zero-child execution. This use of
the sample rules does not generalize to arbitrary applications.

## Bounds on the original terminal experiment

A short log can display a fault. [`Calls`](ZkGuest/Calls.lean) counts
17 permutation calls for a record and at most 99 for a reduction.
The selected sample needs at most 396 calls when both required Lifts
are valid. A successful standalone verifier can be displayed in at most
[279,249 calls for a Lift or 343,179 for a Step](ZkGuest/ReaderEvidence.lean).
[`verifier_size_for`](ZkLeanVM/Fs/Size.lean) charges the actual `2^18`
bytecode chunks. Existence of a supporting log says nothing about the
work of finding it or its probability.

[`Obstruction.isolate`](ZkGuest/Fault.lean) gives a bounded fault or
a true Lift request with neither a valid execution nor an accepting
proof. [`MissingLift.impossible`](ZkGuest/ReaderEvidence.lean) rules out
the latter given the [Lift capacity equality](Guest.md#header-and-initial-state).

[`Node.delta_le`](ZkGuest/Delta.lean) and
[`Fixture.extraction_le`](ZkGuest/Extraction.lean) have the form

```text
error ≤ ideal cost(q) + drift of the selected log
                      + Pr[accepted with a witness and all witnesses missing a Lift].
```

With the Lift capacity equality, `Node.pr_unresolved` sets the last term
to zero. `Node.delta_le_bias` and `Fixture.residual_eq_drift` retain the
drift of the corresponding log. Here `q` bounds the distinct permutation
calls displayed, independently of the terminal budget `Q`.
`Trace.excess` compares the actual next edge with a fresh output for the
same prefix and input. It averages the change in potential over the
terminal coins at each index before taking the positive part, then sums.
Fixed answers and selection after the outcome can both affect this drift.

For the vector profile at `Q = 2^40`, each row assumes a suitable recording
or ledger **and** the stated bound on the residual. The final column bounds
acceptance without a tree, including the terminal cost.

| Theorem | Display limit | Required residual | Joint bound |
| --- | ---: | ---: | ---: |
| [`Node.delta_40`](ZkGuest/Delta.lean) | 2^40 | ≤ 2^-60 | < 2^-58 |
| [`Node.delta_36`](ZkGuest/Delta.lean) | 2^36 | ≤ 2^-64 | < 2^-61 |
| [`Node.delta_compact`](ZkGuest/Delta.lean) | 279,249 | ≤ 2^-63 | < 2^-61 |
| [`Fixture.tree_40`](ZkGuest/Extraction.lean) | 279,249 | ≤ 2^-63 | < 2^-61 |

The obstruction test covers all four tables at six initial states and
includes cycles. The sample selection uses six intended keys without a
cycle test. At the compact limit, each ideal cost is below `2^-81`.
[`Fixture.success_40`](ZkGuest/Barrier.lean) shows that even successful
trees can force large drift for the obstruction event.

## Selecting executions for arbitrary rules

[`Protocol.Selection.derived`](ZkLeanVM/Chain/Selection.lean) supports
arbitrary Step rules under `Programs.Spec`, the actual bytecode truth
predicate and the 21-variable Step layout. It needs a selected family
containing the Node witness and a log with no `Protocol.Breach`.

For every reader call with a true claim the selection gives either a
matching child or verifier evidence for an invalid read. The latter
would be a breach. It also records the relevant reductions and supplies
both hashes if two records with the same digest disagree. Children
can be shared. There is no depth or acyclicity premise.

[`Reduction.Key.Checked.rank_lt`](ZkLeanVM/Chain/Order.lean) ranks a
carried claim by the first occurrence of its first coordinate in the
permutation inputs. On an ordered log this rank decreases toward the
child. For forward and inverse queries together the ordering term is
`q^2 P^11 / (P^16 − q)`, below `2^-74` at `q = 2^40`.
[`Recursion.descent`](ZkGuest/Descent.lean) and
[`Protocol.order_witness`](ZkLeanVM/Chain/Window.lean) reduce a repeated
coordinate along an arbitrarily long path to a violation involving at
most three edges of a shortest supporting log.

### Comparing a log with fresh answers

[`Protocol.pr_breach_average`](ZkLeanVM/Chain/Average.lean) uses a score
consisting of the two reader potentials, the reduction key potentials
and the timing indicator, capped at one. Every breach has score one.
Choose a uniform index independently of the terminal coins. Let β be the
expected score after the actual call minus the expected score with a
fresh unused output for the same prefix and input. Positions beyond
the log contribute zero.

For logs of length at most `q < P^16`, the bound is
`Pr[breach] ≤ recursionError(q) + q × β`. The average allows cancellation
across indices. Selecting a log after seeing the outcome can make β
large. `Protocol.pr_breach_on` scales the ideal term by `Pr[active]`
when the log is empty outside `active`. If every active log exhibits a
breach and the ideal cost is at most `r < 1`, then
`Pr[active] ≤ q × β / (1 − r)`. Recording only failures leaves almost
their entire probability in the comparison term.

[`Trace.difference_zero` and `Trace.joint_zero`](ZkLeanVM/Chain/Online.lean)
give β = 0 for the full log of an adaptive forward-only game with a
lazily sampled permutation. This covers repeated calls, early stopping
and a terminal prover chosen from the log. Inverse queries can specify
an output and require the two-direction argument in `Protocol.pr_breach`.
Neither result bounds β for selected logs of fixed Poseidon calls.

[`Protocol.Breach.of_sublist`](ZkLeanVM/Chain/Window.lean) transfers a
breach to a longer log preserving chronology. In the ideal game
`Protocol.pr_sublist` allows selection after all calls without a union
bound over subsequences. The budget charges the full log.

### Conditional bounds for recorded calls

Both examples below use a terminal budget of `2^40` and a full log
of length at most `2^36`. The extra premises concern the actual record
of calls. The existence of short evidence does not ensure it occurs in
that record.

- [`Node.delta_recorded`](ZkGuest/Delta.lean) assumes `β ≤ 2^-101` and
  probability at most `2^-65` of an unresolved Lift or failure to find
  the selected evidence in order. With the Lift capacity equality only
  the ordering condition remains. The probability of acceptance without
  a tree is then below `2^-61`.
- [`Protocol.pr_selection_36`](ZkLeanVM/Chain/SelectionBound.lean) assumes
  the terminal error bound, reader errors at most `2^-100`, up to 24 keys
  and residual at most `2^-64`. This residual covers the drift plus
  acceptance with a witness but no selection on the log. The probability
  of acceptance without both derivations is then below `2^-61`.

## Separate permutation experiment

In [`Protocol.pr_not_derived`](ZkLeanVM/Chain/Probability.lean) a
random-permutation game produces a log first. The terminal prover can
depend on the entire outcome, including the log. For a fixed protocol
and at most `q` calls in either direction the result is

```text
Pr[accepted and at least one derivation fails]
  ≤ terminalError + logError(q) + Pr[accepted and Missing]
logError(q) = q × (fsDelta(εlift, q) + fsDelta(εstep, q)
                   + numberOfKeys × fsDelta(3 / |EF|, q)).
```

`Missing` requires a good log and evidence but no matching replay of
the required calls. Replay supplies `Programs.Spec` for the relations
restricted by `Protocol.observed`. This permits selecting the calls and
domains actually needed for each witness.

- [Layer extraction](ZkLeanVM/Chain/Layer.lean) uses a strictly earlier
  log for each child. [Composition](ZkLeanVM/Chain/Composition.lean)
  ranks executions by the shortest log on which they are visited.
- [Binding](ZkLeanVM/Chain/Binding.lean) gives injectivity on logged
  records. [Log transport](ZkLeanVM/Chain/Log.lean) handles capacity
  changes and inverse queries.
- [Reduction](ZkLeanVM/Chain/Reduction.lean) and
  [transcript checks](ZkLeanVM/Chain/Transcript.lean) handle batches of
  at most four claims. Reversing the summand aligns the challenges with
  the guest. The last product check also works at zero weight.
  [`ClaimReduction`](ZkGuest/ClaimReduction.lean) identifies the input
  count, capacity update, padded claims, dot products and output point.
- [`reduction_bad`](ZkGuest/Programs.lean) identifies the exceptional
  draws on fixed memory. Reducing a false input to a true output requires
  a batching challenge among at most three roots or a sumcheck challenge
  among at most two roots for that round. A probability estimate needs
  the distribution of these draws.

For the compiled programs, [`LoggedCalls.tree`](ZkGuest/ExecutionTree.lean)
gives an `ExecutionTree` on a good log. Six reduction keys suffice.
The Node uses the Lift and pair keys. Each Step program uses its
inherited capacity in two domains, public in a Lift and private in a
Step. `LoggedCalls` still needs matching transcripts and commitments
at each visited prefix, 17 logged calls per record, and the seed and
sumcheck calls of each reduction. A return from a reader alone gives
no such correspondence.

### Why replay of fixed guest hashes remains a premise

A replay needs a logged leaf matching the fixed digest of its record.
[`Fixed`](ZkLeanVM/Chain/Fixed.lean) bounds such a match even when the
record is chosen after the log. [`Protocol.fixed_replay_40`](ZkLeanVM/Chain/Bounds.lean)
gives `Pr[Replayed] < 2^-163` at `2^40` permutation calls.

`Protocol.missing_40` gives
`Pr[accepted and Missing] > Pr[accepted] − 2^-58` when the terminal
error is at most `nodeError 23 17 8 (2^40)`, permutation calls are
bounded by `2^40`, layer errors by `2^-100` and `2^-99` respectively
and there are at most 24 fixed keys.

For the six compiled keys, [`Node.recursion_bounds`](ZkGuest/Composition.lean)
uses `Recursion.Missing` on witnesses for the submitted input.
The [checked configurations](ZkGuest/Parameters.lean) select the
24-variable Lift and 25-variable masked Step rows. Each has
`ε = 2^-100` before charging queries. [`Node.checked_replay_40`](ZkGuest/Composition.lean)
gives both inequalities on the joint experiment.

```text
Pr[Linked] < 2^-163
Pr[accepted and both sample statements derivable and Missing]
  > Pr[accepted] − 5 / 2^61
```

These inequalities explain why the missing-replay term matters.
They give no lower bound on the probability of a false statement or
of `Obstructed`.
