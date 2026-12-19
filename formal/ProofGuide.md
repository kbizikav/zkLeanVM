# From verifier checks to VM execution

[Proof index](README.md) · [Direct extraction](Extraction.md) · [Node extraction](OneLevel.md)

Two verifiers share the VM execution relation. The direct verifier uses
a permutation for the transcript and Merkle trees. The terminal verifier
uses a byte-oriented random oracle, grouped LogUp and three commitments.
They account for different queries and have separate soundness bounds.

## Statement and trust boundary

[`ZkStatement`](ZkStatement/) imports only Lean's core and its own modules.
It defines [KoalaBear and its extension](ZkStatement/Field.lean),
[Poseidon](ZkStatement/Poseidon.lean), [instructions](ZkStatement/Vm.lean),
[bytecode](ZkStatement/Encoding.lean), the [execution verifier](ZkStatement/Verifier/Execution.lean)
and the [permutation experiment](ZkStatement/Soundness.lean). The proofs use
the libraries pinned in [`lakefile.toml`](lakefile.toml). The
[axiom checks](ZkLeanVM/Axioms.lean) record dependencies of the main results.

`Program.WellFormed` bounds a Poseidon offset by `2^26` and an extension
operation's size by `2^24`, both strictly. This keeps compile-time parameters
within the encoder's domain. `Execution.Valid` requires eight public cells,
a memory of size `2^k` for `16 ≤ k ≤ 26` and a run from PC zero to the
program's ending PC. The witness supplies the initial frame pointer.

## Deterministic part of the proof

The argument starts with a candidate polynomial and the challenges read by
the verifier. It separates what the VM checks imply from how likely the
verifier is to accept a bad candidate.

1. [`Run`](ZkLeanVM/Run.lean) relates the verifier's monadic code to the
   [sumcheck](ZkLeanVM/Sumcheck.lean) and [GKR](ZkLeanVM/Gkr.lean)
   equations. The [LogUp argument](ZkLeanVM/Logup/) turns a sum of
   fractions into a balanced bus of memory, program and precompile accesses.
2. [`Air`](ZkLeanVM/Air.lean) and [`Piop`](ZkLeanVM/Piop.lean) establish
   the constraints on each row. [`Stacked`](ZkLeanVM/Stacked.lean) relates
   the opening statements to the sections of one polynomial.
   [`Range`](ZkLeanVM/Range.lean) checks selector bounds so that the
   opening weights have the intended meaning.
3. In the masked case, the verifier records forms over committed pads.
   [`finish_sound`](ZkLeanVM/Pads.lean) recovers the individual checks
   from their combination outside the exceptional batching challenges.
   [`GkrZk`](ZkLeanVM/GkrZk.lean) handles the 32 top fractions.
   [`piop_sound_stacked_zk`](ZkLeanVM/PiopZk.lean) uses the forms
   evaluated at the pads to recover the same row and bus properties.
4. [`stacked_valid`](ZkLeanVM/Vm/Link.lean) reconstructs an execution
   from the base-field witness, the balanced accesses, the row constraints,
   the program counters and the public memory prefix. The
   [VM proofs](ZkLeanVM/Vm/) include Poseidon and extension instructions.

[`verifier_valid` and `verifier_valid_zk`](ZkLeanVM/Sound.lean) combine
these steps. They still require a polynomial satisfying the opening
statements and challenges satisfying `Good` or `GoodZk`. The masked path
also needs the pad claim and the ledger's batching condition. The witness
is the execution. The pads only enter the verification argument.

### Exceptional challenges

Each exceptional set is determined by the preceding transcript and a
candidate. This allows adaptive prover messages. These are local bounds
for the masked proof before the union over candidates.

| Challenge | Maximum exceptional values | Lemma |
| --- | --- | --- |
| Sumcheck round | Summand degree, 3 in GKR and table degree plus one in AIR | `card_sumcheckBad_le` |
| GKR layer mixing, line and β | 1, 2 and 1 | `card_affineBad_le`, `card_layerLineBad_le`, `card_gkrBetaBad_le` |
| GKR top point coordinate and line | 1 and 32 | `card_bindFirstBad_le`, `card_topLineBad_le` |
| AIR line and mixing | Table degree and constraint count minus one | `card_airLineBad_le`, `card_coeffsBad_le` |
| LogUp point coordinate for one constraint | 1 | `card_drawBad_le` |
| Bus γ and tuple coordinate | Fraction count minus one | `card_busGammaBad_le`, `card_busBetaBad_le` |
| Ledger η | Check count minus one | `card_coeffsBad_le` |

## WHIR and Fiat–Shamir

[`knowledge_soundness`](ZkLeanVM/Fs/Size.lean) combines the plain,
plain-with-hiding and masked cases. Its `Assumptions` include
`WhirSound` and `ZkWhirSound`. A masked proof requires a hiding opening.

- [`whirSound`](ZkLeanVM/Whir/Open.lean) derives plain opening soundness
  from `Params`. [`roundCode_domPt`](ZkLeanVM/Whir/Base.lean) supplies the
  Reed–Solomon code result from ArkLib.
- [`zkWhirSound`](ZkLeanVM/Whir/ZkOpen.lean) uses `ZkParams` for the
  interleaved columns and mask code, with
  [`colCode_domPt`](ZkLeanVM/Whir/ColsArk.lean).
  [`holds_of_zkHoldsW`](ZkLeanVM/Fs/Zk.lean) relates the weighted checks
  to the corrected statements and the pad claim.
- [`knowledge_soundness_params`](ZkLeanVM/Whir/ZkOpen.lean) uses these
  results. Its caller provides the configuration parameters, list and
  agreement bounds, out-of-domain sample counts, challenge inequalities
  and an opening cost bound. The [direct instance](ZkLeanVM/Extract/Direct.lean)
  checks all 14 masked rows in Lean. Comparing them with Rust is a
  separate step in `./check-all.sh vectors`.

The [Fiat–Shamir proof](ZkLeanVM/Fs/) represents each verifier session as a
tree of transcript operations. The prover can query the same permutation
in either direction. [`fs_bound`](ZkLeanVM/Fs/Potential.lean) charges
each additional edge for the largest per-group error `ε` and for
permutation events. [`verifier_size`](ZkLeanVM/Fs/Size.lean) converts an
opening budget `CW` into bounds on verifier calls and accepted proof chunks.

For `N < stateCount = p^16`, [`fsBound`](ZkLeanVM/Fs/Experiment.lean)
uses the following expression. At larger budgets it returns 1.

```text
N = Q + verifierCalls CW
T = proofChunks CW
fsBound = N × (fsDelta ε N + moveDelta T N)
fsDelta ε N = ε + failF N + failI N + N / (p^16 − N)
moveDelta T N = 2 T p^8 / (p^16 − N) + failI N
```

[`failF` and `failI`](ZkLeanVM/Fs/Log.lean) bound events on fresh
forward and inverse queries. `moveDelta` accounts for changes to words
under submitted roots during verification. The group estimates correspond
to the maximum per transition in the [security accounting notes](../leanvm/SECURITY_ACCOUNTING.md).
For a first-list bound `L`, extension field size `D` and opening contribution
`κ`, the generic theorem requires each of these quantities to be at most `ε`.

| Group | Bound used in `knowledge_soundness_params` |
| --- | --- |
| LogUp γ and β | `5 L 2^30 / D` |
| GKR | `6 L (32 + 145) / D` |
| Constraint mixing | `145 L / D` |
| AIR sumcheck | `11 L / D` |
| Public input and opening | `κ + 57 L / D` |

### Witness selection

[`logExtractor`](ZkLeanVM/Fs/Experiment.lean) uses classical choice to
select a valid candidate from a root in the log. It ignores the proof.
The generic theorem therefore supplies no algorithm for finding that
candidate. [`ks_of_run`](ZkLeanVM/Fs/Experiment.lean) lets an explicit
extractor use the same probability analysis. The [direct implementation](Extraction.md)
decodes the submitted first commitment, checks agreement and replays
candidates without rewinding the prover.

## Terminal verifier

[`verifyTerminal`](ZkLeanVM/Terminal/Grouped.lean) reads a public memory
region and three commitments for the execution, fixed table and helpers.
It uses one grouped LogUp sumcheck and a joint
[WHIR opening](ZkLeanVM/Terminal/Whir.lean). The [Solidity acceptance
proof](Solidity.md) constructs the input to this verifier from the same
call, including paths for repeated queries.

1. [`grouped_sound`](ZkLeanVM/Terminal/Piop.lean) gives the section
   constraints, nonzero denominators and zero total balance outside the
   exceptional challenges. [`grouped_balanced` and `grouped_air`](ZkLeanVM/Terminal/Witness.lean)
   recover the hypotheses of `stacked_valid` from the three polynomials.
2. [`terminal_valid_for` and `terminal_valid`](ZkLeanVM/Terminal/Sound.lean)
   relate the checked equations to a program at the specified offset.
   They also recover the submitted region in that execution's memory.
3. [`batch_johnson`](ZkLeanVM/Terminal/Batch.lean) controls the combination
   of the committed words. [`opening_many_sound`](ZkLeanVM/Terminal/Opening.lean)
   and [`terminal_root_of`](ZkLeanVM/Terminal/Root.lean) bound each
   challenge group using `MParams` and the statement sizes.
4. [`terminal_sound`](ZkLeanVM/Terminal/Final.lean) lifts the result to
   a random oracle returning 32 uniform bytes on a fresh input. The
   [transcript](ZkLeanVM/Terminal/Transcript.lean) uses 240-bit digests.
   With `N = Q + QV` the error is bounded by
   `N × (ε + 4N / 256^30 + T / 256^30)`.

Here `Q` charges input length plus one per hash, including repeats.
[`terminal_size`](ZkLeanVM/Terminal/Size.lean) bounds the accepting
verifier's cost `QV` and transcript size in chunks of eight. `TInput.Small`
requires an eight-cell capacity, at most 30 fixed variables, fewer than
`2^30` statements and fewer than `2^30` values per statement. `TGood`
also admits inputs exceeding the `Mf` bound on fixed statement values.
A caller needs the stronger size bound to draw a witness conclusion.

### Fixed commitment and compiled Node

[`terminal_sound_fixed`](ZkLeanVM/Terminal/Final.lean) specializes the
conclusion to a chosen polynomial. It requires `FixedIn`, meaning the
prover's log opens its leaves under the fixed root, along with the input
and statement bounds. [`terminal_extract_fixed`](ZkLeanVM/Terminal/Final.lean)
gives a single committed execution valid for all matching programs at the
specified offset. `terminal_sound_fixed` allows a different execution for
each such program.
The [setup proof](ZkLeanVM/Chain/Commit.lean) establishes the required log
property for the Node commitment.

The [certificate checker](ZkLeanVM/Terminal/Check.lean) converts integer
inequalities into `MParams`. For the [Node table](ZkLeanVM/Chain/TableData.lean),
[`nodeEntries_ok`, `node_termOk` and `nodeEntries_cost`](ZkLeanVM/Chain/Table.lean)
check `ε = 2^-102`, a first-list bound of 937 and an opening cost bound
of 36,847,541,540. The full probability bound includes the hash charges
above. [`terminal_chain_programs`](ZkGuest/Programs.lean) applies this
argument to the [compiled programs](Guest.md). Recovering the two Lift
executions requires the additional [local analysis](OneLevel.md).
