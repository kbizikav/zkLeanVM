# From Solidity acceptance to the Lean terminal verifier

[Proof index](README.md) · [Terminal proof system](ProofGuide.md#terminal-verifier)

The [Node theorem](Results/Solidity.lean) covers every byte array accepted by
the source model of [`LeanVmGroupedTerminalVerifier.verify`](../verifier/src/leanvm/LeanVmGroupedTerminalVerifier.sol)
with the selected Node parameters. The result is one-way. It constructs an
input accepted by the existing [`verifyTerminal`](LeanVM/Terminal/Grouped.lean).
The connection from a deployment to the source model has a
[trust boundary](#trust-boundary).

## Using the theorem

`Results.returned_implies_verifyTerminal` has two premises.

1. `Node.selects data capacity lifted root` fixes the execution configuration,
   the two capacities and the secondary commitment. The [Node configuration](Solidity/NodeConfig.lean)
   uses 23 variables, bytecode log 17 and log inverse rate 6. The caller
   chooses the expected values independently of the submitted proof.
2. [`Calldata.returned data`](Solidity/Calldata.lean) is a Boolean computed from
   the call bytes alone. It decodes the program and proof, runs the four
   contracts' modeled operations and checks exhaustion of the transcript
   and compressed openings.

The theorem derives the remaining fixed-program layout, including the
22- and 21-coordinate claims, from the validation code and the 256-cell
public memory. It checks the WHIR row against [`Chain.nodeTable`](LeanVM/Chain/Table.lean).
For another supported key, [`Calldata.returned_implies_verifyTerminal`](Solidity/CalldataProof.lean)
takes equality of the decoded program with `k.program` and [`Key.Pinned`](Solidity/Program.lean).
The latter checks the profile, table row, schedule and array widths.
Decoding normalizes two unused final-round fields, `ood` and `foldingPow`.
The contract accepts one value of each: `foldingPow` is zero and `ood`
equals the `ood` of the last round.

Both theorems give a submission `b` and a terminal proof `out` satisfying
all of the following for the same key and call.

- Re-encoding `b` recovers all eight decoded proof fields, including the
  original transcript and the compressed opening bytes.
- `Calldata.decode k data = some b` and `trace keccak256 k b = some out`.
  The path list is computed during the checks. The transcript is unchanged.
- `verifyTerminal` returns true with the concrete [Keccak function](LeanVM/Terminal/Keccak.lean),
  `b.applicationRoot`, the public region and fixed statements derived from
  `b` and `k`, and `out`.

The `root` in `Node.selects` commits to the fixed programs. The
[`applicationRoot`](Solidity/Input.lean) comes from the submitted proof.
Lean verifies that same application root. The caller must check that it
matches the intended public input. The theorem does not establish the
value of `keccak256(abi.encode(program))` returned to the caller or derive
equality of programs from equality of identifiers.
It does not prove a withdrawal policy, knowledge extraction, or a bound on
the probability of accepting a false claim: [`Results.Terminal`](Results/Terminal.lean)
bounds that for `tVerify`, with a random oracle in place of Keccak-256.

## How the proof works

Once the ABI has been decoded, [`accepted_implies_verifyTerminal`](Solidity/ExecutionProof.lean)
proves the implication for a typed submission and a pinned key. Its
[`trace`](Solidity/Execution.lean) computes the proof used by the Lean verifier.

| Step | Checked relationship |
| --- | --- |
| [ABI](Solidity/Forward.lean) | The 68-byte forwarding header relocates the two tuple offsets. Successful child decoding recovers the parent's fields, including with reordered tails. [Codecs](Solidity/Codec.lean) preserve the little-endian transcript and high 160 bits of packed extension elements. |
| [Claim computation](Solidity/ExecutionProof.lean) | The public memory and observation orders, [five claim slots](Solidity/ClaimInputs.lean), section order, [AIR equations](Solidity/AirProof.lean), [lookup fractions](Solidity/LookupProof.lean) and [running evaluation](Solidity/GroupedProof.lean) agree with the grouped verifier. The [packed matrix proof](Solidity/MdsProof.lean) handles the two eight-row halves and the five coefficient lanes. |
| [WHIR](Solidity/WhirProof.lean) | The [three groups and six off-diagonal terms](Solidity/WhirAlgebra.lean), [round schedule](Solidity/WhirRounds.lean), sumchecks, [shared weights](Solidity/WeightsProof.lean) and [paired evaluations](Solidity/BaseEqProof.lean) yield the joint opening check. |
| [Compressed openings](Solidity/Opening.lean) | Each batch yields individual paths in the sampled order, including duplicates. [Recording](Solidity/BatchSize.lean) cannot add a failure after a successful root check. [Three batches](Solidity/ThreeBatches.lean) with shared offsets can be replayed serially. |
| [Transcript](Solidity/TranscriptProof.lean) | Each read and draw returns the same value and updates the challenger as in the [Lean transcript](LeanVM/Terminal/Transcript.lean). [`runK`](LeanVM/Terminal/Pure.lean) evaluates the terminal step with a deterministic hash. |
| Composition | [`Replays`](Solidity/Replay.lean) permits any suffix after the paths consumed by a step. [`ReplaysToEnd`](Solidity/ExecutionProof.lean) uses the empty suffix once the transcript and compressed openings are exhausted. |

The model accepts some calls that the contracts reject. It leaves out two
checks of the program: `Whir.validateConfig` refuses a domain size with any
of its low `fold` bits set and the final-round values above, and
`validateTwoCommitmentConfig` compares `bytecodeLog` with the program
dimensions. `verify` also bounds the four offsets in the head of the proof
by `2^64`, as [`Calldata.offset`](Solidity/Calldata.lean) does for every
offset. Without that bound solc accepts a negative offset, which the two
contracts would read from different bytes.

The [sampler](../verifier/src/transcript/KeccakChallenger.sol) in this
revision caps each coefficient at `2^20` draws, as the Lean verifier does.
The last draw may succeed. A successful draw resets the rejection counter.
Earlier Solidity versions could continue sampling beyond this limit. The
theorem does not transfer to those versions by assuming long rejection
sequences are unlikely.

## Trust boundary

The proof starts at a source-specific executable model. Its axiom checks
([general](Solidity/Axioms.lean), [Node](Results/Axioms.lean)) allow only
`propext`, `Classical.choice` and `Quot.sound` for both acceptance theorems.
It also checks that the return flag reaches the source operations without
calling the reference terminal, grouped evaluation, WHIR or path verifiers.
The following interpretation of the model still needs external review.

- The [front end](tools/gen_solidity.py) uses the typed Solidity and inline
  assembly ASTs emitted by solc 0.8.39 with the [deploy profile](../verifier/foundry.toml).
  It selects the verifier at 2,000 runs, execution claims at 5,000 and
  constraints and WHIR rounds at 900. It specializes these source files,
  merges local assignments into value operations and emits the sections
  marked `BEGIN solc`. The translator is trusted. The [source pins](tools/solidity-sources.json)
  detect drift. A matching digest does not prove translation correctness.
- The model assumes the compiler implements the Solidity ABI, calls and
  memory model correctly, that the configured helper addresses contain
  the intended contracts, and that the EVM hash agrees with the Lean
  function. The manual interpretations of packed arithmetic, sparse
  Poseidon updates, caches, memory access, scratch allocation and the
  compressed Merkle walk must agree with the corresponding source.
  The model uses natural numbers for sizes and offsets where a successful
  execution is assumed to avoid wrapping.
- The [wire proofs](Solidity/Interchange.lean) check field recovery in the
  two hand-written codecs for correctly sized fields. The proof does not
  cover the compiled bytecode, gas usage or a particular deployment.

## Reproduction

Run from `formalization/` with Lean, Python 3.10 or later and Foundry.

```sh
./check-all.sh solidity
./check-all.sh vectors solidity
```

The first command rebuilds the pinned ASTs, checks the generated sections,
builds the proofs, tests the translation and replays two checked-in calldata
fixtures. The second generates a Node proof with Rust and checks its public
data, transcript and every reconstructed path against the Rust JSON. When
those files are present, both commands include the Node replay. The source
model must reject twelve single-bit mutations per fixture.
[`solidity-check`](cli/SolidityCheck.lean) infers capacities and the commitment
from a fixture for comparison. It cannot authenticate a caller's choice of key.

After a source change, inspect the affected operations and update the
translation or manual model and its proofs. Review the changed source pins
before replacing them. Run `python3 -IB tools/gen_solidity.py` with current
deploy build-info to rewrite generated sections. The check target uses
`--check` and fails on any difference.
