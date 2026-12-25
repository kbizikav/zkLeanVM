# From Solidity acceptance to the Lean terminal verifier

[Proof index](README.md) · [Terminal proof system](ProofGuide.md#terminal-verifier)

[`Results.returned_implies_verifyTerminal`](Results/Solidity.lean) covers every byte array accepted by the source model of [`LeanVmGroupedTerminalVerifier.verify`](../verifier/src/leanvm/LeanVmGroupedTerminalVerifier.sol) under the selected Node parameters. The implication is one-way: it constructs an input accepted by [`verifyTerminal`](LeanVM/Terminal/Grouped.lean). Connecting a deployed contract to this source model sits behind the [trust boundary](#trust-boundary).

## Using the theorem

`Results.returned_implies_verifyTerminal` takes two premises:

1. `Node.selects data capacity lifted root` fixes the execution configuration, both capacities, and the secondary commitment. The [Node configuration](Solidity/NodeConfig.lean) has 23 variables, bytecode log 17, and log inverse rate 6. The caller supplies the expected values independently of the submitted proof.
2. [`Calldata.returned data`](Solidity/Calldata.lean) is a Boolean computed solely from the calldata bytes. It decodes the program and proof, runs the modeled operations of the four contracts, and checks that the transcript and compressed openings are fully consumed.

From the validation code and the 256-cell public memory, the theorem derives the rest of the fixed-program layout (including the 22- and 21-coordinate claims) and checks the WHIR row against [`Chain.nodeTable`](LeanVM/Chain/Table.lean). For any other supported key, [`Calldata.returned_implies_verifyTerminal`](Solidity/CalldataProof.lean) assumes the decoded program equals `k.program` and satisfies [`Key.Pinned`](Solidity/Program.lean) (checking profile, table row, schedule, and array widths). Decoding normalizes two unused final-round fields: the contract accepts only `foldingPow = 0` and `ood` equal to the last round's `ood`.

For the same key and calldata, both theorems produce a submission `b` and a terminal proof `out` such that:

- re-encoding `b` recovers all eight decoded proof fields, including the original transcript and compressed opening bytes;
- `Calldata.decode k data = some b` and `trace keccak256 k b = some out`, where the path list is computed during verification and the transcript is unchanged;
- `verifyTerminal` returns `true` under concrete [Keccak-256](LeanVM/Terminal/Keccak.lean) with `b.applicationRoot`, the public region and fixed statements derived from `b` and `k`, and `out`.

`root` in `Node.selects` commits to the fixed programs, while [`applicationRoot`](Solidity/Input.lean) comes from the submitted proof; Lean verifies that same `applicationRoot`, so the caller must check that it matches the intended public input. The theorem does not verify the returned `keccak256(abi.encode(program))` value, infer program equality from identifier equality, prove a withdrawal policy, extract witnesses, or bound soundness error. Soundness error is proved for `tVerify` under a random oracle in [`Results.Terminal`](Results/Terminal.lean).

## How the proof works

After ABI decoding, [`accepted_implies_verifyTerminal`](Solidity/ExecutionProof.lean) proves the implication for a typed submission and a pinned key, with [`trace`](Solidity/Execution.lean) constructing the proof passed to the Lean verifier.

| Step | Verified relationship |
| --- | --- |
| [ABI](Solidity/Forward.lean) | The 68-byte forwarding header relocates both tuple offsets; successful child decoding recovers the parent's fields even with reordered tails. [Codecs](Solidity/Codec.lean) preserve the little-endian transcript and the high 160 bits of packed extension elements. |
| [Claim computation](Solidity/ExecutionProof.lean) | Public memory and observation order, the [five claim slots](Solidity/ClaimInputs.lean), section order, [AIR equations](Solidity/AirProof.lean), [lookup fractions](Solidity/LookupProof.lean), and [running evaluation](Solidity/GroupedProof.lean) match the grouped verifier. The [packed matrix proof](Solidity/MdsProof.lean) covers both eight-row halves and all five coefficient lanes. |
| [WHIR](Solidity/WhirProof.lean) | The [three groups and six off-diagonal terms](Solidity/WhirAlgebra.lean), [round schedule](Solidity/WhirRounds.lean), sumchecks, [shared weights](Solidity/WeightsProof.lean), and [paired evaluations](Solidity/BaseEqProof.lean) produce the joint opening check. |
| [Compressed openings](Solidity/Opening.lean) | Each batch yields individual paths in sampled order, including duplicates. [Recording](Solidity/BatchSize.lean) cannot introduce a failure after a passing root check, and [three batches](Solidity/ThreeBatches.lean) with shared offsets can be replayed sequentially. |
| [Transcript](Solidity/TranscriptProof.lean) | Every read and draw returns the same value and updates the challenger identically to the [Lean transcript](LeanVM/Terminal/Transcript.lean). [`runK`](LeanVM/Terminal/Pure.lean) evaluates the terminal step with a deterministic hash. |
| Composition | [`Replays`](Solidity/Replay.lean) allows an arbitrary suffix after the paths consumed by a step, and [`ReplaysToEnd`](Solidity/ExecutionProof.lean) specializes to the empty suffix once the transcript and compressed openings are exhausted. |

The model is slightly permissive relative to the Solidity contracts: it omits two program checks, `Whir.validateConfig` (rejecting domain sizes with low `fold` bits set and non-canonical final-round fields above) and `validateTwoCommitmentConfig` (comparing `bytecodeLog` against the program dimensions). `verify` also bounds the four offsets in the proof head by `2^64`, as [`Calldata.offset`](Solidity/Calldata.lean) does for every offset; without that bound, `solc` allows negative offsets that the two contracts read from different byte positions.

In this revision, the [sampler](../verifier/src/transcript/KeccakChallenger.sol) caps each coefficient at `2^20` draws (matching the Lean verifier), where the final draw may succeed and each success resets the rejection counter. Earlier Solidity versions could loop past that cap; this theorem does not carry over to them via a probability argument about long rejection runs.

## Trust boundary

Both acceptance theorems begin from a source-specific executable model. Axiom audits ([general](Solidity/Axioms.lean), [Node](Results/Axioms.lean)) restrict them to `propext`, `Classical.choice`, and `Quot.sound`, and also confirm that the return flag comes from the modeled source operations rather than calling the reference terminal, grouped evaluation, WHIR, or path verifiers. The points below still require external review:

- The [front end](tools/gen_solidity.py) consumes typed Solidity and inline assembly ASTs from `solc 0.8.39` using the [deploy profile](../verifier/foundry.toml) (2,000 runs for the verifier, 5,000 for execution claims, 900 for constraints and WHIR rounds). It specializes those files, folds local assignments into value operations, and emits the `BEGIN solc` sections. The translator is trusted; [source pins](tools/solidity-sources.json) catch source drift, not translation bugs.
- The model assumes `solc` implements the Solidity ABI, calls, and memory model faithfully, that the configured helper addresses hold the expected contracts, and that EVM `keccak256` matches the Lean implementation. Hand-written models of packed arithmetic, sparse Poseidon updates, caches, memory access, scratch allocation, and compressed Merkle traversal must match the Solidity source. Sizes and offsets use natural numbers, assuming successful execution never wraps.
- The [wire proofs](Solidity/Interchange.lean) verify field recovery for both hand-written codecs on properly sized inputs. Compiled bytecode, gas usage, and specific on-chain deployments are not covered.

## Reproduction

Run from `formalization/` with Lean, Python 3.10+, and Foundry:

```sh
./check-all.sh solidity
./check-all.sh vectors solidity
```

The first command rebuilds the pinned ASTs, diffs the generated sections, builds the proofs, runs translator tests, and replays two checked-in calldata fixtures. The second also generates a Node proof in Rust and compares its public data, transcript, and reconstructed Merkle paths against the Rust JSON; when those generated files are present, both commands include the Node replay. The source model is tested to reject twelve single-bit mutations per fixture. Note that [`solidity-check`](cli/SolidityCheck.lean) infers capacities and the commitment from the fixture for comparison and cannot authenticate a caller's choice of key.

After modifying Solidity sources, inspect the affected operations, update the translator or manual model and its proofs, and review changed source pins before replacing them. Run `python3 -IB tools/gen_solidity.py` against current deploy build-info to regenerate marked sections; the check target runs with `--check` and fails on any diff.
