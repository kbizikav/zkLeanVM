# EVM verifier proofs

[Proof index](README.md) · [Lean terminal verifier](ProofGuide.md#terminal-verifier) · [Stateful callers](#stateful-callers)

The proofs cover selected functions and inlined blocks of the optimized
Yul produced by the deploy profile. The [Solidity acceptance theorem](Solidity.md)
uses a source-level model of the whole call. Lifting that implication to the
entire optimized Yul program or to deployed bytecode remains open.

## Reproduce the artifacts

From `formal/` run `./check-all.sh vectors evm`. The first target writes a
Node proof and tests it with Forge. The second builds the deploy profile
in [`foundry.toml`](../verifier/foundry.toml) and translates the optimized
Yul with [`gen_yul.py`](tools/gen_yul.py). The four inputs are
`LeanVmGroupedTerminalVerifier`, `LeanVmExecutionClaims`,
`LeanVmConstraints` and `LeanVmWhirRounds`. The separate `TerminalDemo`
wrapper and its `submit` event are outside this model.

The generated `ZkEvm/Code.lean` fixes the functions that Lean checks.
Rebuild after changing the compiler, optimizer or sources. Different
profiles may produce different code even from the same Solidity.
[`evm-check`](cli/EvmCheck.lean) runs the model on the grouped and XMSS
fixtures, plus the Node calldata when present. Each case requires a 32-byte
return and reverts on the same twelve single-bit mutations as the source
check. The length check alone says nothing about the returned word's value.

## What a proof assumes

The [interpreter](ZkLeanVM/Evm/Yul.lean) models 256-bit words, byte
memory, calldata, Keccak-256 and static calls to known contracts. It
bounds execution by fuel and memory by `2^32` bytes. The arguments rely
on this model, the translation to Lean and the compiler's translation
to bytecode. They do not establish gas bounds.

[`Spec`](ZkLeanVM/Evm/Logic.lean) is a partial correctness condition.
It constrains normal results and returned data. Reverts and fuel
exhaustion have no postcondition in this specification. The expression,
block, call and loop rules follow the interpreter.
[Memory lemmas](ZkLeanVM/Evm/Memory.lean) track which bytes a write may
change. For [inlined code](ZkEvm/Inline.lean), proofs locate statements
in the generated caller. Function numbers, local order and control flow
can change with the build. [`Axioms.lean`](ZkEvm/Axioms.lean) checks the
dependencies of the main results.

## Verified components

### Arithmetic and transcript

- [Field arithmetic](ZkEvm/Field.lean) packs five coefficients into the
  high 160 bits of one word. `validW_packed` connects validation to the
  extension field. The [product proof](ZkEvm/QuinticProduct.lean) checks
  the optimized extension product. Other proofs
  cover [multiply-add](ZkEvm/MulAdd.lean), [equality weights](ZkEvm/Eq.lean)
  and the four inlined [base-field conversions](ZkEvm/FromBase.lean).
- [`Chal`](ZkEvm/Challenger.lean) and [`KRel`](ZkEvm/Transcript.lean) relate the digest, buffer
  and cursor to the Lean Keccak transcript. [Sampling](ZkEvm/Sampling.lean)
  covers rejection, batched draws, the single-coefficient fallback and
  the final cursor write. [`fun_sampleMany_spec`](ZkEvm/Array.lean) gives
  five coefficients per array element. Both implementations cap sampling at
  `2^20` draws per coefficient. [`sampler_matches_source`](ZkEvm/Solidity.lean)
  proves that all three emitted loops agree with the typed Solidity operation
  on a normal return, under the challenger memory invariant.
- [Proof reads](ZkEvm/Reader.lean) track the calldata cursor, bounds,
  padding and transcript updates. [Absorption](ZkEvm/Observe.lean)
  handles batches of eight and the final partial batch. The
  [general extension reader](ZkEvm/Extension.lean) and
  [three-element path](ZkEvm/ExtensionThree.lean) agree with `readEFs`.

### Constraints and sumcheck

- [`cons_pre`](ZkEvm/InputReady.lean) covers 81 statements before the
  constraints loop, including the calldata copy, array offsets, two
  groups of claims and challenges. [Low](ZkEvm/FractionLow.lean) and
  [high](ZkEvm/FractionHigh.lean) lookup kinds have separate width and
  height requirements. Connecting the entire five-table loop to these
  branch proofs remains open.
- [`air_exec`](ZkEvm/Execution.lean) assumes `ExecutionRows`, the specified
  local frame and the initial free-memory bound. A normal return gives
  fourteen packed entries in order, two bus columns and twelve vanishing
  constraints. The proof tracks both scratch arrays and 736 allocated bytes.
- [`Sumcheck`](ZkEvm/Sumcheck.lean) and [`SumTwelve`](ZkEvm/SumTwelve.lean)
  relate three compiled calls to `SumRun`. They cover degree two with
  and without grinding, and degree eleven with a zero initial target.
  [`Cube`](ZkEvm/Cube.lean) identifies a successful base-hypercube
  evaluation with the equality-weighted dot product.

### Statements and openings

- [`Selector`](ZkEvm/Selector.lean) requires a marked root at positive
  cache depth. A [cache miss](ZkEvm/SharedCommon.lean) requires room at
  the next slot. [`FlattenClaim`](ZkEvm/FlattenClaim.lean) recovers the
  canonical point and value from an in-bounds slice and checks padding.
- [`SortedRows.queryPath`](ZkEvm/MerkleFront.lean) gives a row and an
  accepted path for each request when checked rows with correctly encoded
  digests reduce to the expected root alone. Sorting and uniqueness
  are outside this conclusion. The [single](ZkEvm/Walk.lean) and
  [triple](ZkEvm/Walk3.lean) walks use 64- and 128-byte strides and
  30-byte siblings.
- [Powers](ZkEvm/Pow.lean), [radix arithmetic](ZkEvm/Radix.lean) and
  [leaf tables](ZkEvm/LeafTable.lean) support the folding proofs.
  [`fun_foldLeaf_base_mle`](ZkEvm/BaseLeaf.lean) gives the multilinear
  evaluation for a checked base row. [Extension rows](ZkEvm/Leaf.lean)
  use prepared weights for lengths 16 and 32.
- The [STIR](ZkEvm/Stir.lean) proofs separate [points](ZkEvm/StirPoints.lean),
  [preparation](ZkEvm/StirPrepare.lean) and [folds](ZkEvm/StirFolds.lean).
  The fold assumes the row checks, layout and prepared weights.
  [`LeafLoop`](ZkEvm/LeafLoop.lean) also covers the fallback loop.

## Stateful callers

[`runTransaction`](ZkLeanVM/Evm/Yul.lean) runs one account. A commit
returns storage accesses, logs and calls in reverse chronological order.
A revert discards the journal. Missing reads, code sizes or external
replies can stop the run with `.bad`. The environment supplies initial
state, a fixed gas word and replies to ordinary calls. Balance transfers,
gas metering and callbacks into this account are outside the model.

- [`Recorded.transaction` and `Recorded.checked`](ZkLeanVM/Evm/Journal.lean)
  establish consistency with preceding effects and recover an execution
  of a successful static call to known code on the recorded bytes.
- [`ReadOnly.checked`](ZkLeanVM/Evm/ReadOnly.lean) certifies a read-only
  prefix with an optional designated local. Scan depth limits the syntax
  and calls inspected. Loops have separate fuel.
- [`Checkpoint.transaction` and `JournalSpec`](ZkLeanVM/Evm/Checkpoint.lean)
  carry a prefix property through early returns. Separate postconditions
  cover committed journals and local results. `JournalSpec.loop` tracks
  the invariant until exit or the specified prefix.

[Stateful examples](ZkEvm/Stateful.lean) cover missing inputs, commits and
reverts. An application still needs a proof connecting its own policy
to the code and effects of its caller.
