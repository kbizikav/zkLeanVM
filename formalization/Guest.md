# Compiled guests

[Back to the README](README.md) · [Recursion](Recursion.md)

[`specOf`](Guest/NodeChain.lean) proves `Programs.Spec` for the compiled Node and Lift programs together with any two Step programs compiled alongside them, given the properties required by `StepPrograms`. [`Guest.spec`](Guest/Programs.lean) instantiates this for the two sample Step programs. The specification holds for every valid execution of those programs. Because a guest verifies a child proof without seeing the child's execution, `Spec` only records where each proof check, record read, and claim reduction occurs; showing that a child execution exists is handled by the [recursion theorem](Recursion.md).

| Caller | Proof read | Behavior |
| --- | --- | --- |
| [Node](Guest/Node/Main.lean) | Two plain Lift proofs | Checks both Step capacities, places each Step claim into its half of the paired table, and reduces the Lift and paired Step claims. |
| [Lift](Guest/Lift/Main.lean) | One masked Step proof | Checks the inner record and reduces the Step claims. |
| [Step 0 and Step 1](Guest/Step0/Main.lean) | Up to two masked Step proofs | Walks the child frames, checks the count, invokes the rule, and reduces when the child list is nonempty. |

Both sample rules accept any eight-field statement; differing constants distinguish the two programs. Application-specific semantics come from supplying custom Step rules.

## From bytecode to call frames

`./check-all.sh vectors guest` runs Rust to export the compiled programs ([`dump_node_vector_for_lean`](../terminal/src/lean_vector.rs)). [`gen_program.py`](tools/gen_program.py) copies each program's `2^17` instructions into [chunks](LeanVM/Guest/Chunks.lean) of 256, and [`gen_guest.py`](tools/gen_guest.py) generates proofs for the specialized functions used by the result modules. The [driver](check-all.sh) derives Step 1's `Main.lean` from Step 0's. Lean verifies the generated proofs against the copied instructions, so the compiler itself is not trusted.

The Node embeds 24 constants derived from the two Step programs: each program's capacity (`HALF_CAPACITIES`) and the reduction domain for their bytecode claims (`ORIGINAL_REDUCTION_CAP`). Rust writes these values to `node_caps.json` ([`terminal_statement_node_capacities`](../leanvm/crates/rec_aggregation/src/binary_recursion.rs)). `gen_program.py --holes` checks that each constant appears exactly once in the Node, zeros it out in the instruction chunks, and defines `Node.program k` to substitute the fields of `k : Node.Caps` back in ([`withHoles`](LeanVM/Guest/Holes.lean)). Running `gen_guest.py --param` generates Node proofs parametric in `k`, so the Node's `Code*.lean` files and proofs stay unchanged for any pair of Step programs; only `Compiled.lean` holds concrete values.

- [`Guest.Sem` and `After`](LeanVM/Guest/Logic.lean) model instruction execution in write-once memory, where `After` describes a suffix of a finite run. The `main` proofs trace calls from the entry point, and `loop_of` inducts over iterations using finiteness.
- [Precompile lemmas](LeanVM/Guest/Precompile.lean) connect Poseidon and extension-field instructions to the memory cells they access. [Range checks](LeanVM/Guest/Bits.lean) exploit the fact that both a value and its complement must be valid memory addresses.
- Generated proofs rely on [Merkle path](Guest/Merkle.lean), [sumcheck](Guest/Sumcheck.lean), [WHIR](Guest/Whir.lean), and [AIR](Guest/Air.lean) specifications. For the plain verifier, [`Rec.Spec`](Guest/Recursion.lean) aggregates the postconditions of 21 segments sharing a single frame.

[`Records`](Guest/Records.lean) identifies each 136-cell record and reader output by address. [`ProofSite`](Guest/NodeChain.lean) fixes the caller, reader entry point, frame, mode, and arguments (two frames in Node, one in Lift). `Step.calls` pairs each counted child with its loop iteration.

[`ReductionSite.computed`](Guest/NodeChain.lean) specifies the state, domain, initial capacity, and count block for each reduction. Node and Lift absorb the count followed by seven zeros under domain 1. A masked Step absorbs the count followed by seven private cells under `PCR1` (1346589233) before sampling challenges; the soundness argument permits arbitrary values in those seven cells. Note that Lift reads a masked proof even though its own reduction is public.

## What `Spec` does not say

`Spec` locates every call to a child verifier (its frame, capacity, public input, and returned claim), but it does not prove two things:

- that the in-guest verifier code makes the exact same calls (including Poseidon calls) as the standalone verifier on some proof;
- that the capacity compiled into the Node or Lift matches the capacity derived from the child program.

The recursion theorem avoids assuming either. If the in-guest verifier diverged from the standalone verifier, the prover's Poseidon call log would fail to contain the verifier's run, and the discrepancy would fall into the `Unlogged` term.

Earlier proofs of the first property (assuming the second as `CapacitiesMatch`) exist at commit `e5a68fe` (`Recursion.verify_lift` and `ProofSite.step_proof`). They were removed here because the main theorems do not depend on them.
