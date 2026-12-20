# Compiled guests

[Back to the README](README.md) · [Recursion](Recursion.md)

[`ZkGuest.spec`](ZkGuest/Programs.lean) proves `Programs.Spec` for the four programs that the
Rust compiler produced. It holds for every valid execution of these programs. A guest checks a
child proof without seeing the child's execution, so `Spec` only says where each proof check,
record and claim reduction happens. Showing that the child execution exists is the job of the
[recursion theorem](Recursion.md).

| Caller | Proof read | What the caller does |
| --- | --- | --- |
| [Node](ZkGuest/Node/Main.lean) | Two plain Lift proofs | Checks the two Step capacities, puts each Step claim in its half of the paired table and reduces the Lift and paired Step claims. |
| [Lift](ZkGuest/Lift/Main.lean) | One masked Step proof | Checks the inner record and reduces the Step claims. |
| [Step 0 and Step 1](ZkGuest/Step0/Main.lean) | Up to two masked Step proofs | Follows the child frames, checks the count, calls the rule and reduces for a nonempty child list. |

The two sample rules accept any eight-field statement. Their different constants make them
separate programs. What a Step means for an application comes from the application's rule.

## From bytecode to call frames

`./check-all.sh vectors guest` has the Rust write the compiled programs
([`dump_node_vector_for_lean`](../terminal/src/lean_vector.rs)).
[`gen_program.py`](tools/gen_program.py) copies each program's `2^17` instructions in
[chunks](ZkLeanVM/Guest/Chunks.lean) of 256. [`gen_guest.py`](tools/gen_guest.py) writes proofs
of the specialized functions, for the families that the results import. The
[driver](check-all.sh) derives the second Step's `Main.lean` from the first. Lean checks the
generated proofs against the copied instructions. The compiler is not trusted.

- [`Guest.Sem` and `After`](ZkLeanVM/Guest/Logic.lean) follow instructions in write-once
  memory. `After` describes a suffix of a finite run. The proofs of `main` locate the calls
  from the entry point. `loop_of` uses finiteness to reason by iterations.
- [Precompile lemmas](ZkLeanVM/Guest/Precompile.lean) relate Poseidon and extension
  instructions to the cells they read. [Range checks](ZkLeanVM/Guest/Bits.lean) use that a
  value and its complement are both memory addresses.
- The generated proofs use [Merkle paths](ZkGuest/Merkle.lean), [sumcheck](ZkGuest/Sumcheck.lean),
  [WHIR](ZkGuest/Whir.lean) and [AIR](ZkGuest/Air.lean) specifications. For the long plain
  verifier, [`Rec.Spec`](ZkGuest/Recursion.lean) collects the postconditions of 21 segments
  sharing one frame.

[`Records`](ZkGuest/Records.lean) identifies each 136-cell record and reader output by its
address. [`ProofSite`](ZkGuest/Programs.lean) fixes the caller, the reader's entry point,
frame, mode and arguments. The Node has two such frames and a Lift one. `Step.calls` pairs
each counted child with its own iteration.

[`ReductionSite.computed`](ZkGuest/Programs.lean) identifies the state, domain, initial
capacity and count block of each reduction. Node and Lift absorb the count and seven zeros
under domain 1. A masked Step absorbs the count and seven private cells under `PCR1`
(1346589233) before sampling challenges, and the argument allows any values there. A Lift
reads a masked proof though its own reduction is public.

## What `Spec` does not say

`Spec` says where each call to a child verifier is: its frame, its capacity, its public input
and the claim it returns. It does not say two things:

- that this verifier code makes exactly the calls of the standalone verifier on some proof,
  including its Poseidon calls;
- that a capacity compiled into the Node or a Lift equals the capacity the verifier derives
  from the child program.

The recursion theorem does not need either one. If the guest's verifier code differed from the
standalone verifier, the prover's list of Poseidon calls would not contain the verifier's run,
and the difference would be counted in the `Unlogged` term.

Proofs of the first point, assuming the second as `CapacitiesMatch`, exist at commit
`e5a68fe` (`Recursion.verify_lift` and `ProofSite.step_proof`). They were removed here because
the main theorems do not use them.
