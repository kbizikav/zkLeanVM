# zkLeanVM proofs in Lean 4

Start with the [VM execution relation](ZkStatement/Vm.lean) and the
[knowledge soundness experiment](ZkStatement/Soundness.lean). The prover
chooses the program, public input and proof. An extractor must recover a
valid execution for that submission from the prover's recorded queries.
The probability bounds below count **acceptance and extraction failure
together**, over the prover's coins and the random permutation or hash oracle.

| To check | Read | Lean entry point |
| --- | --- | --- |
| One masked execution | [Direct extraction](Extraction.md) | [`nonrecursive_knowledge_soundness`](ZkLeanVM/Extract/Reduction.lean) |
| One Node and both immediate Lift executions | [One-level extraction](OneLevel.md) | [`produceOneLevel_sound`](ZkGuest/Node/Prover.lean) and [`one_level_reduction_40`](ZkGuest/Node/Reduction.lean) |
| VM, WHIR and Fiat–Shamir arguments | [Proof guide](ProofGuide.md) | [`knowledge_soundness_params`](ZkLeanVM/Whir/ZkOpen.lean) |
| Compiled programs and reader frames | [Guest programs](Guest.md) | [`spec`](ZkGuest/Programs.lean) |
| Two trees of Step executions | [Recursive composition](Recursion.md) | [`chain_sound`](ZkLeanVM/Chain/Tree.lean) |
| Acceptance of `verify(Program, Proof)` | [Solidity source model](Solidity.md) | [`Node.returned_implies_verifyTerminal`](ZkSolidity/Node.lean) |
| Low-level verifier operations and caller state | [Optimized Yul](Evm.md) | [`ZkEvm`](ZkEvm/) |

## What the bounds say

**Single masked proof.** For the `direct` entry of
[`upstream_100_zk.json`](../prover/profiles/upstream_100_zk.json), the
prover and verifier share a random permutation. The VM instruction uses
fixed Poseidon. For `2^30 ≤ Q ≤ 2^100` forward and inverse calls, the bound
is `Pr[well-formed program and acceptance and extraction failure] < Q / 2^100`.
At `Q = 2^40` this gives `< 2^-60`. The extractor runs the prover once. The
[generic proof](ProofGuide.md) also defines a classical witness selector.
The direct result uses an executable decoder and VM replay.

**One compiled Node.** The terminal verifier uses a random oracle. A
successful [`produceOneLevel`](ZkGuest/Node/Prover.lean) return certifies
the parent and two distinct Lift executions from the same run. It stops
before the masked Step executions. The probability estimate assumes the
compiled [Lift capacity equality](OneLevel.md#statement). At `Q = q = 2^40`
the bound is `< 2^-59 + localGap`. Here `Q` charges terminal hash input
bytes plus one per call, including setup, and `q` counts explicit local
Poseidon calls.

**Why the gap matters.** A public prover can compute Poseidon outside the
recorded interface. [`localGap_without_trace`](ZkGuest/Node/Reduction.lean)
shows that the same public behavior can have an empty local log and a gap
greater than the public acceptance probability minus `2^-59`. The two
budgets alone give no small bound on the gap.

## From the terminal node to two execution trees

[Terminal soundness](ProofGuide.md#terminal-verifier) supplies a Node
witness and two true table claims except for the terminal error. Applying
the [tree theorem](Recursion.md) requires a family containing the selected
witness and evidence for its descendants. The sample Step rules accept
any eight-field statement. An application must prove its own rules.

## Terminal verifier implementation

For the selected program, a successful [Solidity source model](Solidity.md)
call implies acceptance by `verifyTerminal`. The proof uses the input's
transcript and reconstructs individual Merkle paths from the compressed
openings. It depends on the [source boundary](Solidity.md#trust-boundary).
[Optimized Yul proofs](Evm.md) establish individual function and block
specifications. The full deployed bytecode remains outside the proof.

### Stateful callers

The [caller model](Evm.md#stateful-callers) specifies storage, nested calls
and rollback. A withdrawal policy and its connection to a concrete
contract require separate proofs. The soundness results here also leave
the privacy of masking and the use of concrete hashes as ideal oracles open.

## Checking the development

Run these commands from `formal/` with Bash, Python 3 and the Lean toolchain
pinned in [`lean-toolchain`](lean-toolchain). The full suite needs Rust,
Cargo and Foundry. The `vectors` target runs Forge offline, so the configured
Solidity compiler must be available locally.

```sh
./check-all.sh lean                     # Core statement and proofs
./check-all.sh                          # Default, lean then vectors
./check-all.sh solidity                 # Source model and acceptance theorem
./check-all.sh lean vectors guest solidity evm   # All targets in dependency order
```

| Target | Checks |
| --- | --- |
| `lean` | Scans for proof escapes, checks the statement import boundary, builds `ZkStatement` and `ZkLeanVM`. |
| `vectors` | Generates Rust fixtures, compares parameters, exercises the VM and verifiers, runs direct extraction tests and Forge's `testLeanVector`. |
| `guest` | Generates Lean for Node, Lift and both Steps, builds `ZkGuest`, checks capacities and replays the Node and Lift fixtures. |
| `solidity` | Checks the pinned solc translation, builds `ZkSolidity`, runs the front-end tests and replays the raw calldata fixtures. |
| `evm` | Translates the deploy profile's optimized Yul, builds `ZkEvm` and replays the same fixtures. |

Run `vectors` before `guest` and to include the Node proof in both contract
checks. The two other calldata fixtures and generated Solidity definitions
are checked in. The [driver](check-all.sh) runs targets in argument order.
A matching fixture is an interoperability check for that input. The general
claims are the Lean theorems linked above.
