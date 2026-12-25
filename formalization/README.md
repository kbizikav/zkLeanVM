# Lean 4 proofs for zkLeanVM

Formalization of zkLeanVM's terminal verifier, recursive proof chain (Node / Lift / Step), Solidity terminal verifier model, and zero knowledge of the masked Step proof in the random-permutation model.

## Main theorems

| Theorem | File | Statement |
| --- | --- | --- |
| `returned_implies_verifyTerminal` | [`Results/Solidity.lean`](Results/Solidity.lean) | If the Lean model of the Solidity verifier accepts a calldata input, then `verifyTerminal` (with concrete Keccak-256) also accepts it for the same application root, public inputs, and selected program commitment. |
| `terminal_knowledge_soundness_40`, `terminal_error` | [`Results/Terminal.lean`](Results/Terminal.lean) | Against any prover with total hash-query cost `Q` (including setup) in a random-oracle model, the probability that `tVerify` accepts without a matching valid Node execution whose claims are true and that decodes from the submitted proof (`Extracted`) is `≤ nodeError 23 17 8 Q` (`< 2^-61` at `Q = 2^40`). Holds for the Node compiled with any two Step programs (`programsOf k S`). |
| `execution_trees_40`, `execution_trees` | [`Results/Recursion.lean`](Results/Recursion.lean) | For a prover that logs its Poseidon calls, the probability of acceptance without a complete `ExecutionTree` (Node, both Lifts, and both finite trees of Steps) is `≤ nodeError 23 17 8 Q` (or `< 2^-61` at `Q = 2^40`) plus the four terms under [Poseidon assumptions](#poseidon-assumptions). |
| `pr_not_coversAll` | [`Results/Application.lean`](Results/Application.lean) | Packages the same bound as `CoversAll C acc`: a single `Ideal` execution family covering every accepted statement. |
| `Guest.specOf`, `Guest.spec` | [`Guest/NodeChain.lean`](Guest/NodeChain.lean), [`Guest/Programs.lean`](Guest/Programs.lean) | Valid executions of the compiled Node, Lift, and Step programs perform their child-proof checks, record reads, and claim reductions at the expected call sites. `Guest.spec` instantiates this for the sample Step 0 / Step 1 pair. |
| `step_proof_zk` | [`Results/ProofZk.lean`](Results/ProofZk.lean) | In the random-permutation model, the honest prover's complete Step proof (including salted Merkle trees and Fiat–Shamir) can be simulated from public data alone. The prover computes each argument input from the challenges read so far and is only assumed to be complete (`Valid`). The distinguishing advantage is at most `NE / P^8 + stepError`. |

[`Results/Axioms.lean`](Results/Axioms.lean) checks at build time that the main entry points (`returned_implies_verifyTerminal`, `terminal_knowledge_soundness_40`, `execution_trees_40`, `pr_not_coversAll`, `Guest.spec`, `step_proof_zk`) depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). [`tools/escape-scan.py`](tools/escape-scan.py) rejects `sorry`, `native_decide`, and similar kernel bypasses.

Limitations:
- The terminal theorem links the Node execution to the submitted proof and the prover's hash queries (`Extracted`), and `execution_trees` shows that execution trees exist. Neither proves that extraction is efficient.
- The four Poseidon assumptions in `execution_trees` and `pr_not_coversAll` are unproved for concrete Poseidon.
- The sample Step programs accept any 8-element statement; application-specific semantics require supplying your own `StepPrograms`.
- `step_proof_zk` covers the Lean honest-prover model (`honestProver`) and assumes completeness (`Valid`). Equivalence with the Rust prover, byte serialization, parallel proof-of-work search, and the prover's RNG are outside the proof ([`ZeroKnowledge.md`](ZeroKnowledge.md#scope-and-gaps)).

## Trusted definitions and assumptions

Internal proof modules (VM argument, LogUp, GKR, AIR, WHIR, Fiat–Shamir, bytecode proofs) do not appear in the theorem statements and are fully kernel-checked. The definitions and external steps below form the review surface.

### VM semantics

[`LeanVMStatement/`](LeanVMStatement/) depends only on Lean core and defines the execution relation used by all soundness theorems:

- [`Vm.lean`](LeanVMStatement/Vm.lean): instruction semantics and `Execution.Valid` (8 public input cells, memory of `2^k` cells with `16 ≤ k ≤ 26`, execution from PC 0 to program end).
- [`Encoding.lean`](LeanVMStatement/Encoding.lean): bytecode format and `Program.WellFormed` (Poseidon offsets `< 2^26`, extension-field op sizes `< 2^24`).
- [`Field.lean`](LeanVMStatement/Field.lean), [`Poseidon.lean`](LeanVMStatement/Poseidon.lean): KoalaBear base/extension fields and Poseidon (cross-checked against Python reference outputs).

`./check-all.sh vectors` replays Rust-produced executions and proofs against these definitions.

### Security games

- [`Guest/Node/Game.lean`](Guest/Node/Game.lean): `setup` commits to the four programs; `Prover` receives `root`, submits a proof against that `root`, and stays within total query cost `Q` including setup (each query costs `input.length + 1`). `accepted` checks verifier acceptance and claim positions; `Witness` requires a valid Node execution matching the proof's public inputs with both claims true.
- [`LeanVM/Terminal/Experiment.lean`](LeanVM/Terminal/Experiment.lean), [`LeanVM/Terminal/Final.lean`](LeanVM/Terminal/Final.lean): `kexperiment` and `tVerify`. Models Keccak-256 as a random oracle returning 32 uniform bytes per fresh input.
- [`Guest/Node/Traced.lean`](Guest/Node/Traced.lean): `TracedProver` routes Poseidon calls through `Proposal.poseidon` to log them; `public_marginal` shows that logging does not change the verifier's view.
- [`Guest/ExecutionTree.lean`](Guest/ExecutionTree.lean): `ExecutionTree`, `StepTree`, and `ExecutionTree.derived`.
- [`LeanVM/Chain/Bounds.lean`](LeanVM/Chain/Bounds.lean): `nodeError` and kernel evaluation `nodeError_40`.

### Zero knowledge

- [`LeanVMStatement/Probability.lean`](LeanVMStatement/Probability.lean), [`LeanVM/Hiding/Programming.lean`](LeanVM/Hiding/Programming.lean): `lazyPermutation` models Poseidon as a uniform bijection over `P^16` states. `realRun` runs the prover against the duplex sponge from an injective table `E₀` and an independent uniform starting capacity `capS u`, checking PoW nonces sequentially up to `P`.
- [`LeanVM/Hiding/HonestStep.lean`](LeanVM/Hiding/HonestStep.lean), [`LeanVM/ZeroKnowledge/Security.lean`](LeanVM/ZeroKnowledge/Security.lean): `StepProver` and `honestProver` define the prover model with uniform coins and leaf salts (at least 4 elements per leaf). `Valid` is the completeness assumption on non-exceptional challenge lines read by the proof (`readOf`).
- [`LeanVM/Hiding/StepZk.lean`](LeanVM/Hiding/StepZk.lean): `stepSim` defines the simulator (given only public data and `r₀`), and `stepError` bundles the sponge, salted-leaf, and algebraic error terms. See [`ZeroKnowledge.md`](ZeroKnowledge.md) for details.

### Compiled programs

Proofs target the bytecode emitted by the Rust compiler, not guest source code:

- [`tools/gen_program.py`](tools/gen_program.py) *(trusted)* copies Rust-emitted instructions into `Guest/*/Code*.lean`.
- [`tools/gen_guest.py`](tools/gen_guest.py) *(checked by Lean)* generates function-level proofs in `Guest/*/Gen*.lean`.
- Generated files are untracked and written by `./check-all.sh vectors guest`; theorems apply to the most recently generated bytecode.
- The Node embeds 24 constants from the two Step programs (their capacities and the reduction domain for their bytecode claims). `gen_program.py --holes` abstracts them into `Node.Caps`, so `Node.program k` and its proofs work for any Step pair. Concrete sample values are in `Guest/Node/Compiled.lean`; the Lift does not depend on the Step programs.
- [`Guest/NodeChain.lean`](Guest/NodeChain.lean) wires the chain (`programsOf k S`, `Verified`, `Reduced`, `Reads`, `StepPrograms`), using `trueOf` from [`LeanVM/Chain/Input.lean`](LeanVM/Chain/Input.lean). [`Guest/Programs.lean`](Guest/Programs.lean) instantiates it for the samples (`programs`).

### Parameters

- Node WHIR row: [`LeanVM/Chain/TableData.lean`](LeanVM/Chain/TableData.lean), regenerated and diffed against a Rust proof by `./check-all.sh vectors`. Selected by `vectorConfig` / `vectorProfile` in [`Guest/Node/Inputs.lean`](Guest/Node/Inputs.lean).
- Lift / Step WHIR rows: `liftLayer` and `stepLayer` in [`Guest/Parameters.lean`](Guest/Parameters.lean). In the recursion theorem these enter only through `ReaderFault`; `stepConfig` and [`stepShape`](Guest/StepZeroKnowledge.lean) are also used by `step_proof_zk`.

### Poseidon assumptions

`execution_trees` and `pr_not_coversAll` carry four extra terms over the prover's recorded Poseidon call list (details in [`Recursion.md`](Recursion.md)):

1. `ReaderFault`: a Lift or Step proof is accepted using logged calls, while no earlier commitment in the log opens to a valid execution.
2. `ReductionFault`: a claim reduction turns a false claim into a true one.
3. `CollisionFault`: two distinct records collide under Poseidon.
4. `Unlogged`: a valid Node execution exists, but for every such execution the log is missing Poseidon calls needed to check it.

The first three depend only on Poseidon; under a random permutation, their sum is bounded by `logError` (`Protocol.pr_local_fault` in [`LeanVM/Chain/FixedLog.lean`](LeanVM/Chain/FixedLog.lean)). `Unlogged` is an assumption about the prover and guest verifier: it stays small only if all Poseidon calls go through the logged interface and the in-guest verifier makes the same Poseidon calls from the same initial capacity as the standalone verifier ([`Guest.md`](Guest.md#what-spec-does-not-say)).

### Solidity verifier

`returned_implies_verifyTerminal` applies to a Lean model of the Solidity source ([`Solidity.md`](Solidity.md#trust-boundary)):

- [`tools/gen_solidity.py`](tools/gen_solidity.py), hand-written model pieces, and `solc` are trusted; deployed bytecode is not verified.
- The caller supplies the configuration, both capacities, and program commitment (`Node.selects`) matching `setup`, and checks `applicationRoot`.
- The implication is one-way (Solidity acceptance implies Lean `verifyTerminal` acceptance); soundness bounds come from [`Results/Terminal.lean`](Results/Terminal.lean) under a random oracle for Keccak-256.

## Integrating custom Step programs

To reason about an application's own pair of Step programs:

1. Compile the Node and Lift with those Step programs (only the 24 constants in `Node.Caps` change in the Node; the Lift is unchanged).
2. Provide a `StepPrograms` instance matching the style of [`Guest/Programs.lean`](Guest/Programs.lean) for the two Step programs and their compiled constants.
3. `Guest.specOf` and `Results.terminal_error` then apply directly to `programsOf k S`.
4. Use `Results.pr_not_coversAll`, with `Results.Extracted` executions as the roots, to obtain a single `CoversAll C accepted` family covering all accepted statements (needed because `Programs.Ideal` is not closed under unions).

## Directory layout

| Path | Contents |
| --- | --- |
| `Results/` | Main theorem statements (one per file) and [`Axioms.lean`](Results/Axioms.lean). |
| `LeanVMStatement/` | Core definitions: VM, field, Poseidon, verifier, permutation game. |
| `LeanVM/` | General proofs: execution/LogUp/GKR/AIR/PIOP/stacked/VM ([`ProofGuide.md`](ProofGuide.md)), `Whir/`, `Fs/`, `ZeroKnowledge/` and `Hiding/` ([`ZeroKnowledge.md`](ZeroKnowledge.md)), `Terminal/`, `Chain/`, and `Guest/` bytecode helpers. |
| `Guest/` | Proofs over compiled Node, Lift, Step0, Step1 ([`Guest.md`](Guest.md)), `NodeChain.lean`, `Programs.lean`, `ExecutionTree.lean`. |
| `Solidity/` | Lean model and acceptance proof for the Solidity verifier ([`Solidity.md`](Solidity.md)). |
| `cli/` | Replay executables for Rust test vectors and the ZK simulator check. |
| `tools/` | Code generators, parameter certificate scripts, and `escape-scan.py`. |

## Running checks

Run from `formalization/`. Requires Bash, Python 3, and the Lean toolchain in [`lean-toolchain`](lean-toolchain). `vectors` also requires Rust and Foundry; `solidity` requires Foundry. `vectors` must run before `guest`.

```sh
./check-all.sh lean
./check-all.sh lean vectors guest solidity
```

| Target | Actions |
| --- | --- |
| `lean` | Runs `escape-scan.py`, checks that `LeanVMStatement` has no external imports, and builds `LeanVMStatement` and `LeanVM`. |
| `vectors` | Dumps executions and proofs from Rust, replays them through the Lean VM, verifier, and terminal verifier, diffs `LeanVM/Chain/TableData.lean`, and runs Forge's `testLeanVector`. |
| `guest` | Generates Lean code and proofs for the four programs, builds `Guest` and `Results`, runs the axiom audit, and runs `cli/ZeroKnowledgeCheck.lean`. |
| `solidity` | Verifies pinned Solidity translation, builds `Solidity`, runs translator tests, and replays raw calldata fixtures. |
