# Lean proofs for zkLeanVM

This directory contains Lean 4 proofs about zkLeanVM's terminal verifier and the recursive
proofs beneath it. This is the part of zkLeanVM that an application built on recursive proofs
relies on.

In short, the proofs about soundness show three things:

1. If the Solidity verifier accepts a proof, the Lean version of the terminal verifier accepts
   it too.
2. If the terminal verifier accepts a proof, then, except with probability below `2^-61`,
   there is a valid execution of the Node program behind it.
3. Below that Node execution there are valid executions of the Lift and Step programs, forming
   two trees, provided that four named assumptions about the Poseidon hash hold.

A separate proof is a first step towards zero knowledge. It shows that the field elements sent
in a masked Step proof can be simulated without the witness. It does not cover hashes or
Fiat–Shamir ([details](ZeroKnowledge.md)).

## Main theorems

Each main theorem has its own file in [`Results/`](Results/). Each file holds only the
statement, a short explanation and the proof.

- **[`returned_implies_verifyTerminal`](Results/Solidity.lean).** When the Lean model of the
  Solidity verifier accepts some calldata, the Lean terminal verifier `verifyTerminal`, using
  the real Keccak-256, accepts the same proof for the same application root and public inputs.
- **[`terminal_knowledge_soundness_40`](Results/Terminal.lean).** Take any prover whose hash
  queries cost at most `2^40` in total. The probability that the terminal verifier accepts its
  proof while no valid Node execution matches the proof's public inputs and claims is below
  `2^-61`. Here the hash is a random oracle. [`terminal_error`](Results/Terminal.lean) gives
  the bound for any budget. Both hold for the Node compiled for any two Step programs
  (`programsOf k S`, see [section 3](#3-the-compiled-programs)).
- **[`execution_trees_40`](Results/Recursion.lean).** Take a prover that records every call it
  makes to Poseidon. The probability that the verifier accepts while there is no complete
  tree of executions (the Node, both Lifts and all the Steps below them) is at most `2^-61`
  plus four extra terms. These terms are the named assumptions in
  [section 5](#5-the-four-named-assumptions).
- **[`pr_not_coversAll`](Results/Application.lean).** The same bound, stated in the form an
  application needs: one family of executions that covers every statement the verifier
  accepted.
- **[`specOf`](Guest/NodeChain.lean).** Every valid execution of the compiled Node, the Lift
  and two Step programs reads its child proofs and claims in the way the recursion argument
  expects. [`Guest.spec`](Guest/Programs.lean) is this for the sample Step 0 and Step 1.
- **[`step_algebraic_zk`](Results/AlgebraicZk.lean).** For the Step reader's masked
  parameters, the field elements that the verifier sees can be simulated without the witness.
  The statistical distance between the real and simulated views is below `2^-121`. This
  assumes that the verifier's challenges are independent and uniform, and that the
  [claims passed to the opening are true](ZeroKnowledge.md#the-correctness-assumption).
- **[`step_sample_zk`](Results/ZeroKnowledge.lean).** Under the same conditions, the
  simulator can be run on [6,371,200 random bits](Guest/StepZeroKnowledge.lean), which also
  give the verifier's challenges. The distance is still below `2^-121`.

Lean checks all of these proofs. They use only Lean's three standard axioms (`propext`,
`Classical.choice` and `Quot.sound`). [`Results/Axioms.lean`](Results/Axioms.lean) checks this
on every build, and [`tools/escape-scan.py`](tools/escape-scan.py) rejects `sorry`,
`native_decide` and similar ways to skip the kernel.

### What the theorems do not cover

- They show that the execution trees exist. They do not give an efficient algorithm that finds
  them.
- They do not show that the proof as sent is zero-knowledge. The simulation leaves out Merkle
  roots and paths, Fiat–Shamir, the prover's random number generator and the recursive proofs
  around the Step.
- The sample Step programs accept any statement of eight field elements, so the trees say
  nothing specific to an application. An application gives what the chain needs of its own two
  Step programs (`StepPrograms` in [`Guest/NodeChain.lean`](Guest/NodeChain.lean)).
- The four named assumptions about Poseidon are not proved.

## What a reviewer needs to check

Lean guarantees that each theorem follows from its definitions and hypotheses. It cannot tell
whether those definitions mean what we intend. This section lists the definitions and
assumptions that the theorem statements depend on.

The sections below are about the soundness results. Everything they do not list is proved and
does not need review. This includes the VM argument, LogUp, GKR, the AIR, WHIR, Fiat–Shamir and
the proofs about the bytecode. None of them appears in a soundness theorem, so a mistake in one
of them would make a proof fail. It could not make a theorem say less than it appears to.

The two zero-knowledge theorems depend on different definitions: the real and simulated
experiments, and what the verifier sees in them. [ZeroKnowledge.md](ZeroKnowledge.md) lists them
and the Rust code that they are meant to match.

### 1. The VM semantics

[`LeanVMStatement`](LeanVMStatement/) defines what a valid execution is. Every result is about this
definition, so it is the most important part to review. It is a separate package that imports
only Lean's core library.

- [`Vm.lean`](LeanVMStatement/Vm.lean) defines the instructions and `Execution.Valid`. A valid
  execution has 8 public input cells and a memory of `2^k` cells, where `16 ≤ k ≤ 26`. It
  runs from PC 0 to the end of the program.
- [`Encoding.lean`](LeanVMStatement/Encoding.lean) defines the bytecode. `Program.WellFormed`
  requires Poseidon offsets below `2^26` and extension-field operation sizes below `2^24`.
- [`Field.lean`](LeanVMStatement/Field.lean) and [`Poseidon.lean`](LeanVMStatement/Poseidon.lean)
  define the KoalaBear field, its extension and Poseidon. Poseidon is checked against a known
  output of the Python reference implementation.
- `./check-all.sh vectors` runs these definitions on executions and proofs from the Rust
  prover. A match is good evidence that the Lean definitions agree with the Rust code, but it
  is a test, not a proof.

### 2. The security games

These files define the probability experiments that appear in the theorem statements.

- [`Guest/Node/Game.lean`](Guest/Node/Game.lean): the terminal game. `setup` computes the
  commitment to the four programs. A `Prover` receives this commitment and submits a proof. It
  must use the same commitment (`root`), and its hash queries may cost at most `Q` in total,
  including the setup (`budget`). A query costs its input length plus one. `accepted` means
  the verifier accepted and the two claims are where they should be. `Witness` means a valid
  Node execution with the proof's public inputs and with both claims true.
- [`Terminal/Experiment.lean`](LeanVM/Terminal/Experiment.lean) and
  [`Terminal/Final.lean`](LeanVM/Terminal/Final.lean): `kexperiment` and `tVerify`. The
  hash is a random oracle that returns 32 uniformly random bytes for each new input. On chain
  the hash is Keccak-256, and treating it as a random oracle is an assumption.
- [`Guest/Node/Traced.lean`](Guest/Node/Traced.lean): a `TracedProver` makes each Poseidon
  call through `Proposal.poseidon`, which records it. `public_marginal` shows that keeping this
  record does not change anything the verifier sees.
- [`Guest/ExecutionTree.lean`](Guest/ExecutionTree.lean): `ExecutionTree` and `StepTree`
  define the tree of executions that the recursion theorem promises. `ExecutionTree.derived`
  shows that such a tree gives a derivation for each Step rule.
- [`Chain/Bounds.lean`](LeanVM/Chain/Bounds.lean): the error term `nodeError`. The kernel
  computes its value at `2^40`.

### 3. The compiled programs

The proofs are about the bytecode that the Rust compiler produces, not about the source
programs, so the compiler does not need to be trusted.

- [`tools/gen_program.py`](tools/gen_program.py) copies each instruction from the Rust output
  into `Guest/*/Code*.lean`. This script is trusted, and nothing checks it.
- [`tools/gen_guest.py`](tools/gen_guest.py) writes proofs about the functions in the bytecode
  into `Guest/*/Gen*.lean`. These are not trusted, because Lean checks them.
- `./check-all.sh vectors guest` generates both kinds of file. They are not committed, so the
  theorems are about whatever bytecode was generated last.
- The Node holds 24 constants that come from the two Step programs: the capacity of each and
  the domain of the reduction of their bytecode claims. `gen_program.py --holes` makes these
  parameters (`Node.Caps`), so `Node.program k` and every proof about the Node hold for any
  two Step programs. The values compiled with the samples are in `Guest/Node/Compiled.lean`.
  The Lift does not depend on the Step programs.
- [`Guest/NodeChain.lean`](Guest/NodeChain.lean) describes how the programs fit together
  (`programsOf k S`): which calls verify a child proof (`Verified`), which reduce claims
  (`Reduced`), which read a record (`Reads`), and when a claim about a bytecode table is true
  (`trueOf`, in [`Chain/Input.lean`](LeanVM/Chain/Input.lean)). `StepPrograms` lists what it
  needs of the two Step programs. [`Guest/Programs.lean`](Guest/Programs.lean) fills it in for
  the samples (`programs`). `ExecutionTree` is stated in these terms, so they need review.

### 4. The parameters

- The Node's WHIR parameters are in [`Chain/TableData.lean`](LeanVM/Chain/TableData.lean).
  `./check-all.sh vectors` regenerates this file from a Rust proof and checks that it matches.
  `vectorConfig` and `vectorProfile` in [`Node/Inputs.lean`](Guest/Node/Inputs.lean) select
  the row.
- The Lift and Step parameters are `liftLayer` and `stepLayer` in
  [`Parameters.lean`](Guest/Parameters.lean). They affect the recursion theorem only through
  the definition of `ReaderFault`.

### 5. The four named assumptions

The recursion theorem has four extra terms. Lean does not prove that they are small for the
real Poseidon. They have names so that they can be stated and reviewed exactly. All four are
about the list of Poseidon calls that the prover records.

1. `ReaderFault`: the verifier accepted a Lift or Step proof using calls from the record, but
   no commitment made earlier in the record opens to a valid execution. Informally, the
   prover made an accepting proof without knowing an execution.
2. `ReductionFault`: a claim reduction turned a false claim into a true one.
3. `CollisionFault`: two different records have the same Poseidon hash.
4. `Unlogged`: a valid Node execution exists, but for each one the record is missing some of
   the Poseidon calls needed to check it.

The first three are about the hash function alone: each is a concrete event in a list of
Poseidon calls. If Poseidon were replaced by a truly random permutation, the three together
would have probability at most `logError`, and Lean proves this
([`Protocol.pr_local_fault`](LeanVM/Chain/FixedLog.lean)). So the assumptions are not
trivially false.

The fourth is about the prover, not the hash. It is small only if both of these hold:

- the prover really makes its Poseidon calls through the recorded interface;
- the verifier code inside the guest makes the same Poseidon calls as the standalone verifier,
  starting from the same initial capacity.

The second point is not proved here ([details](Guest.md#what-spec-does-not-say)). If it
failed, the result would be a larger `Unlogged` term.

More detail is in [Recursion.md](Recursion.md).

### 6. The Solidity verifier

`returned_implies_verifyTerminal` is about a Lean model of the Solidity source code. See
[Solidity.md](Solidity.md#trust-boundary) for the details.

- [`tools/gen_solidity.py`](tools/gen_solidity.py) translates the compiler's typed syntax tree
  into Lean, and some parts of the model are written by hand. Both are trusted, and so is the
  Solidity compiler. The deployed bytecode is not checked.
- The caller chooses the configuration, the two capacities and the program commitment
  (`Node.selects`). The commitment must be the one `setup` computes. The caller must also
  check that the application root is the expected public input.
- The theorem goes in one direction only, from Solidity acceptance to Lean acceptance. The
  probability bound comes from [`Results/Terminal.lean`](Results/Terminal.lean), which treats
  Keccak-256 as a random oracle.

## Using these results in an application

An application that reasons about what the executions compute usually needs three things
about its chain of programs `C`: `C.Spec`, `C.Ideal E rank`, and the fact that each accepted
statement has a valid Node execution in `E` with true claims.

- `C.Ideal E rank` and the last fact together are exactly `CoversAll C accepted`.
  `pr_not_coversAll` bounds the chance that this fails. The bound is the terminal error, plus
  the three faults, plus a term for missing calls (`CallsLogged`).
- An application with its own two Step programs compiles the Node and the Lift for them. Its
  Node differs from the sample one only in the 24 constants above, and its Lift is the same.
  It gives `StepPrograms` for its programs and the constants it compiled, and then `specOf`
  and `terminal_error` hold for its chain.

## Directory layout

- `Results/`: the main theorems, one per file, and the axiom check.
- `LeanVMStatement/`: the definitions of the VM, the field, Poseidon and the verifier, which are
  what the proofs are about.
- `LeanVM/`: the general proofs.
  - `Run`, `Logup/`, `Gkr`, `Air`, `Piop`, `Stacked` and `Vm/` go from the verifier's checks to
    a valid execution ([proof guide](ProofGuide.md)).
  - `Whir/` and `Fs/` cover polynomial openings and Fiat–Shamir.
  - [`ZeroKnowledge/`](LeanVM/ZeroKnowledge/) shows that the field elements of a
    masked proof can be simulated ([guide](ZeroKnowledge.md)).
  - `Terminal/` covers the terminal verifier.
  - `Chain/` covers the Node's input and the recursion.
  - `Guest/` (that is, `LeanVM/Guest/`) has general tools for reasoning about bytecode.
- `Guest/` (top level): proofs about the compiled programs ([guide](Guest.md)). `NodeChain.lean`
  describes the chain of any two Step programs, `Programs.lean` the one of the samples, and
  `ExecutionTree.lean` its trees. `Node/`, `Lift/`, `Step0/` and `Step1/` hold one
  program each. The other files specify the functions that the programs call.
- `Solidity/`: the Lean model of the Solidity verifier ([guide](Solidity.md)).
- `cli/`: programs that replay the Rust test fixtures, and a test run of the zero-knowledge
  simulator.
- `tools/`: code generators and checks.

## Running the checks

Run these from `formalization/`. You need Bash, Python 3 and the Lean version in
[`lean-toolchain`](lean-toolchain). The `vectors` target also needs Rust and Foundry, and
`solidity` needs Foundry.

```sh
./check-all.sh lean                          # LeanVMStatement and LeanVM only
./check-all.sh lean vectors guest solidity   # everything, in order
```

| Target | What it does |
| --- | --- |
| `lean` | Scans for proof escapes, checks that `LeanVMStatement` imports nothing outside itself, and builds `LeanVMStatement` and `LeanVM`. |
| `vectors` | Has the Rust prover write executions and proofs, runs them through the Lean VM, verifier and terminal verifier, compares the Node's WHIR parameters, and runs Forge's `testLeanVector`. |
| `guest` | Generates the four programs' code and proofs, builds `Guest` and `Results`, checks the axioms, and runs the zero-knowledge simulator on a synthetic input. |
| `solidity` | Checks the pinned Solidity translation, builds `Solidity`, runs the translator's tests and replays raw calldata. |

`guest` uses files that `vectors` generates, so run `vectors` first. The script runs targets
in the order you give them.
