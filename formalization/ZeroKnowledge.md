# What the zero-knowledge proof covers

A Step proof is masked so that it does not reveal the witness. The Lean proof shows this for
the field elements in the proof: a simulator that never sees the witness produces almost the
same distribution. [`Results.step_algebraic_zk`](Results/AlgebraicZk.lean) bounds the
statistical distance by `2^-121`, for the Step reader's [dimensions](Guest/Reader.lean) and
[WHIR parameters](Guest/Parameters.lean).

The result does not cover hashes, Merkle paths or Fiat–Shamir, so it is not a proof that the
Rust proof is zero-knowledge, and `2^-121` is not a security level for a deployed system.
[What is left out](#what-is-left-out) gives the full list.

## The two experiments

The definitions to review are `Public`, `Prover`, `Valid`, `real` and `simulator` in
[Security](LeanVM/ZeroKnowledge/Security.lean).

The program, public input, memory and table sizes and the opening configuration are public
and fixed. The verifier's challenges do not depend on the prover's masks. The theorem averages
over the challenges that matter for the bound, called the *tape*:

- the point at which all pads are evaluated (three extension elements);
- one challenge for each masked line;
- all out-of-domain (OOD) points.

The other challenges and the query positions can have any fixed values, and positions may
repeat.

**The real experiment** (`real`) runs the masked prover. Its private data give the unmasked
execution values and sumcheck polynomials, and a table that contains the sampled pad cells.
These data may depend on the tape. The unmasked values do not depend on the pads, except that
each line polynomial may depend on that line's random direction. The execution messages
determine the claims to open, and the [honest opening](LeanVM/ZeroKnowledge/Honest.lean) uses
the same table throughout.

**The simulator** (`simulator`) receives the public data, the tape and its own random coins. It
has no argument for the witness, the table or the pads. It generates the execution messages,
computes the claims to open from them exactly as the verifier does, and generates an opening
that is consistent with those claims.

**The test** tries to tell the two apart. It sees the tape, all execution messages and the whole
[opening](LeanVM/ZeroKnowledge/Disclosure.lean) together: opened rows, OOD answers, sumcheck
messages, the blind claim, the final coefficients, the mask polynomials and the blinding rows.
If the verifier rejects the execution messages, both experiments return those messages and no
opening. The bound holds for every function into the rationals between 0 and 1, whatever it
costs to compute.

### The correctness assumption

The theorem assumes `Valid` for every tape outside the small exceptional set. It says that
whenever the verifier accepts the execution messages and reaches the opening:

- the table has the configured size, and the claims have matching dimensions (`PadClaim.fits`);
- the claims are true for the table after the pad corrections, and the pads satisfy the
  verifier's linear equation ([`ZkHoldsW`](LeanVM/Fs/Zk.lean)).

These conditions involve no probability. [Start](LeanVM/ZeroKnowledge/Start.lean) and
[Correctness](LeanVM/ZeroKnowledge/Correctness.lean) derive everything else about the honest
opening from them. The generic theorem also needs a positive execution height, positive fold
lengths and a consistent folding schedule.
[StepZeroKnowledge](Guest/StepZeroKnowledge.lean) checks these for the Step.

Lean does not prove that every Rust execution satisfies `Valid`, or that an execution
succeeds. The theorem also does not cover a prover that sees the challenges, discards some
attempts and retries.

`Valid` allows any table. For the layout that the prover uses, take
`Prover.table := Piop.stack data unused`, where `data` ends where the pads start and `unused`
fills the rest. [`Piop.stack_pad`](LeanVM/ZeroKnowledge/Cells.lean) proves that the verifier's
weighted sum over this table gives the pad used at each index.

## Why the simulation works

1. **Pads are uniform.** A pad is the evaluation of eight random base-field cells at the common
   point. [PadRank](LeanVM/ZeroKnowledge/PadRank.lean) proves that it is a uniform extension
   element unless the point is exceptional. The proof takes a four-dimensional space that
   contains 1. Multiplying it by an element outside the base field must enlarge it, because the
   extension has prime degree five. Different pads use different cells, so they are independent.
2. **Execution messages are uniform.** [Messages](LeanVM/ZeroKnowledge/Messages.lean) and
   [Piop](LeanVM/ZeroKnowledge/Piop.lean) show this for the sealed values, lines and masked
   sumchecks together. The prover does not send the constant coefficients.
   [Ledger](LeanVM/ZeroKnowledge/Ledger.lean) recomputes them and runs
   [`zkArgumentP`](LeanVM/Fs/CodeZk.lean), the verifier from the soundness proof, on the
   messages. It uses independent challenges instead of hashing.
3. **Opened rows look like rows of a blinded zero message.**
   [Rows](LeanVM/ZeroKnowledge/Rows.lean) proves this by interpolation on the distinct query
   points, so repeated queries are allowed. [Whir](LeanVM/ZeroKnowledge/Whir.lean) applies it to
   each part of the opening, starting from the last. The order matters because a code switch
   reuses the randomness of the previous oracle.
4. **The final reveal hides the secret.** The prover reveals `blind + gamma * secret`, which is
   uniform. The simulator in [Base](LeanVM/ZeroKnowledge/Base.lean) samples this sum first. It
   then computes the blind claim and blind rows by subtracting `gamma` times the public target
   and the opened rows. The last sumcheck uses only the revealed table and public weights.

For any tape outside the exceptional set, the two distributions are equal.
[Error](LeanVM/ZeroKnowledge/Error.lean) bounds the probability of the exceptional set: a bad
common point, or a line challenge or OOD point equal to zero. The base field has
`P = 2130706433` elements and the extension has `P^5`. The Step has 19 GKR layers, which give 21
line challenges, and four OOD points. The bound is

```
(3 + (1 + 1/P)^2) / P^4 + (21 + 4) / P^5  ≈ 1.94073 × 10^-37.
```

## The cost of the simulator

[`sample`](LeanVM/ZeroKnowledge/Sampler.lean) computes the tape and the view from a fixed number
of random bits. For the Step, the tape takes 140 base-field elements and the simulator 36,060.
[Tape](LeanVM/ZeroKnowledge/Tape.lean) proves that each element is used exactly once.
[Bits](LeanVM/ZeroKnowledge/Bits.lean) makes each element from a 176-bit word reduced modulo `P`,
so the input has 6,371,200 bits. The reduction adds a bias of at most `P / 2^176` per word.
[`Results.step_sample_zk`](Results/ZeroKnowledge.lean) includes this bias, and the total is still
below `2^-121`.

Lean proves the distribution and the number of random bits. It does not prove a running time. The
following estimate, in field operations, comes from reading the code:

- Checking the execution messages includes one multilinear evaluation that is linear in the
  length of the public bytecode. The other loops follow the public schedule. The private table
  of `2^25` elements is never built.
- A column with `q` queries takes `O(q² + q log(1 + offset))` operations. The
  [compiled code](LeanVM/ZeroKnowledge/Rows.lean) uses Horner's rule and binary powering. The
  first oracle has 64 columns with 160 queries each.
- With `r` final variables, the blind claim is a sum over `2^r` points, and the final
  [sumcheck](LeanVM/ZeroKnowledge/Plain.lean) evaluates its summand at `3(2^r - 1)` points. Each
  evaluation reads the final table and the public weights. For the Step `r = 3`, which gives 8
  and 21 points.

So the work is polynomial in the size of the public data and the messages.
[Honest-verifier zero knowledge](https://cseweb.ucsd.edu/classes/fa02/cse208/lec3.html) requires
a polynomial-time simulator. For a family of growing instances, the schedule, including the
column counts and the final table, would also need polynomial size.

## What is left out

The messages are meant to match these parts of the Rust prover. This has not been checked
against the compiled code.

- [Pad allocation and evaluation](../leanvm/crates/lean_prover/src/prove_execution.rs)
- [Masking of the transcript](../leanvm/crates/sub_protocols/src/zk_pads.rs)
- [Sumcheck messages without constants](../leanvm/crates/backend/fiat-shamir/src/prover.rs)
- [The hiding WHIR prover](../leanvm/crates/whir/src/zk.rs)

The following are not covered:

- Merkle roots, salts and authentication paths, and code symbols that are not opened;
- Fiat–Shamir hash states, grinding and serialization;
- the prover's random number generator, which is replaced by ideal randomness;
- implementation errors and timing;
- verifiers that choose their challenges maliciously;
- the recursive proofs around the Step;
- privacy of the program, public inputs and dimensions, which are public.

To extend the result to the serialized proof, one would have to simulate the commitments together
with the openings, and justify challenges that are computed from the transcript.

## Running the checks

Run these from `formalization/`.

```sh
./check-all.sh lean                          # the generic proof and its axiom check
lake build Results.ZeroKnowledge             # both Step theorems
lake env lean --run cli/ZeroKnowledgeCheck.lean   # run the simulator (after the build)
```

`./check-all.sh guest` also does the last two. The last command runs the simulator on fixed
input with a synthetic bytecode of `2^21` elements. It does not use Rust test vectors. Lean
checks that this input has the same shape as in the two theorems. The program then checks:

- that the view and tape have 10,240 base-field and 6,200 extension elements, or 41,240
  base-field elements in total;
- the final opening equations, with both repeated and distinct query positions;
- that execution messages the verifier rejects give no opening.

It prints the time to generate the whole view, and the time including the checks. Neither includes
Lean's startup.
