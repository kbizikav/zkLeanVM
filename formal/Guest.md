# Compiled guests and verifier calls

[Proof index](README.md) · [Node extraction](OneLevel.md) · [Recursive composition](Recursion.md)

[`ZkGuest.spec`](ZkGuest/Programs.lean) establishes `Programs.Spec` for
four programs compiled by Rust. The result applies to every valid execution
of those programs. A guest can verify a child proof without supplying the
child's execution. Under the premises below, the [Lift reader](#plain-lift-transcript)
proves acceptance of the exact proof in the frame. The [Step reader](#masked-step-transcript)
establishes that an accepting proof exists.

| Caller | Proof read | What the caller does |
| --- | --- | --- |
| [Node](ZkGuest/Node/Main.lean) | Two plain Lift proofs | Checks the two Step capacities, puts each Step claim in its half of the paired table and reduces the Lift and paired Step claims. |
| [Lift](ZkGuest/Lift/Main.lean) | One masked Step proof | Checks the inner record and reduces the Step claims. |
| [Step 0 and Step 1](ZkGuest/Step0/Main.lean) | Up to two masked Step proofs | Follows the child frames, checks the count, calls the rule and handles the reduction for a nonempty child list. |

The two sample rules accept any eight-field statement. Their different
constants give separate programs. The application-specific meaning of a
Step must come from the application's own rule.

## From bytecode to call frames

Run `./check-all.sh vectors guest` from `formal/`.
[`dump_node_vector_for_lean`](../terminal/src/lean_vector.rs) writes the
compiled programs. [`gen_program.py`](tools/gen_program.py) represents
each program's `2^17` instructions in [chunks](ZkLeanVM/Guest/Chunks.lean)
of 256. [`gen_guest.py`](tools/gen_guest.py) generates proof scripts for
specialized functions. The [driver](check-all.sh) derives the second
Step's `Main.lean` from the first. Edit the shared source or generator
when these files change. Lean checks the generated proofs against the
imported instructions. Compiler correctness is a separate question.

- [`Guest.Sem` and `After`](ZkLeanVM/Guest/Logic.lean) follow instructions
  in write-once memory. `After` describes a suffix of a finite run.
  The proofs of `main` locate the calls in an execution from the entry
  point. `loop_of` uses finiteness to justify reasoning by iterations.
  [`Tiny.sound`](ZkLeanVM/Guest/Tiny/Sound.lean) is a small example.
- [Precompile lemmas](ZkLeanVM/Guest/Precompile.lean) relate Poseidon and
  extension instructions to the memory cells they read. [Range checks](ZkLeanVM/Guest/Bits.lean)
  use the fact that both a value and its complement are memory addresses.
- The generated proofs use [hashing](ZkGuest/Hashing.lean),
  [Merkle paths](ZkGuest/Merkle.lean), [sumcheck](ZkGuest/Sumcheck.lean),
  [WHIR](ZkGuest/Whir.lean) and [AIR](ZkGuest/Air.lean) specifications.
  For the long plain verifier, [`Rec.Spec`](ZkGuest/Recursion.lean)
  collects the postconditions of 21 segments sharing one frame.

[`Records`](ZkGuest/Records.lean) identifies each 136-cell record and
reader output by its address. `ProofSite` fixes the caller, reader entry
point, frame, mode and arguments. The Node has two such frames and a Lift
has one. `Step.calls` associates each counted child with its own iteration.

[`ReductionSite.computed`](ZkGuest/Programs.lean) identifies the state,
domain, initial capacity and count block for each reduction. Node and
Lift absorb the count and seven zeros under domain 1. A masked Step
absorbs the count and seven private cells under `PCR1` (1346589233)
before sampling challenges. The argument allows arbitrary values for
those cells. A Lift reads a masked proof even though its own reduction
uses the public mode.

## Header and initial state

The reader frame contains both the returned bytecode claim and the
proof prefix. [`verified_prefix`](ZkGuest/Programs.lean) identifies a
single VM slice containing the prefix. Sizes below are counts of
base-field cells, including padding.

| Proof | Header fields before padding | First commitment | Prefix length |
| --- | --- | --- | ---: |
| Lift | 4, 19, 18, 17, 14 | Root and one padded evaluation | 24 |
| Step | 1, 20, 19, 18, 15 | Root | 16 |

[`Reader.Read.verifier`](ZkGuest/Reader.lean) matches the mode, public
input and five padded dimensions. [`Read.first_commit`](ZkGuest/Parameters.lean)
reaches the first commitment for a bytecode of length `2^21`. For any
suffix, the commitment, sponge state and next read position agree with
the frame. [`Header.resume`](ZkGuest/Resume.lean) then identifies the
continuation with verification from the start, including rejected suffixes.

**Capacity assumption.** The initial capacity is the sponge state derived
from a program and profile. `Reader.capacityFor_eq` reduces the comparison
to a computation independent of the proof. [`CapacitiesMatch`](ZkGuest/Programs.lean)
groups the equalities for the Lift and both Steps. For masked reads the
caller must also identify the correct side. [`CapacityCheck`](cli/CapacityCheck.lean)
evaluates all three equalities at runtime. They remain explicit theorem
premises. The [one-level bound](OneLevel.md#statement) needs only the
Lift equality.

[`verified_logup`](ZkGuest/ProgramDraws.lean) follows both readers to
LogUp. The masked reader draws three pad challenges from two rates.
Both draw γ from one rate and four β coordinates from three rates.
These draws consume no transcript cells or openings.
[`AtLogUp.stalled_iff`](ZkGuest/Resume.lean) relates a stall at this state
to the absence of any accepting completion of the prefix.

## Plain Lift transcript

[`Recursion.verify_lift`](ZkGuest/ReaderEvidence.lean) assumes a valid
Node execution, the Lift capacity equality and a true bytecode claim
for the chosen side. It proves acceptance of the exact
[`Reader.liftProof`](ZkGuest/ReaderFinish.lean) from that side's frame,
including all 93 authentication paths in query order.

| End offset | Data consumed since the preceding offset | Relevant proof |
| ---: | --- | --- |
| 24 | Header and first commitment | [`verified_prefix`](ZkGuest/Programs.lean) |
| 6,608 | 320 cells for 32 initial fractions and 6,264 cells for 18 GKR layers | [`Started.buses`](ZkGuest/ReaderBuses.lean) |
| 7,232 | 60 receipts covering the three tables and bus claims | [`compared`](ZkGuest/ReaderCompare.lean) |
| 9,264 | 18 AIR rounds, column reads and final comparison | [`Columns.opening`](ZkGuest/ReaderToOpening.lean) |
| 9,888 | Five WHIR folds and the rest of the opening | [`AtOpening.complete`](ZkGuest/ReaderFinish.lean) |

The bytecode point consists of the last 17 GKR coordinates and the four
β coordinates. [`code_binding`](ZkGuest/ReaderBytecode.lean) uses truth
of the corresponding claim to recover the bytecode fingerprint.
The [WHIR equation](ZkGuest/ReaderFinalEquation.lean) uses all 253 coefficients after the initial
out-of-domain answer. Acceptance includes full transcript consumption.

## Masked Step transcript

[`ProofSite.step_proof`](ZkGuest/ProgramDraws.lean) constructs an accepting
standalone proof from a checked masked reader call, a matching initial
capacity, a true bytecode claim and a target bytecode of length `2^21`.
The conclusion gives existence of a proof with 17,888 transcript cells.
A Step execution still requires a separate extraction argument.

| End offset | Evidence at this point |
| ---: | --- |
| 16 | Header and first root. |
| 7,792 | [Masked GKR](ZkGuest/ReaderMaskedBuses.lean) has processed 19 layers, 1,274 pads and 39 relations. |
| 8,448 | [Bus comparisons](ZkGuest/ReaderMaskedColumns.lean) include 82 sealed values, 51 lookup tuples, 1,356 pads and 41 relations. |
| 10,600 | [AIR](ZkGuest/ReaderMaskedOpening.lean) has processed 19 rounds and the line through 174 evaluations. There are 1,768 pads and 43 relations. |
| 11,176 | [`masked_base`](ZkGuest/ProgramDraws.lean) accounts for five batches, four code switches and 22 folding challenges. |
| 17,888 | [`AtBase.accepts`](ZkGuest/ReaderMaskedComplete.lean) proves full consumption of the transcript and concatenated Merkle openings. |

[`LedgerAt.finish`](ZkGuest/ReaderMaskedFinish.lean) identifies the target
and covector using only allocated pads. Authentication includes the salt
while folding uses the message coordinates. The base case checks the
individual lengths and padding of 22 quadratic masks and four switch
masks. Each of 13 fresh rows shares a position with its folded row.
The mask checks cover five trees and one blind tree at 38 positions.
The final equation uses multiplication so it also applies at zero
challenges.
