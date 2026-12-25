# From verifier checks to VM execution

[Proof index](README.md) · [Recursion](Recursion.md) · [Compiled guests](Guest.md)

Two verifiers share the same VM execution relation. The terminal verifier uses a byte-oriented random oracle, grouped LogUp, and three commitments; its soundness is [`Results.terminal_error`](Results/Terminal.lean). The Lift and Step verifiers run inside the guest and use a permutation for the transcript and Merkle trees; their soundness bounds the named recursion assumptions under a random permutation (`Protocol.pr_local_fault`).

## Statement and trust boundary

[`LeanVMStatement`](LeanVMStatement/) imports only Lean core and its own modules. It defines [KoalaBear and its extension](LeanVMStatement/Field.lean), [Poseidon](LeanVMStatement/Poseidon.lean), [instructions](LeanVMStatement/Vm.lean), [bytecode](LeanVMStatement/Encoding.lean), the [execution verifier](LeanVMStatement/Verifier/Execution.lean), and the [permutation experiment](LeanVMStatement/Soundness.lean). Proofs use the dependencies pinned in [`lakefile.toml`](lakefile.toml), and the [axiom check](Results/Axioms.lean) enforces the axiom footprint of every main theorem.

`Program.WellFormed` requires Poseidon offsets `< 2^26` and extension-operation sizes `< 2^24`, keeping compile-time parameters within the encoder's domain. `Execution.Valid` requires eight public cells, memory size `2^k` for `16 ≤ k ≤ 26`, and a run from PC 0 to the program's ending PC; the witness supplies the initial frame pointer.

## Deterministic part of the proof

Starting from a candidate polynomial and the verifier's challenges, the argument separates what the algebraic checks imply from the probability that the verifier accepts a bad candidate.

1. [`Run`](LeanVM/Run.lean) links the verifier's monadic code to the [sumcheck](LeanVM/Sumcheck.lean) and [GKR](LeanVM/Gkr.lean) equations. The [LogUp argument](LeanVM/Logup/) converts a sum of fractions into a balanced bus of memory, program, and precompile accesses.
2. [`Air`](LeanVM/Air.lean) and [`Piop`](LeanVM/Piop.lean) enforce the row constraints. [`Stacked`](LeanVM/Stacked.lean) maps the opening statements onto sections of a single polynomial, and [`Range`](LeanVM/Range.lean) checks selector bounds so the opening weights carry the intended meaning.
3. In the masked case, the verifier records linear forms over committed pads. Outside the exceptional batching challenges, [`finish_sound`](LeanVM/Pads.lean) recovers the individual checks from their random combination. [`GkrZk`](LeanVM/GkrZk.lean) handles the 32 top fractions, and [`piop_sound_stacked_zk`](LeanVM/PiopZk.lean) evaluates those forms at the pads to recover the same row and bus properties.
4. [`stacked_valid`](LeanVM/Vm/Link.lean) reconstructs an execution from the base-field witness, balanced accesses, row constraints, program counters, and public memory prefix. The [VM proofs](LeanVM/Vm/) cover Poseidon and extension instructions.

[`verifier_valid`](LeanVM/Sound.lean) combines these steps, assuming a polynomial that satisfies the opening statements and challenges satisfying `Good`. The masked path additionally requires the pad claim and the ledger's batching condition. The extracted witness is the execution itself; the pads appear only in the verification argument.

### Exceptional challenges

Each exceptional set depends only on the preceding transcript and candidate polynomial, which accommodates adaptive prover messages. The table lists local bounds for the masked proof before taking a union over candidates.

| Challenge | Maximum exceptional values | Lemma |
| --- | --- | --- |
| Sumcheck round | Summand degree (3 in GKR, table degree + 1 in AIR) | `card_sumcheckBad_le` |
| GKR layer mixing, line, and β | 1, 2, and 1 | `card_affineBad_le`, `card_layerLineBad_le`, `card_gkrBetaBad_le` |
| GKR top point coordinate and line | 1 and 32 | `card_bindFirstBad_le`, `card_topLineBad_le` |
| AIR line and mixing | Table degree and constraint count − 1 | `card_airLineBad_le`, `card_coeffsBad_le` |
| LogUp point coordinate for one constraint | 1 | `card_drawBad_le` |
| Bus γ and tuple coordinate | Fraction count − 1 | `card_busGammaBad_le`, `card_busBetaBad_le` |
| Ledger η | Check count − 1 | `card_coeffsBad_le` |

## The Lift and Step verifiers

- [`whirSound`](LeanVM/Whir/Open.lean) derives plain opening soundness from `Params`, using the Reed–Solomon bound from ArkLib in [`roundCode_domPt`](LeanVM/Whir/Base.lean).
- [`zkWhirSound`](LeanVM/Whir/ZkOpen.lean) handles the interleaved columns and mask code via `ZkParams` and [`colCode_domPt`](LeanVM/Whir/ColsArk.lean). [`holds_of_zkHoldsW`](LeanVM/Fs/Zk.lean) connects the weighted checks to the corrected statements and pad claim.
- [`liftLayer` and `stepLayer`](Guest/Parameters.lean) instantiate these results for the Lift row and masked Step row, each with error `ε = 2^-100`. Their sets of near words define what `ReaderFault` calls a decodable word.

The [Fiat–Shamir proof](LeanVM/Fs/) models each verifier session as a tree of transcript operations, allowing the prover to query the permutation in either direction. [`fs_bound`](LeanVM/Fs/Potential.lean) charges each added edge by the largest per-group error `ε` plus permutation-collision terms. For `N < stateCount = P^16`, a log of `N` calls is reliable for a verifier family except with probability `N × fsDelta ε N`, where

```text
fsDelta ε N = ε + failF N + failI N + N / (P^16 − N)
```

and [`failF` and `failI`](LeanVM/Fs/Log.lean) bound failures on fresh forward and inverse queries. [`logError`](LeanVM/Chain/Probability.lean) sums this across the two verifier families and the reduction keys.

## Terminal verifier

[`verifyTerminal`](LeanVM/Terminal/Grouped.lean) takes a public memory region and three commitments (execution, fixed table, and helpers), running one grouped LogUp sumcheck and a joint [WHIR opening](LeanVM/Terminal/Whir.lean). The [Solidity acceptance proof](Solidity.md) builds the input to this verifier from the same calldata, including Merkle paths for repeated queries.

1. [`grouped_sound`](LeanVM/Terminal/Piop.lean) establishes section constraints, nonzero denominators, and zero total balance outside the exceptional challenges. [`grouped_balanced` and `grouped_air`](LeanVM/Terminal/Witness.lean) then derive the hypotheses of `stacked_valid` from the three polynomials.
2. [`terminal_valid_for` and `terminal_valid`](LeanVM/Terminal/Sound.lean) tie those equations to a program at the given offset and recover the submitted public region in memory.
3. [`batch_johnson`](LeanVM/Terminal/Batch.lean) controls the linear combination of committed words, while [`opening_many_sound`](LeanVM/Terminal/Opening.lean) and [`terminal_root_of`](LeanVM/Terminal/Root.lean) bound each challenge group using `MParams` and statement sizes.
4. [`terminal_sound`](LeanVM/Terminal/Final.lean) lifts the bound to a random oracle returning 32 uniform bytes per fresh input. The [transcript](LeanVM/Terminal/Transcript.lean) uses 240-bit digests; setting `N = Q + QV`, the total error is at most `N × (ε + 4N / 256^30 + T / 256^30)`.

Here `Q` charges `input.length + 1` per hash query, including repeats. [`terminal_size`](LeanVM/Terminal/Size.lean) bounds an accepting verifier's query cost `QV` and transcript size in eight-element chunks. `TInput.Small` requires an eight-cell capacity, at most 30 fixed variables, fewer than `2^30` statements, and fewer than `2^30` values per statement. `TGood` also admits inputs whose fixed statement values exceed `Mf`, so callers need the stronger size bound to extract a witness.

### Fixed commitment and compiled Node

[`terminal_sound_fixed`](LeanVM/Terminal/Final.lean) specializes the theorem to a fixed polynomial, assuming `FixedIn` (the prover's log opens its leaves under the fixed root) along with the input and statement bounds. [`terminal_extract_fixed`](LeanVM/Terminal/Final.lean) yields a single committed execution valid for every matching program at the given offset, whereas `terminal_sound_fixed` allows a separate execution per program. The [setup proof](LeanVM/Chain/Commit.lean) verifies the required log property for the Node commitment.

The [certificate checker](LeanVM/Terminal/Check.lean) turns integer inequalities into `MParams`. For the [Node table](LeanVM/Chain/TableData.lean), [`nodeEntries_ok`, `node_termOk`, and `nodeEntries_cost`](LeanVM/Chain/Table.lean) verify `ε = 2^-102`, a first-list bound of 937, and an opening cost bound of 36,847,541,540. Adding the hash charges above yields the full probability bound, applied to the [compiled programs](Guest.md) in [`terminal_chain_programs`](Guest/Programs.lean) and stated as [`Results.terminal_error`](Results/Terminal.lean).
