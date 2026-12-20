# Gas optimization of the terminal verifier

This repository integrates the [gas optimization](https://github.com/nakajo2011/zkLeanVM/tree/e72bcf7) with the PCD and ZK profile changes. The two bundled proofs and three locally generated samples compare `24ab074` with this integration on local Anvil (Cancun). Each pair used identical calldata. Proof randomness can change the gas cost across runs. The optimization history and audit results that follow describe the upstream work against `e03a000`.

In this integration, inherited calls to `verify` forward the actual arguments, adding 40 gas on each bundled proof. The second lane in `Packed.eq` uses a bias of `4p` because two 31-bit coefficients can sum to more than `2p`. This correction left verification gas unchanged. [`testEqMaximalSecondLane`](verifier/test/PackedPolynomialDiff.t.sol) checks this boundary.

The full working history — each change as its own commit, the independent audit of each, 503 tests and the audit scripts — is on the [`gas-optimization-work`](https://github.com/nakajo2011/zkLeanVM/tree/gas-optimization-work) branch.

See [Known issues](#known-issues) for restrictions on direct calls, operand ranges and code size.

## Result

The table shows gas for a transaction calling `LeanVmGroupedTerminalVerifier.verify`, measured with `tools/verifier-gas/txgas.py` on local Anvil using the deploy profile. The demo script uses `TerminalDemo` (21,352 runtime bytes) as the entry point. On the PCD exit sample, its `verify` used 5,892,771 gas and `submit` including the event used 5,896,350 gas.

| Proof | Before | After | Change |
|---|---:|---:|---:|
| `GroupedLogupKeccakPow28T6` (bundled, 100-bit) | 7,992,346 | 5,896,592 | −26.22% |
| `xmss_terminal` (bundled, 90-bit) | 8,953,053 | 6,634,308 | −25.90% |
| PCD exit (local, 101,764 bytes) | 7,988,912 | 5,892,609 | −26.24% |
| Lean node (local, 102,052 bytes) | 7,996,058 | 5,893,990 | −26.29% |
| XMSS with a masked application proof (local, 102,340 bytes) | 8,007,929 | 5,904,918 | −26.26% |
| 6 additional proofs from the upstream measurements with `prover/` (1–12 signatures, 5 profiles, recursive step path) | 7.96M–10.31M | 5.86M–7.68M | −25.53% to −26.38% |

- Calldata gas (1,531,996 for the 100-bit proof) is unchanged, because the format is unchanged. Execution gas alone falls from 6,439,350 to 4,343,596 (−32.5%).
- The 26% figure holds for the fold schedule 5 then 4, which every bundled profile uses. Proofs with other schedules save between 12.6% and 27.9% (see [Fold schedules](#fold-schedules)).
- Runtime sizes (EIP-170 limit 24,576 bytes): Verifier 21,268, Constraints 24,512, ExecutionClaims 17,781, WhirRounds 24,187.

## Where the gas went before

A dynamic profile of the 100-bit proof on `main` (execution gas 6,439,350):

| Item | Gas | Share |
|---|---:|---:|
| PUSH / DUP / SWAP / POP | 3.06M | 47.5% |
| JUMP / JUMPI / JUMPDEST | 1.01M | 15.7% |
| Arithmetic opcodes | 0.84M | 13% |
| KECCAK256 (2,386 hashes, 184 KB) | 119,568 | 1.9% |
| Memory expansion | 140k | 2.2% |

Three facts shaped the work:

- **Hashing cannot be reduced.** The 119,568 gas equals the opcode's minimum of 30 + 6 per word for the bytes that must be hashed.
- **Most gas is stack traffic and control flow, not computation.** The degree-5 extension multiply ran 2,752 times at 467 gas each (1.285M, 20% of execution); only 50 of those 467 gas are the MUL and MOD opcodes.
- **Code size is the binding limit.** Three of the four contracts were within 2.6–6.5 KB of EIP-170, so inlining and higher optimizer settings mostly do not fit.

## The changes

Thirteen changes were adopted one at a time. The table gives transaction gas after each one.

| # | Change | 100-bit proof | XMSS proof |
|---|---|---:|---:|
| – | `main` | 7,992,346 | 8,953,053 |
| 1 | Data flow between the contracts | 7,795,977 | 8,754,887 |
| 2 | Removing compiler-inserted checks | 7,365,722 | 8,321,272 |
| 3 | Extension-field arithmetic | 7,119,261 | 8,063,137 |
| 4 | Merkle multi-opening | 6,961,656 | 7,872,430 |
| 5 | WHIR fold kernel | 6,794,396 | 7,582,556 |
| 6 | Transcript | 6,605,156 | 7,393,124 |
| 7 | Compiler settings | 6,425,668 | 7,188,387 |
| 8 | Multiply kernel | 6,264,755 | 7,024,543 |
| 9 | Initial weights | 6,223,118 | 6,986,519 |
| 10 | Constraint evaluation | 6,090,218 | 6,853,562 |
| 11 | Poseidon AIR and `nextAndEq` | 6,041,167 | 6,804,755 |
| 12 | Removing the remaining compiler-inserted checks; loops on the WHIR side | 5,926,431 | 6,685,504 |
| 13 | Merkle, second pass | 5,894,377 | 6,632,093 |
| fix | Decoder of `LeanVmConstraints.evaluate` (correctness, costs gas) | 5,896,552 | 6,634,268 |
| Integration | Inherited arguments and the 31-bit bound for `Packed.eq` | 5,896,592 | 6,634,308 |

How to read the numbers in this section:

- **In each heading**, the two figures are the drop in transaction gas caused by that change, for the two bundled proofs: "100-bit" is `GroupedLogupKeccakPow28T6` and "XMSS" is `xmss_terminal`. They are the differences between consecutive rows of the table above.
- **In the step tables**, a single figure is for the 100-bit proof; where two are given they are 100-bit / XMSS.
- Steps were measured separately, some on an earlier state of the tree, so they do not add up exactly to the heading.

### 1. Data flow between the four contracts (100-bit: −196k, XMSS: −198k)

Verification is split over four contracts because of EIP-170. The three `STATICCALL`s cost only 7,800 gas; the ABI encoding and decoding around them cost about 300k, and the verifier's memory peaked at 202,848 bytes.

| Step | Saving |
|---|---:|
| The verifier copies its own calldata behind a new selector and calls `LeanVmExecutionClaims.claimProof(program, proof)`, instead of decoding to memory and re-encoding | 47.6k |
| The `Claimed` return is decoded in place: one copy of the return data, offsets rewritten to pointers | 50.6k |
| The returned transcript buffer is trimmed to its pending input | 16.7k |
| `LeanVmConstraints.evaluate` decodes its arguments in place | 20.5k |
| Hand-written encoder for the ExecutionClaims → Constraints call | 32.5k |
| Hand-written encoder for the `Claimed` return | 28.5k |

The verifier's peak memory drops to 150,848 bytes. Checks that ran in the verifier before the call (`CARRIED_CLAIM_DIM`, `PUBLIC_INPUT_RANGE`, `PUBLIC_MEMORY_LAYOUT`, `PUBLIC_MEMORY_PROFILE`, `validatePacked`) moved into `claimProof` in the same order.

The in-place decoder of `LeanVmConstraints.evaluate` had a defect on direct calls; see "Correctness fix" after change 13.

### 2. Removing compiler-inserted checks (100-bit: −430k, XMSS: −434k)

Solidity adds a bounds check to every array access and an overflow check to every addition. The profile counted 7,196 executed bounds checks and about 6,900 overflow checks, most through a shared helper at about 58 gas each.

Where an index is bounded by a check that already runs on the path, the access now goes through `LeanVmUnchecked.at/put` or sits in an `unchecked` block. Executed bounds checks fall to 2,613 and overflow checks to 2,780. No `require` that guards proof or program data was removed; where a bound depends on input, one explicit check is kept or hoisted to the start of the function.

`program` is caller-supplied, so "in range for honest programs" was not accepted as an invariant: each site names the check that enforces its bound.

### 3. Extension-field arithmetic (100-bit: −246k, XMSS: −258k)

An extension element is five 31-bit coefficients packed in one word. Fusing operations avoids unpacking and re-packing between them.

| Step | Saving |
|---|---:|
| `mulAdd(a, b, c)` = `c + a·b` at 57 sites: `c` is added into the unreduced product lanes, removing 942 separate additions | 78.1k |
| `Packed.eq` rebuilt on the even/odd/cross product: 5 wide multiplications instead of 3 plus 20 lane extractions | 64.0k |
| `add`/`sub` made branchless so that solc inlines them; out-of-line copies kept where bytes are short | 56k |
| Fused cube in the Poseidon AIR: the square feeds the second product without packing | 24.3k |
| One mask fewer per product (the lane sum is exact because 3(p−1)² < 2^64) | 18.5k |

### 4. Merkle multi-opening (100-bit: −158k, XMSS: −191k)

Hashing was already at its floor; about 590k was the code around it.

- **Interleaved frontier.** Each entry holds the node number followed by its one or three digests at a fixed stride, so the walk tracks four pointers instead of separate arrays. The three-tree walk went from 291k to 239k and the single-tree walk from 236k to 199k.
- **Siblings copied straight from calldata** into the hash buffer (`calldatacopy` of 30 bytes) instead of load, mask, store: 12.5k.
- **Leaf range check in bulk.** All rows of a tree are contiguous 4-byte scalars, so one pass checks every scalar against `p` with a per-word bit test, separately from hashing.
- **Hash buffer placed above the free memory pointer.** A cheaper layout that briefly overwrote the free-pointer slot was measured (about 7k less) and rejected, because it is outside solc's documented rules for memory-safe assembly.

Combining this change with change 3 made the deploy profile fail with "too deep in the stack"; the sort and de-duplication loops were moved into two out-of-line Yul functions to fix it.

### 5. WHIR fold kernel (100-bit: −167k, XMSS: −290k)

- **Base-field rows of width 16 and 32** are folded with a new kernel: four scalars per 64-bit lane are multiplied by one table word holding four weights in reverse order, so the top lane of the product is a 4-term dot product. This takes 10 multiplications per 8 scalars instead of 20 and removes a function call per scalar: 145.7k / 259k.
- **`evaluateBaseEq`** runs as one assembly loop: 19.6k / 28.8k.
- **Per-round fold weights are released** at the end of each round by resetting the free memory pointer: 1.7k.

Other leaf widths still use the original generic path, which is why the saving depends on the fold schedule.

### 6. Transcript (100-bit: −189k, XMSS: −189k)

| Step | Saving |
|---|---:|
| Extension challenges sampled in one loop that takes several lanes at once when every lane passes the rejection test, and falls back to the original single step otherwise | 64.7k |
| Arrays absorbed 8 values per word directly into the challenger buffer, without a temporary buffer | 54.8k |
| `readExtension`: no zero-fill of the output array, a 2× unrolled decode loop, and one range check accumulated over all elements | 39.5k |
| Eight zero or base values appended as one word | 16k |

The bytes absorbed, the order of absorbs and samples, and every sampled value are unchanged.

### 7. Compiler settings (100-bit: −179k, XMSS: −205k)

- **Constant optimizer off.** 32-byte constants stay `PUSH32` literals instead of computed sequences. Worth about 95k / 103k on `main` alone.
- **Custom Yul optimizer steps.** The default simplification block plus a second SSA pass, iterated to a fixed point: a further 69k / 80k.
- **Optimizer runs per contract** (Verifier 2000, Constraints 900, ExecutionClaims 5000, WhirRounds 900). The contracts now call each other through `ILeanVm*.sol` interfaces, so a setting on one file does not reach the others. Together with inlined `add`/`sub` everywhere: about 38k / 42k.

The deploy profile skips `test/` and `script/`, because they import all four contracts and no single setting satisfies every restriction. For the same reason `script/TerminalDemo.s.sol` now runs under the default profile and deploys the creation code it reads from `out-deploy`: build with `FOUNDRY_PROFILE=deploy forge build`, then run `forge script` without that variable.

### 8. Multiply kernel (100-bit: −161k, XMSS: −164k)

One product was traced opcode by opcode: 461 gas = arithmetic 153 + MUL/MOD 50 + PUSH 105 + DUP 75 + SWAP 69 + call 9. The PUSH and DUP count was already the minimum for this computation, so only operations and swaps could be cut.

- Three operations removed: one coefficient taken from a sum without masking, one lane reduced in place, and bias terms folded in `eq`.
- A search over about 50,000 statement orders, each compiled with the real settings and counted, cut SWAPs from 23 to 13.

| Kernel | Before | After |
|---|---:|---:|
| `mul` | 461 | 413 |
| `mulAdd` | 512 | 457 |
| `eq` | 629 | 551 |
| `square` | 413 | 386 |
| cube | 779 | 710 |

### 9. Initial weights (100-bit: −42k, XMSS: −38k)

The weights combine all opening claims with powers of a sampled `gamma`.

| Step | Saving |
|---|---:|
| `rangeSumFrom` starts at the caller's running power of `gamma` instead of 1 (38 products fewer) | 20.9k |
| One suffix-weight table per depth for the whole call instead of one per statement | 15.3k |
| Horner over selectors starts at the last selector; the unused last power of `theta` is not computed | 4.4k |
| Multiplications by one skipped | 5.3k |

Every claim keeps exactly the same power of `gamma` and `theta`.

### 10. Constraint evaluation (100-bit: −133k, XMSS: −133k)

| Step | Saving |
|---|---:|
| Shape checks hoisted to one explicit check per array at entry; reads inside unchecked (executed bounds checks 1,071 → 7) | about 75k |
| LogUp bus values read from the AIR result instead of being recomputed (the same expressions over the same inputs) | about 27k |
| LogUp fingerprints `beta·(f + k)` computed as running sums (54 products fewer) | about 27k |
| Quintic product as a 3+2 Karatsuba: 14 products instead of 25 | about 9k |

The number of constraints per table and the power of `alpha` given to each are unchanged.

### 11. Poseidon AIR and `nextAndEq` (100-bit: −49k, XMSS: −49k)

- **Full-round MDS.** The 16×16 circulant is split into an 8-term cyclic sum and an 8-term negacyclic sum: 128 scalar products per round instead of 256 (17.8k).
- **Linear layers** walk pointers instead of computing addresses, with unrolled loops (22.5k).
- **`nextAndEq`** uses 4 products per coordinate instead of 5 (8.8k).

### 12. Removing the remaining compiler-inserted checks; loops on the WHIR side (100-bit: −115k, XMSS: −119k)

| Step | Saving |
|---|---:|
| Checks outside Constraints (bounds 1,340 → 491, overflow 1,585 → 689) | about 32k / 28k |
| `hornerBaseAllEqual` processes 8 coefficients per step | 28.0k |
| The pair cache of `evaluateBaseEq` is shared between rounds at an even distance (3 caches → 1) | 27.7k |
| The first pair of that loop is peeled out | 26.7k / 35.9k |

### 13. Merkle, second pass (100-bit: −32k, XMSS: −53k)

- **Sentinel.** Each level writes an all-ones word just past its live entries, so the test "is my sibling the next frontier entry" is one comparison instead of two. Node numbers are below 2^30, so no node can match the sentinel.
- Odd and even nodes take separate paths; the three-tree walk computes the pairing test once per node.
- Binary-insertion sort with one `mcopy` shift; the leaf range check unrolled to 16 words.

### Correctness fix: decoder of `LeanVmConstraints.evaluate` (100-bit: +2k, XMSS: +2k)

The in-place decoder of change 1 rewrote head words of its calldata copy into memory pointers while later offsets were still read from the same copy. With misaligned or aliasing ABI offsets in a direct call, a length or an offset could be read from the bytes of a rewritten pointer, so the result depended on where solc placed the copy. Compared with the ABI decoder of `main`, that version could revert where `main` accepts, accept where `main` reverts, or accept and return a different word. It was not reachable through `verify`: `LeanVmGroupedExecution.evaluate` builds the call itself with aligned, forward, non-overlapping offsets.

The fix writes the pointer tables of `Claims` (2 + 5 + 5 words) and `Challenges` (5 words) to fresh memory after the copy, so the decoder never writes into the copy and what an array reads depends only on the calldata. Cost: +2,175 gas per verification and Constraints 24,142 → 24,511 bytes.

How the fix was checked, by an agent other than the one that wrote it:

- **Reading against solc's decoder**: every offset has the same base and the same bounds as in the Yul that solc emits for `main`.
- **Aliasing after decoding**: `main` hands `Grouped.evaluate` disjoint copies, this branch hands it arrays inside one copy, which may overlap. `Grouped.evaluate` and its callees write only to memory they allocate or to local arrays, never through an input (by reading every write site).
- **Differential fuzz on the deploy bytecode**: 400,000 structural mutations of the `evaluate` calldata of 8 valid proofs (offsets redirected to every structural position, shared and overlapping arrays, misalignment, truncation, trailing bytes); 75,441 accepted by both sides. No difference in success or in the returned word.
- **Fault injection**: the original defect and five other decoder mistakes are each caught by `verifier/test/decoderfix/` (18 tests).

Figures in the sections below were measured before this fix; it adds 2,175 gas to each.

## Fold schedules

The verifier's control flow depends on shape parameters, not on the witness, and all bundled proofs share one shape (23 variables, 3 WHIR rounds, folds 5 then 4). To check that the changes are not fitted to that shape, 88 further valid proofs with 81 distinct shapes were generated with an extended prover:

| Parameter | Bundled and first 6 extra proofs | With the 88 |
|---|---|---|
| Variables of the committed polynomial | 23 | 23–27, both parities |
| WHIR rounds | 3 | 1–6 |
| Fold schedule | 5 then 4 | 48 schedules, folds 3–9 |
| Final sumcheck rounds | 6 | 0–10 |
| Tree heights | 18–24 | 9–24 |
| Rate | 3 values | 1–6 |
| First-round queries | 4 values | 25–261 |
| Folding proof-of-work | 0, or (0,0,4) | zero and non-zero in every position |

On all 88, `main` and this branch accept and return the same `programId`, and 17,578 mutated calldata agree on accept/reject and return data.

| Fold schedule | Saving |
|---|---|
| 5 then 4 (14 proofs) | 23.7–27.9%, median 25.9% |
| all folds ≤ 5 | 17.6–27.9% |
| any fold ≥ 6 | 12.6–22.4% |

## What did not work

| Attempt | Result |
|---|---|
| Optimizer runs above the values in change 7 | Over EIP-170; at 5,000 runs gas rose by 290k–656k |
| solc 0.8.29–0.8.39; EVM versions cancun, prague, osaka | Same code or within 1k |
| Hand-scheduled EVM bytecode for the multiply kernel, embedded through Yul `verbatim` | 398 gas for the body against solc's 401; 5–9k per verification and about 500 bytes of size headroom lost |
| Wider lanes (80 or 128 bits) or Kronecker-style products | At least 66 arithmetic operations against 58 |
| Constants derived instead of pushed; scratch memory instead of swaps | `PUSH` is the cheapest; a spill costs more than a swap |
| A matrix kernel for extension-row folds | +30k to +39k (table build) |
| Factoring shared flags out of the AIR Horner | +27k with the existing test API |
| Branchless side selection, loop state in memory, sentinel insertion sort, bulk row copy in Merkle | +2k to +21k each |
| Sizing the transcript buffer up front; lowering the verifier's memory peak | No provably dead region to reuse |
| Removing unreachable code for size | solc had already dropped it; what remains is reachable for other fold widths |

Stack operations are still about 48% of execution gas, but most of that is the cost of running this computation on a stack machine: in the multiply kernel solc was within one swap of the best hand schedule found.

## How it was checked

Each change was implemented by one agent and then attacked by a separate one that received the code, not the author's conclusion. Several audits corrected the author's claims (for example "identical for all inputs" that held only for canonical operands, or "no lane carries" where one lane carries by design and the formula is still exact).

- **Differential tests** against byte-identical copies of the pre-change source, comparing success, return data and revert data on valid, malformed and boundary inputs. The full set (503 tests, up from 46) is on the `gas-optimization-work` branch, where `gas/README.md` maps each change to its implementation commit, its audit commit and its tests. Most of those tests need copies of earlier versions of the source, so this branch carries only the files that need none: five from that set, and the decoder regression tests in `test/decoderfix/`.
- **Fault injection.** Each audit injected 8–33 faults and confirmed that the tests catch them or that a survivor is an equivalent mutant. Random inputs were not enough for lane arithmetic: an injected dropped carry survived 5,000 random cases and was caught only by exhaustive small grids, so the kernel tests use grids, boundary-constructed operands and an independent big-integer reference.
- **End to end on the deploy bytecode.** `main` and this branch on one anvil, compared on accept/reject and return data over mutated calldata: byte level, ABI layouts, array lengths and counts.
- **Instrumented builds** that revert with a marker if a non-canonical element reaches a kernel that needs canonical operands, or if released memory is read.
- **Keccak input sequence** identical to `main` on every valid proof.

No input was found that `main` rejects and this branch accepts through `verify`. This is testing and code reading, not a formal proof.

## Known issues

1. **Direct calls to `LeanVmConstraints.evaluate`: revert data and gas.** After the decoder fix, a direct call succeeds exactly when it does on `main` and returns the same word, on every input tried. Two differences remain, neither reachable through `verify`:
   - Where solc's decoder on `main` reverts with `Panic(0x41)` (an array length above 2^64 − 1, or an allocation past 2^64), this branch reverts with empty data.
   - Memory use differs: this branch copies the calldata once, `main` copies each array. A call whose gas lies between the two costs can succeed on one side only (trailing bytes cost this branch more; one large array referenced many times costs `main` more). None of the 400,000 fuzz cases at 100M gas showed this; it was not tested at the out-of-gas edge.
2. **Canonical-operand preconditions.** `mulAdd`, `Packed.eq`, the cube, the fold kernels and several fused loops equal the code they replace only when operand lanes are in range. Every current call site gets its operands from range-checked reads, rejection-sampled challenges, Merkle-checked rows or reduced outputs. A new call site must establish the same.
3. **Tests do not run the deployed bytecode.** Tests use the default profile (2000 runs everywhere, revert strings kept); the deploy profile uses per-contract runs and strips strings. Solc's output also depends on which files share a compile job. Measure only with `FOUNDRY_PROFILE=deploy forge build`.
4. **Code size.** Constraints has 64 bytes left and WhirRounds 389. Some settings make the deploy profile fail with "too deep in the stack" while the default profile builds.
5. **Trailing garbage.** The calldata is copied to memory more than once, so a proof padded with about 1 MB can run out of gas where `main` would not. This branch rejects more in that case, never accepts more.
6. **Untested shapes.** No valid proof was available with a bytecode log size other than 17, other program dimensions or statement structures, 3–4 out-of-domain samples, or more than 27 variables.

Seen on `main` as well, unrelated to this work: the final round's `ood` and `foldingPow` are not read during verification, and a round `generator` still verifies after adding `p` or flipping a high bit. Each such change gives a different `programId`.

## Reproduce

```sh
cd verifier
FOUNDRY_PROFILE=deploy forge build
python3 ../tools/verifier-gas/txgas.py \
  "$PWD/out-deploy/LeanVmGroupedTerminalVerifier.sol/LeanVmGroupedTerminalVerifier.json" \
  "$PWD/testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/calldata.bin" cancun
forge test
```

Toolchain: forge 1.10.1, solc 0.8.28.
