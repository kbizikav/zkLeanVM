# whir-playground

Experiments with Spartan + WHIR proofs verified on the EVM, along the PSE recursion path:
a Spartan-WHIR proof is verified recursively inside leanVM (KoalaBear), and the resulting
root proof is checked on chain by a Solidity terminal verifier.

| Path | Contents |
|---|---|
| `verifier/` | Foundry project: the leanVM grouped terminal verifier and its tests |
| `tools/verifier-gas/` | Gas measurement and profiling scripts for the verifier |
| `leanvm/` | The leanVM fork the proofs come from, patched to build for WebAssembly |
| `prover/` | XMSS signature aggregation proved natively or in a browser, for that verifier |

## Verifier

A terminal proof is checked against a *program*: the commitment to the three leanVM programs
(application, lift, terminal node), their layout, and the WHIR parameters. It is the verifying
key, about 90 words. Upstream compiles it into one generated contract per program; here it is
an argument:

`LeanVmGroupedTerminalVerifier.verify(Program, Proof)` reverts unless the proof is valid for
the program, and returns `programId = keccak256(abi.encode(program))`. One deployment verifies
every program and profile; nothing is redeployed and no Solidity is generated when the proved
program changes. A caller must compare `programId` with the one it expects, as it does
`proof.applicationRoot`: a valid proof of a program nobody vetted proves nothing, since the
program also carries the WHIR parameters.

The verification runs in four contracts, because one would exceed the 24,576 bytes of EIP-170.
Each of the other three computes a function of its arguments and holds nothing specific to a
program:

| contract | role | runtime |
|---|---|---|
| `LeanVmGroupedTerminalVerifier` | public inputs, the statements, the final check | 18,055 B |
| `LeanVmExecutionClaims` | first half: reads the transcript down to the claimed evaluations | 13,284 B |
| `LeanVmConstraints` | the AIR and LogUp constraint polynomial | 21,922 B |
| `LeanVmWhirRounds` | WHIR sumcheck and query rounds: Merkle paths, folding | 19,428 B |

Needs [Foundry](https://getfoundry.sh) (`forge`, `anvil`) and Python 3 (standard library only).

```sh
cd verifier && forge test          # 54 tests
tools/verifier-gas/measure.sh      # tests, deployable build, gas of one real transaction
```

`measure.sh` runs forge with `--offline`, so solc 0.8.28 must already be installed (any
earlier `forge build` does that). `FUZZ_RUNS=1000 tools/verifier-gas/measure.sh` fuzzes harder.

There are two build profiles in `verifier/foundry.toml`. The default one keeps revert
reasons, because tests check them. `FOUNDRY_PROFILE=deploy` strips them; that build is the one
measured and the one to deploy. `txgas.py` deploys on an anvil that enforces the code size limit.

| upstream fixture | transaction gas | execution gas | runtime |
|---|---|---|---|
| upstream `b82359e`, one contract | 10,032,238 | 8,493,002 | 59,014 B |
| this repository, one contract (before `xmss-browser-demo`) | 7,788,363 | 6,249,127 | 55,473 B |
| this repository, four contracts, program compiled in | 7,975,363 | 6,436,127 | 21,922 B at most |
| this repository, four contracts, program as an argument | 7,988,906 | 6,435,910 | 21,922 B at most |

All rows are one Cancun transaction on a local anvil, measured by `txgas.py`. The proof is
99,044 bytes of calldata (1,518,236 gas) and its format is unchanged from upstream; the last
row sends 2,912 bytes of program with it.

Splitting costs 2.4%: the proof is copied once more, on top of the memory the verifier already
holds, and the claimed evaluations cross a contract boundary. Taking the program as an
argument costs another 0.2%, all of it calldata.
Two cheaper-looking splits did not work out: three contracts leave the verifier 2 KB over the
limit, and moving only the statement weights out costs 5%, because their evaluation shares
work between statements whose points are the same array in memory.

### Where the gas goes

```sh
A=$PWD/verifier/out-deploy/LeanVmGroupedTerminalVerifier.sol/LeanVmGroupedTerminalVerifier.json
C=$PWD/verifier/testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/calldata.bin

# Gas per source function and per contract, from an opcode trace of the deployed build.
# Name functions at the end for opcode counts and per-line gas.
python3 tools/verifier-gas/profile.py $A $C $PWD/verifier [function ...]

# Gas per verifier phase (spec_all.py) or free memory pointer per phase (spec_mem.py), one
# block per contract. Works on a copy of the project with gasleft() probes inserted.
python3 tools/verifier-gas/probe.py $PWD/verifier <scratch dir> tools/verifier-gas/spec_all.py
```

`profile.py` leaves the code untouched, so prefer its numbers; the probes shift costs a little.

### Tests

`test/LeanVmGroupedTerminal_KeccakPow28T6.t.sol` is the upstream end-to-end suite: one
accepted proof and a set of corrupted proofs that must be rejected. `TerminalDemo.t.sol`
verifies that proof and the XMSS one with a single deployment, takes the prover's calldata as
it is, and checks that a proof holds for its program only. The `*Diff.t.sol` suites
fuzz each rewritten routine against the unmodified upstream sources kept in `test/ref/src/`.
`txgas.py` also checks that the deployable build rejects a corrupted proof.

## XMSS aggregation in the browser

`prover/` proves that a set of XMSS (hash-based) signatures on one message is valid, in a form
the terminal verifier accepts. The chain is: leanVM's aggregation proof (Poseidon), a lift
proof, then one terminal node (Keccak Merkle trees, grouped LogUp). The same Rust code runs
natively and as WebAssembly; `src/export.rs` encodes the result as calldata of
`verify(program, proof)`, the program being the three programs and the terminal WHIR parameters.

```sh
cd prover
cargo run --release -- 4 profiles/demo_90_n3.json ../verifier   # native: also writes the calldata
(cd ../verifier && forge test --match-contract TerminalDemo -vv)  # the verifier accepts it; prints programId

./build-wasm.sh                                       # wasm threads into pkg/ (wasm-pack, rust-src)
node run-node.mjs 4 profiles/demo_90_n3.json 8 [dir]  # the wasm prover on 8 threads, as in a browser
node web/gpu-grind.test.mjs                           # grinding protocol, on a CPU copy of the shader
node web/send.test.mjs                                # transaction signing, against a local anvil
node web/serve.mjs                                    # the demo page and its prover, http://127.0.0.1:8080/web/
                                                      # and the zERC20 wallet's proofs, /web/zerc20.html
```

The page (`web/`) gets a proof and sends the program and the proof to `TerminalDemo.submit` on
Sepolia. The proof comes from the server by default: `POST /prove?count=N` on `web/serve.mjs`
runs the native prover (`cargo build --release` first) under `upstream_100`, 100 bits at a
terminal rate of 1/64, and streams its log and then the calldata. That takes 28 seconds and
10.8 GiB for 8 signatures on a 14-core Apple Silicon machine, one proof at a time; the prover
signs the demo message itself, so nothing secret crosses. The tab can prove instead, at 90 bits
(`demo_90_n3`). None of the three layers is zero knowledge: a proof may leak parts of the
signatures it was made from, which are public here. The page signs the transaction itself (`web/send.js`) with a key
it makes and keeps in the browser, to be funded with a little Sepolia ETH, and hands it to an
RPC endpoint that allows cross-origin requests. A browser wallet is not an option: MetaMask
answers a request of this size, 250 KB of hex, with "Request too large". The contract is the
verifier with an event: it logs `programId` and `applicationRoot`. Deploy it and its three
parts first, four transactions, and paste the address of `TerminalDemo` into the page:

```sh
cd verifier && FOUNDRY_PROFILE=deploy forge script script/TerminalDemo.s.sol:Deploy \
    --rpc-url <sepolia rpc> --private-key <key> --broadcast
```

This needs forge 1.10 or later. Sepolia's current fork (Amsterdam) charges far more for
creating a contract than before: the four deployments used 113,626,285 gas there, which forge
1.10.1 predicts exactly, against 14.9M under the Cancun rules. forge 1.5.1 simulates the old
rules and its transactions run out of gas; `--skip-simulation` makes it ask the node instead.
Verifying is hardly affected: `tools/verifier-gas/txgas.py ... amsterdam` gives 8,931,928 gas
for `submit` with `demo_90_n3`, 4,800 less than under Cancun.

A deployment from this repository at `5d93025` (2026-12-05), with sources verified on
Etherscan, which `http://127.0.0.1:8080/web/?verifier=0x5980531C582B0354Db3Bd56f1Fa0BC7C53591651`
uses:

| contract | Sepolia address |
|---|---|
| `TerminalDemo` | `0x5980531C582B0354Db3Bd56f1Fa0BC7C53591651` |
| `LeanVmExecutionClaims` | `0x59dC215c564Fc05E5A83205027DA4ebAd9560f2C` |
| `LeanVmConstraints` | `0x203076D97B40d3aF59A8d0F6AFA490D96436A67f` |
| `LeanVmWhirRounds` | `0x9ED2A4cf552ec23174DC8E9551259d8B88b1f5c0` |

The deployment does not depend on the profile or on the program, so it is not repeated when
they change. With `demo_90_n3` and the aggregation program of this repository, `programId` is
`0x10b1d02c3d9c9e23d0545f44a9488cbc9dbd8c009312b169bc6c9902cd37906f`.

### Profiles

A profile (`prover/profiles/*.json`) fixes the WHIR parameters of the three layers and the table
heights the aggregation is padded to (`min_table_logs`). Together with the programs these
decide the program a proof is checked against. `[13, 8, 11]` fits up to 8 signatures.

The `demo_90_n2` row was measured with one contract that had the program compiled in, before
the split; there the calldata is the proof alone. The others are `verify(program, proof)` on
the four contracts.

| profile | security | terminal rate | calldata | transaction gas | fits a browser |
|---|---|---|---|---|---|
| `upstream_100` | 100 bit | 1/64 | 100,772 B | 7,930,807 | no: 10.8 GiB at peak; the page's server proves with it |
| `demo_90_n2` | 90 bit | 1/4 | 148,612 B | 10,101,450 | yes, but over the 128 KB transaction size limit of geth |
| `demo_90_n3` | 90 bit | 1/8 | 121,252 B | 8,931,704 | yes |
| `demo_90_n3_g24` | 90 bit | 1/8 | 128,388 B | 9,234,390 | yes |

`demo_90_n3_g24` lowers the terminal node's proof-of-work from 28 to 24 bits and pays with a
few more queries: 16 times less searching, but calldata 2.7 KB below the transaction size limit.

"100 bit" is the parameter each layer's WHIR queries are derived from, under the Johnson bound
and counting the proof-of-work. For these parameters `leanvm/SECURITY_ACCOUNTING.md` computes a
composed error of 2^-96.4 over a chain that also holds two client proofs, which this demo does
not have. At 100 bits the terminal rate decides whether a proof can be sent at all: 1/8 gives
138,468 B, over the size limit (9,672,826 gas); 1/16 gives 121,668 B and 8,874,950 gas with
5.3 GiB at peak natively; 1/64 is the row above. With `upstream_100`, `programId` is
`0xbf970bdfa9dcfb81a9be49b3cf0beb43e1b7e6623fc01a591c6aaef0f54b6ef9` and Sepolia estimates
8,037,020 gas for `submit`.

Constraints behind this: wasm32 addresses 4 GiB; a transaction must stay under 128 KB and
2^24 gas; the terminal verifier needs the programs to have sizes 2^18, 2^17, 2^17.
`TerminalDemo.submit` costs 5,000 gas more than `verify`: 8,936,728 with `demo_90_n3` and
9,239,422 with `demo_90_n3_g24`.

Proving time for 8 signatures with `demo_90_n3` on a 14-core Apple Silicon machine, in seconds.
The wasm rows ran in Node on 12 threads, without a GPU, and peak at 3.2 GiB of memory:

| | setup | aggregate | lift | terminal node | total |
|---|---|---|---|---|---|
| native | 3 | 0.7 | 5 | 13 to 17 | about 25 |
| wasm | 3 | 1.9 | 12 | about 40 | about 60 |
| wasm, `demo_90_n3_g24` | 3 | 1.9 | 12 | 3 | 24 |

The terminal node at 28 bits is almost all proof-of-work, so its time varies with the load on
the machine. `cargo run --release --example conjectured -- <profile> 21 23 23` prints the
security level of each layer under the Johnson and the capacity assumption.

### What runs where

- Threads: `leanvm/crates/backend/parallel` cannot spawn threads on wasm, so the host starts
  one worker per thread on a shared memory (`pool_worker`). The page must be cross-origin
  isolated (`web/serve.mjs` sets the headers).
- SIMD: `leanvm/crates/backend/koala-bear` has a 4-lane simd128 backend next to NEON and AVX.
- Allocator: std's wasm allocator is one spin lock, which cost the terminal node 45 of its
  49 seconds; `src/thread_cache.rs` keeps small freed blocks per thread.
- WebGPU: the terminal node spends much of its time on Keccak proof-of-work (four searches of
  about 2^28 hashes). `web/gpu-grind.js` runs them in a compute shader; the prover checks each
  answer and falls back to the CPU. The shader passes naga's validation and its CPU
  transcription passes `gpu-grind.test.mjs`. The page has proved 4 signatures in a browser in
  28 seconds; whether that run took the GPU path was not recorded.
- Proofs are deterministic up to the proof-of-work witnesses: a native and a wasm run of
  `demo_90_n2` gave byte-identical calldata.

### Zero-knowledge application layer (an unreviewed construction)

`upstream_100_zk` is `upstream_100` with `"zk_whir": true` and `"zk_piop": true` on the
application layer. The terminal node and the contracts do not change; the lift is another
program, so `programId` is
`0x3efe85d4dd65abf05cf3ab95bf4817be5d82f519227b8f4cc6218e8b9e0fc624`.

- `zk_whir`: the aggregation's polynomial commitment is opened with hiding WHIR (eprint
  2026/391; `leanvm/crates/whir/src/zk.rs`). Alone it is not zero knowledge: the rest of the
  proof still sends values that depend on the witness (the round polynomials of the AIR
  sumcheck, the layers of the LogUp GKR, the column evaluations).
- `zk_piop` masks those (`leanvm/crates/sub_protocols/src/zk_pads.rs`): the prover puts random
  *pads* in the last cells of the committed polynomial, runs every sumcheck on
  `eps * summand + random polynomial` (Libra's masking), sends the values the verifier uses
  linearly with a pad added, and opens the values of each non-linear check on a random line.
  The verifier's checks become linear forms over the pads, combined into one claim that the
  hiding opening proves with the evaluation claims.

The lift verifies both in the guest (`zkdsl_implem/zk_whir.py`, `zk_piop.py`). The guest
cannot hold forms over a thousand pads, so it takes as a hint what each pad weighs in the
opened covector at the opening's point, computes with those weights in place of the pads, and
checks the hint once it has drawn the point.

**What this gives, and what it does not.** With both flags, two application proofs of one
statement share only the five public sizes they start with
(`lean_prover/tests/zk_whir_execution.rs`), and the lift and the terminal node see nothing but
that proof. Still:

- The masking is this repository's own composition of known techniques. It has had no outside
  review, and its soundness and zero-knowledge arguments are the comments in `zk_pads.rs`,
  not a written proof. Do not put value behind it before someone else has checked it.
- The soundness analysis of hiding WHIR is the reference implementation's and was not
  re-derived here (query counts are recomputed for the rate the blinding leaves; see the
  module's header). The layout of the mask codes (one domain, shared trees, one combined spot
  check) and the last sumcheck on the revealed message differ from the paper and are argued
  in the code only.
- Public by design: the table heights (pad them with `min_table_logs`), the public input, and
  the program.
- Whoever runs the application prover sees the witness, so the page's first button runs it
  in the tab: the wasm build proves the application layer alone (`prove_application`, 2.3 s
  on 8 threads in Node, 0.67 GiB at peak) and posts the 315 KB proof to `POST /wrap`, where
  `xmss-terminal wrap <proof> <profiles.json>` checks it and proves the lift and the terminal
  node (their memory does not fit wasm32). The server then sees the proof and the public
  input, not the signatures. `node run-node.mjs application 4 profiles/upstream_100_zk.json 8
  <file>` does the tab's half from a shell. "Prove on the server" still sends nothing private
  only because the demo signs with keys anyone can derive.

4 signatures, natively:

| | `upstream_100` | `zk_whir` alone | `upstream_100_zk` |
|---|---|---|---|
| application proof | 141,418 B | 305,721 B | 315,244 B |
| lift: bytecode | 116,574 | 125,046 | 74,857 |
| lift: cycles, tables, stacked size | 83,134, `[17, 15, 13]`, 2^23 | 156,116, `[18, 17, 14]`, 2^24 | 176,489, `[18, 17, 14]`, 2^24 |
| lift: time, peak memory | 6.4 s, 4.0 GiB | 7.5 s, 7.1 GiB | 7.5 s, 6.2 GiB |
| calldata | 100,772 B | 101,092 B | 101,892 B |

The lift's bytecode shrinks because a program that reads masked proofs leaves the plain
verifier out (`PLAIN_PIOP_ONLY_PLACEHOLDER` in `recursion.py`).

### A chain of zero-knowledge proofs

`rec_aggregation::StepProgram` (`zkdsl_implem/pcd_step.py`, `src/pcd.rs`) is a program that
reads up to `max_children` masked proofs of itself and is proved masked: one step of
proof-carrying data. Three things make it read itself:

- It takes the capacity that names its program and profile from its own input and reads its
  children under the same one, as the aggregation program does. Whoever receives the last proof
  of a chain compares the capacity and the carried bytecode claim with the program
  (`StepProgram::verify`).
- The masked verifier is compiled for one child shape, so every step is padded to one shape:
  the tables by `min_table_log_n_rows`, the memory by cells the guest allocates and leaves
  unused, as many as a dry run says are missing. The shape then says nothing of what a step did.
- The verifier is compiled for the size of the program it reads, its own: `compile` repeats
  until that size settles.

What a step states, given what its children state, is the rule of an application: a guest
module named at `compile`, which reads hints the host passes to `prove`. `pcd_hash.py` is a
stand-in (the hash of the children's statements and of 8 local values); `tests/pcd_step.rs`
proves with it a base step, a step over one proof and a step over `max_children`, and checks
what the receiver and the guest refuse. `zerc20.py` is the application below.

Steps at 100 bits, natively on 14 cores; the time includes checking the children and the
result, the proof is counted at 31 bits per field element, the peak is that of the whole test:

| children read | rate | memory, tables | cycles | time | proof | peak memory |
|---|---|---|---|---|---|---|
| 2 | 1/2 | 2^20, `[19, 18, 15]` | 403,997 | 2.0 s | 314 KB | 3.0 GiB |
| 2 | 1/4 | 2^21, `[19, 18, 15]` | 314,437 | 2.8 s | 255 KB | 3.4 GiB |
| 2 | 1/8 | 2^21, `[19, 18, 15]` | 287,531 | 4.9 s | 233 KB | 5.2 GiB |
| 3 | 1/2 | 2^21, `[20, 19, 16]` | 621,149 | 3.4 s | 321 KB | 5.8 GiB |
| 3 | 1/8 | 2^21, `[19, 18, 15]` | 430,451 | 4.6 s | 233 KB | 5.3 GiB |

A child costs about 200,000 cycles to read at rate 1/2 and 144,000 at 1/8, so two fit a
2^19 execution table at any rate, and three at 1/4 (471,137 cycles) or 1/8. `tests/zk_chain.rs` has the same for
lifts of lifts, and for plain chains (87,269 cycles at rate 1/2, 57,722 at 1/16).

In wasm (`node run-node.mjs pcd 20,19,18,15 2 profiles/upstream_100_zk.json 8`) the step over
two proofs at rate 1/2 takes 5.0 to 6.7 s and 2.33 GiB at peak, and its proof is 395 KB as
serialized. **Two of five such runs on 8 threads died in the first step** ("memory access out
of bounds" in a pool worker padding a table); four of four on 2 threads and six of six runs of
the application layer did not. The cause is not found.

### zERC20: transfers of any size, the history of the chain, and a contract that pays out

`zkdsl_implem/zerc20.py` (host side `rec_aggregation::zerc20`) is zERC20 v3 as the rule of a
step, and `verifier/src/zerc20/Zerc20.sol` is its contract. The contract computes no Poseidon:
it hashes with SHA-256 what proofs hash again, and with Keccak what only it hashes. One
program has four kinds of step, so that each kind reads proofs of the others:

- **A transfer** (the validity proof) is a chain of steps. Each spends some notes and states
  what the chain has spent so far (the chained nullifiers and the sum, under one tree root);
  the last one also makes the outputs and states the transfer:
  `(root, nullifiers, out_root, withdrawn)`. A note that a deposit made costs hashes; one that
  a transfer made costs reading that transfer's proof, a child of the step. With two children
  a step, the first step spends two such notes and each later one one more. Every step has
  one shape, so the published proof does not say how many steps there were (the nullifiers on
  chain say how many notes).
- **The history** (the root-transition proof) follows the chain the contract keeps, link by
  link, and appends each event to the tree. A link is
  `chain' = SHA-256(chain | kind | data)`: a deposit (`value | commitment`), a nullifier of a
  transfer, or a transfer's last nullifier with its `out_root`. `zkdsl_implem/sha256.py` is
  SHA-256 in the guest: a block is 126,467 cycles (and as many memory cells), a link two
  blocks, so a step follows one link after reading the previous step. It states
  `(chain, root, number of events, nullifiers of a transfer still to end)`. Anyone extends it
  from its last proof.
- **An exit** hands withdrawals to the contract. A step of it reads the history, or the exit
  so far, then a transfer under that root or one of its past, finds the transfer's event in
  the tree and leaves `(event index, withdrawn)` as an item; **a fold** step takes the item
  into a digest, `digest' = SHA-256(digest | index | withdrawn)` from `digest = chain`. The last
  fold states the digest itself (30 bits of each of its 8 words to a field element). A batch
  of withdrawals is a longer chain; the proof and what checks it stay the same.

The last fold's proof goes to the contract as XMSS aggregation does: `StepProgram::lift`
(`zkdsl_implem/lift_step.py`) lifts it, the terminal node reads the lift, and
`LeanVmGroupedTerminalVerifier.verify(program, proof)` checks the node. The lift passes on the
step's statement, and reduces the claim the chain carries of the step program with the one the
last proof leaves, so that the terminal node's check of the programs covers the whole chain.
For this the terminal node has a second mode
(`compile_terminal_statement_node_bytecode_for_fixed_shape_with_options`): its
`applicationRoot` is what its two lifted proofs state (one proof, twice), as it is, where XMSS
aggregation has the Poseidon hash of the two. The contract then compares `applicationRoot`
with the digest it computes itself.

The contract (`Zerc20.sol`):

- `deposit(value, commitment)` takes the token and adds a link. The commitment,
  `H(TAG_COMMIT, to, salt)`, says who may spend the note and not its value: the note is of
  whatever was deposited, so no deposit is lost to a commitment of another amount.
- `spend(nullifiers, outRoot, recipient, data, signatures)` checks no proof. A nullifier is
  a key (below), and each key signs the transfer; the contract marks the
  nullifiers used and adds the links. If the transfer withdraws, `recipient` is who is paid.
- `spendPaid(nullifiers, outRoot, payTo, payValue, deadline, data, signatures)` is a transfer
  that whoever sends it pays for: until `deadline` it lands as the sender pays `payValue` of
  the token to `payTo`, or not at all (below).
- `claim(anchor, payments, program, proof)` pays out: it computes the digest from a recent
  chain (one of the last 64) and the `(event index, value)` pairs, checks the proof of an
  exit for it under the pinned program id, and pays each event's recipient once. Anyone may
  call it, for any number of transfers; a payment already made is passed over, so that
  paying one of a batch first does not stop the batch.

**Selling a note to an agent** is a withdrawal that pays at once. The seller proves a
transfer that makes a note for the agent (and change, if any), hands the agent the proof, the
note and the signatures, and the agent, having checked them as any receiver does, sends
`spendPaid`: the transfer lands and the seller is paid in one transaction, from the agent's
balance. The seller sends no transaction and needs no gas. The agent then holds notes, which
it spends together, naming itself as the recipient, and claims with one proof:
`tests/zerc20.rs` spends notes of two transfers in one step. Next to a withdrawal by `spend`
and `claim`, this costs the agent's spending of the note (57,000 gas and a step of proving)
and its fee; what it buys is that the seller does not wait for a proof, and it is the agent
who waits for the batch to fill.
If the agent does not send it, the offer ends at `deadline` and the seller signs another, to
another agent or as a plain `spend`: a key signs 16 times. Until the deadline both
signatures stand, and whichever lands first spends the notes. Whoever sends a sale pays: if
someone else does in the agent's place, the agent has the note for nothing.

**Signatures** (`Xmss.sol`) are of a Merkle tree of 16 one-time keys, as XMSS is, in
parameters of this repository's own (not RFC 8391, and not reviewed); the nullifier is the
hash of the tree's root. A wallet keeps count of the one-time keys a note has signed with,
also for offers that never landed: one that signs twice lets others forge. A one-time key is
Winternitz chains with tweaked hashes (as WOTS-TW of SPHINCS+), 16-byte values so that a step
hashes one word with Keccak, and, in place of checksum chains, digits that must sum to a
target (the target-sum encoding of eprint 2025/055): the signer tries nonces until they do,
and a high target leaves the verifier few hashes. `test/Xmss.t.sol` measures the widths of a
digit over a 128-bit digest, at the highest target a signer reaches in 2^16 tries on average,
for a one-time key alone, and then what the tree adds:

| digit | chains | keys | signature | execution | calldata | total |
|---|---|---|---|---|---|---|
| 2 bits | 64 | 1 | 1,056 B | 19,751 | 16,668 | 36,419 |
| 3 bits | 43 | 1 | 720 B | 19,351 | 11,316 | 30,667 |
| 4 bits | 32 | 1 | 544 B | 22,881 | 8,476 | 31,357 |
| 5 bits (2^12 tries) | 26 | 1 | 448 B | 36,483 | 6,964 | 43,447 |
| 3 bits | 43 | 4 | 752 B | 19,815 | 11,816 | 31,631 |
| **3 bits** | 43 | **16** | 784 B | 20,279 | 12,316 | **32,595** |
| 3 bits | 43 | 64 | 816 B | 20,743 | 12,840 | 33,583 |

The contract uses 3 bits (43 chains, target 207) and 16 keys: a level of the tree is 480 gas.
Calldata is counted at 16 gas a non-zero byte; where it costs more, 4 bits is the cheaper
width.

What differs from the minimal spec:

- **A deposit commits to no value** (above). Anyone may then deposit to a commitment they
  have seen, in front of its owner's transaction or after it, and every copy is a note the
  owner can open, under one nullifier: the owner spends one of them and the others are lost,
  to whoever paid for them when the owner picks well. So a wallet spends, of the deposits
  with its commitment, the one of the highest value. The contract does not refuse copies:
  that would let a front-runner stop a deposit.

- **Outputs.** `out_root` is the tagged root of a Merkle tree of the notes, of whatever depth
  holds them (up to 2^13). A receiver keeps the path of their note.
- **A transfer states the tree's root, not the chain**, and reads no proof of the history:
  whoever receives a transfer checks the history's proof for that root, and an exit does for the
  contract. For that the leaf of an event is `H(TAG_LEAF, tx_leaf, the root before the event)`:
  the tree holds its own past roots, and a step checks that the root a transfer was proved
  under is one of them. Nothing on chain checks a transfer's proof at a spend, so this is what
  refuses notes made under a made-up root (`tests/zerc20.rs` tries it). The contract still
  keeps only the chain.
- **A withdrawal is a `spend` that names a recipient**, paid later by `claim`: there is no
  `withdraw` that checks a proof and pays at once. The exit's proof is about the chain that
  already holds the transfer, so the contract needs only the event's index and the amount,
  which is what keeps its hashing to SHA-256; and one proof pays any number of transfers of
  any senders. A withdrawal may make notes (change, a fee) like any transfer. A `spend` whose
  proof states a withdrawal but which names no recipient pays nothing out.
- **Hashes.** In proofs, Poseidon over KoalaBear (8 elements, 248 bits) with a tag chunk; on
  chain, a commitment and an `out_root` are those 8 elements as 4 bytes each, and a nullifier, any
  32 bytes there, is in proofs the Poseidon compression of its two halves. Amounts are 4 limbs
  of 16 bits. The chain starts from zero in every deployment.

Not done: encryption and where a transfer's proof is published (`spend` only has the keys
sign a `data` word for them; a step's proof is 305 KB, more than a transaction holds), and an
argument for the soundness of a chain of unbounded depth. The lift is not padded to one shape:
its program id was the same over two runs, but nothing enforces it. The SHA-256 of the guest
is written plainly (bits, and table lookups for the three-input functions), not tuned.

The terminal node wants the program whose lift it reads to have 2^18 instructions, twice the
lift's: the step program has 88,000, so it is padded with instructions that never run
(`BYTECODE_PAD_PLACEHOLDER`, `zerc20::CONSTANTS`).

`tests/zerc20.rs` at 100 bits, rate 1/2, tree depth 32, shape 2^20 `[19, 18, 15]`, natively on
14 cores:

| step | cycles | time |
|---|---|---|
| transfer: 2 notes of deposits | 2,705 | 2.3 s |
| transfer: previous step + 1 note of a deposit, 3 outputs | 204,800 | 1.9 s |
| transfer: 2 notes of a transfer | 408,765 | 1.9 s |
| transfer: previous step + 1 note of a transfer, 1 output, a withdrawal | 406,816 | 1.9 s |
| transfer: the change of that withdrawal, withdrawn | 205,422 | 2.2 s |
| transfer: 2 notes of two transfers, withdrawn | 408,827 | 2.2 s |
| history: 2 links | 504,963 | 1.9 s |
| history: previous step + 1 link | 455,303 to 458,342 | 1.6 to 2.3 s |
| exit: the history + a transfer | 406,268 | 2.3 s |
| exit: a fold | 329,351 | 1.8 s |

The proof of a step is 305 KB. Reading a child is 200,000 cycles and a table holds 2^19, so
the history costs a step, about 2 s, per link: per deposit, and per note a transfer spends.
With Poseidon for the chain a step followed hundreds of events (1,200 cycles each); that is
what a contract without Poseidon costs. The two-child steps use nearly all of the 2^20 memory
cells.

```sh
cd prover
./target/release/xmss-terminal zerc20 20,19,18,15 profiles/upstream_100_zk.json ../verifier
(cd ../verifier && forge test --match-contract Zerc20Test -vv)
```

proves a withdrawal from two deposits to the calldata (a transfer, the history in three steps,
an exit and its fold, then the lift in 7 to 8 s at rate 1/16, and the terminal node in 10 to
19 s at rate 1/64; the process peaks at 16 to 17 GiB), writes what happened on chain next to
it, and has the contract replay it: two deposits, the transfer signed by its two keys, and the
payout. Gas as transactions (the 21,000 and the calldata included):

| call | gas |
|---|---|
| `deposit` | 73,241 (124,504 for the first) |
| `spend` of 1 note, naming a recipient | 136,872, and 57,039 more per note (`testSpendPerNote`) |
| `spendPaid` of 1 note, with the test's token | 148,378 |
| `claim` of 1 payment | 8,114,432, of which the verifier executes 6,460,216 |

The proof is 102,276 bytes of calldata (it varies by a kilobyte or two between runs), under
the program id `0x6b81…1a6b`.

**In a browser.** What a wallet must run itself is the proof of a transfer, which reads the
notes' secrets, and the checks of a receiver: the proof of the transfer that made a note, and
the history's proof for the root that transfer states. `web/zerc20.html` runs those in a tab
(`zerc20_wallet` in `prover/src/lib.rs`): Alice spends three deposits in two steps and makes
three notes; Bob checks her proof and the history's; Bob spends the three in two steps, each
reading her proof, and withdraws with change; that proof is checked. The history's proof is of
public data and a server's work, like the exit, the lift and the terminal node (the last two
do not fit wasm32); the tab makes the history's here only to have one to check. At 100 bits,
rate 1/2:

| | native, 14 cores | wasm in Node, 8 threads | wasm in Chrome 158, 14 threads |
|---|---|---|---|
| the step program, compiled once | 2.5 s | 3.9 s | 3.9 s |
| a transfer's step, no proof read | 1.7 s | 6.0 s | 3.8 s |
| a transfer's step, 1 proof read | 2.0 s | 5.3 s | 5.6 s |
| a transfer's step, 2 proofs read | 2.1 to 2.6 s | 6.5 to 7.6 s | 3.9 to 4.8 s |
| a history step | 2.0 s | 5.4 to 5.9 s | 4.0 to 5.3 s |
| checking a proof | 0.05 s | 0.08 s | 0.08 s |
| the whole run (6 proofs, 3 checks) | | 44 to 46 s | 35 s |
| memory at peak | 3.6 GiB | 2.4 GiB | 2.4 GiB |

```sh
cd prover
./target/release/xmss-terminal wallet 20,19,18,15 profiles/upstream_100_zk.json  # native
node run-node.mjs zerc20 20,19,18,15 profiles/upstream_100_zk.json 8             # wasm
node web/serve.mjs                                # then http://127.0.0.1:8080/web/zerc20.html
```

The notes and keys of the page are fixed test values: it has no wallet state, signs nothing
and talks to no chain. Seven of seven runs in Node on 8 threads and one in headless Chrome
went through: the crash of the stand-in rule's steps (above) did not show, and is still not
explained.

### Changes to leanVM

`leanvm/` is [Client-Side-Proving/leanVM](https://github.com/Client-Side-Proving/leanVM) at
`fb0909d0dc3ab4cffd1910c065998effd44a5ee3` (branch `recursive-verifier`, Apache-2.0) without
`crates/spartan_whir_guest`, plus:

- `rec_aggregation`: `aggregate_raw_xmss_with_profile` (aggregation under an explicit WHIR
  profile) and `SingleMessageInfo::public_input`.
- `fiat-shamir`: `Proof::merkle_paths`; `KeccakGrindJob` and `KECCAK_GRINDER`, the hook for an
  external proof-of-work solver.
  The CPU search now starts from the absorbed sponge state instead of rehashing the input.
- wasm32 support: `system-info` (thread count set by the host, memory size), `parallel`
  (`run_worker`), `zk-alloc` (no mmap), `whir` (64-bit domain sizes), `xmss`, a timer that
  does not use `Instant`, and the simd128 field backend with its differential tests.
- `sub_protocols`: a shift that underflowed with the scalar field packing.
- `whir`: hiding WHIR (`zk.rs`); `sub_protocols`: masking of the proof before the opening
  (`zk_pads.rs`); `lean_prover`: the profile flags `zk_whir` and `zk_piop`;
  `rec_aggregation`: the guest verifiers of both, chosen when the lift is compiled.
- `rec_aggregation`: the step of a chain of masked proofs (`pcd_step.py`, `pcd_info.py`, `pcd.rs`), its lift (`lift_step.py`) and two rules for it (`pcd_hash.py`; `zerc20.py`, `zerc20.rs`, with SHA-256 in the guest, `sha256.py`); a terminal node whose application root is its children's statement (`binary_node.py`, off by default: the XMSS program id is unchanged).

## Origin and license

`verifier/src`, `verifier/test/ref/src`, the end-to-end test and `verifier/testdata` come
from [privacy-ethereum/sol-spartan-whir](https://github.com/privacy-ethereum/sol-spartan-whir)
at commit `b82359ec98e1e3c9f6f39ebf984e7aefb0eeb9be` (MIT). `tools/verifier-gas/mkproj.py`
extracted them: it copies the import closure of the terminal verifier test.
`diff -r verifier/test/ref/src verifier/src` shows every change made here.
In `verifier/testdata/leanvm_terminal`, `proof.abi` is upstream's; `program.abi` holds the
constants of upstream's generated contract `LeanVmGroupedTerminal_KeccakPow28T6`, which is
gone, and `calldata.bin` is the two encoded for `verify`.

`verifier/lib/forge-std` is the `src/` directory of forge-std 1.17.0 (MIT).
