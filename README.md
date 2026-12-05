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
cd verifier && forge test          # 46 tests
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
