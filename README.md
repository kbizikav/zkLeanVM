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

`LeanVmGroupedTerminal_KeccakPow28T6.verifyGroupedLogupV1(Proof)` verifies one leanVM root
proof. It does not depend on the program proved inside the recursion.

Needs [Foundry](https://getfoundry.sh) (`forge`, `anvil`) and Python 3 (standard library only).

```sh
cd verifier && forge test          # 44 tests
tools/verifier-gas/measure.sh      # tests, deployable build, gas of one real transaction
```

`measure.sh` runs forge with `--offline`, so solc 0.8.28 must already be installed (any
earlier `forge build` does that). `FUZZ_RUNS=1000 tools/verifier-gas/measure.sh` fuzzes harder.

There are two build profiles in `verifier/foundry.toml`. The default one keeps revert
reasons, because tests check them. `FOUNDRY_PROFILE=deploy` strips them and enforces the
65,536-byte runtime limit; that build is the one measured and the one to deploy.

| | transaction gas | execution gas | runtime |
|---|---|---|---|
| upstream `b82359e` | 10,032,238 | 8,493,002 | 59,014 B |
| this repository | 7,788,363 | 6,249,127 | 55,473 B |

Both rows are one Cancun transaction on a local anvil, measured by `txgas.py`. The proof is
99,044 bytes of calldata (1,518,236 gas). The proof format is unchanged from upstream.

The runtime exceeds the 24,576 bytes of EIP-170. Deployment relies on the 64 KiB limit of
EIP-7954 (Glamsterdam); the plan is to test on Sepolia.

### Where the gas goes

```sh
A=$PWD/verifier/out-deploy/LeanVmGroupedTerminal_KeccakPow28T6.sol/LeanVmGroupedTerminal_KeccakPow28T6.json
C=$PWD/verifier/testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/calldata.bin

# Gas per source function, from an opcode trace of the deployed build.
# Name functions at the end for opcode counts and per-line gas.
python3 tools/verifier-gas/profile.py $A $C $PWD/verifier [function ...]

# Gas per verifier phase (spec_all.py) or free memory pointer per phase (spec_mem.py).
# Works on a copy of the project with gasleft() probes inserted.
python3 tools/verifier-gas/probe.py $PWD/verifier <scratch dir> tools/verifier-gas/spec_all.py
```

`profile.py` leaves the code untouched, so prefer its numbers; the probes shift costs a little.

### Tests

`test/LeanVmGroupedTerminal_KeccakPow28T6.t.sol` is the upstream end-to-end suite: one
accepted proof and a set of corrupted proofs that must be rejected. The `*Diff.t.sol` suites
fuzz each rewritten routine against the unmodified upstream sources kept in `test/ref/src/`.
`txgas.py` also checks that the deployable build rejects a corrupted proof.

## XMSS aggregation in the browser

`prover/` proves that a set of XMSS (hash-based) signatures on one message is valid, in a form
the terminal verifier accepts. The chain is: leanVM's aggregation proof (Poseidon), a lift
proof, then one terminal node (Keccak Merkle trees, grouped LogUp). The same Rust code runs
natively and as WebAssembly; `src/export.rs` writes the calldata and the Solidity contract
that pins the three programs and the terminal WHIR parameters.

```sh
cd prover
cargo run --release -- 4 profiles/demo_90_n3.json ../verifier   # native: also writes the contract and calldata
(cd ../verifier && forge test --match-contract XmssTerminal)    # the verifier accepts that proof

./build-wasm.sh                                       # wasm threads into pkg/ (wasm-pack, rust-src)
node run-node.mjs 4 profiles/demo_90_n3.json 8 [dir]  # the wasm prover on 8 threads, as in a browser
node web/gpu-grind.test.mjs                           # grinding protocol, on a CPU copy of the shader
node web/serve.mjs                                    # the demo page, http://127.0.0.1:8080/web/
```

The page (`web/`) proves in the tab and sends the proof to `XmssDemo.submit` on Sepolia through
the browser wallet. Deploy that contract first and paste its address into the page:

```sh
cd verifier && FOUNDRY_PROFILE=deploy forge create src/XmssDemo.sol:XmssDemo \
    --rpc-url <sepolia rpc> --private-key <key> --broadcast
```

### Profiles

A profile (`prover/profiles/*.json`) fixes the WHIR parameters of the three layers and the table
heights the aggregation is padded to (`min_table_logs`). Together with the programs these
decide the contract, so one deployment serves one profile. `[13, 8, 11]` fits up to 8 signatures.

| profile | security | terminal rate | calldata | transaction gas | fits a browser |
|---|---|---|---|---|---|
| `upstream_100` | 100 bit | 1/64 | 98,340 B | 7,746,555 | no: 2 GiB allocations |
| `demo_90_n2` | 90 bit | 1/4 | 148,612 B | 10,101,450 | yes, but over the 128 KB transaction size limit of geth |
| `demo_90_n3` | 90 bit | 1/8 | 118,340 B | 8,717,741 | yes |
| `demo_90_n3_g24` | 90 bit | 1/8 | 125,476 B | 9,015,375 | yes |

`demo_90_n3_g24` lowers the terminal node's proof-of-work from 28 to 24 bits and pays with a
few more queries: 16 times less searching, but calldata 5.6 KB below the transaction size limit.

Constraints behind this: wasm32 addresses 4 GiB; a transaction must stay under 128 KB and
2^24 gas; the terminal verifier needs the programs to have sizes 2^18, 2^17, 2^17.
`XmssDemo.submit` costs 8,777,421 gas with `demo_90_n3`.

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
  transcription passes `gpu-grind.test.mjs`, but it has not been run on a GPU yet, and neither
  has the page in a browser.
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

`verifier/lib/forge-std` is the `src/` directory of forge-std 1.17.0 (MIT).
