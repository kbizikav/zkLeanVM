# zkLeanVM

A fork of [leanVM](https://github.com/Client-Side-Proving/leanVM) (KoalaBear + WHIR) extended with zero-knowledge proving, recursive proof chains (PCD), WebAssembly/browser support, and an on-chain Solidity verifier.

> [!WARNING]
> The zero-knowledge masking construction is custom to this repository and has not been audited or externally reviewed. Do not use it to protect real value.

## How It Works

Proofs move through a 3-layer pipeline before reaching Ethereum:

```text
Application / Recursive Step        Lift                Terminal Node            Ethereum
(Poseidon, optional ZK, WASM)  ──▶  (Poseidon)   ──▶    (Keccak, grouped)  ──▶   Solidity Verifier
```

- **Inner layers (Poseidon)** are fast to recurse and small enough for client-side proving in a browser tab.
- **Terminal layer (Keccak)** uses Keccak Merkle trees and grouped LogUp. The two bundled proof fixtures use about 5.90M and 6.63M gas per verification transaction. See the [optimization notes](OPTIMIZATION.md) ([日本語](OPTIMIZATION.ja.md)) for the original measurements and limitations.
- **Universal Solidity verifier (`LeanVmGroupedTerminalVerifier`)** takes the verifying key (`Program`) as an argument to `verify(program, proof)` and returns `programId = keccak256(abi.encode(program))`. One deployment verifies any program; callers must check `programId` and `proof.applicationRoot` against expected values.

## Repository Layout

| Path | Description |
|---|---|
| `leanvm/` | Forked leanVM with WASM/SIMD support, ZK masking (`zk`), recursive PCD (`rec_aggregation`), XMSS signature aggregation (`xmss_aggregation`), and a SHA-256 guest |
| `terminal/` | Lift and terminal node over a proof, the calldata of the Solidity verifier, and the WebAssembly allocator and thread pool |
| `prover/` | Native and WebAssembly prover, XMSS signature aggregation demo, browser UI (`web/`), and WHIR profiles |
| `verifier/` | Foundry project for the split Solidity terminal verifier and differential/end-to-end tests |
| [`formal/`](formal/README.md) | Lean 4 statements, proofs, executable extractors, and checks against Rust, Solidity and optimized Yul |
| `tools/verifier-gas/` | Scripts for measuring and profiling verifier transaction gas |

## Quick Start

**Prerequisites:** Rust, [Foundry](https://getfoundry.sh) (`forge`, `anvil`), Node.js (for WASM/web), Python 3 (for gas scripts).

### 1. Run verifier tests and gas benchmark

```sh
cd verifier && forge test
../tools/verifier-gas/measure.sh   # deployable build + transaction gas on local anvil
```

### 2. Prove and verify natively (XMSS aggregation)

```sh
cd prover
cargo run --release -- 4 profiles/demo_90_n3.json ../verifier
(cd ../verifier && forge test --match-contract TerminalDemo -vv)
```

### 3. Run in WebAssembly / Browser

```sh
cd prover
./build-wasm.sh                                  # requires wasm-pack and rust-src
node run-node.mjs 4 profiles/demo_90_n3.json 8   # run WASM prover on 8 threads in Node.js
node web/serve.mjs                               # start browser demo at http://127.0.0.1:8080/web/
```

The browser demo uses cross-origin isolation for WASM threads (set by `web/serve.mjs`) and optional WebGPU PoW grinding (`web/gpu-grind.js`).

To submit proofs to a pre-deployed Sepolia verifier, open:
`http://127.0.0.1:8080/web/?verifier=0x5980531C582B0354Db3Bd56f1Fa0BC7C53591651`

## Verifier Deployment

Verification uses `LeanVmGroupedTerminalVerifier` and three helper contracts to stay within the EIP-170 runtime size limit. The demo script deploys `TerminalDemo` as the entry point. It inherits `verify` and adds `submit`, which emits a `Verified` event.

With Forge 1.10+, build the deployable contracts first. The deploy profile strips revert strings, selects optimizer runs per contract and skips scripts and tests. Run the script under the default profile so it loads the creation code from `out-deploy`.

```sh
cd verifier
FOUNDRY_PROFILE=deploy forge build
forge script script/TerminalDemo.s.sol:Deploy \
  --rpc-url <sepolia-rpc> --private-key <key> --broadcast
```

Check runtime sizes after any compiler or source change. With solc 0.8.28 the deploy profile produces the following runtime sizes.

| Contract | Bytes | Bytes below the 24,576-byte limit |
| --- | ---: | ---: |
| `LeanVmGroupedTerminalVerifier` | 21,298 | 3,278 |
| `TerminalDemo` (demo entry point) | 21,382 | 3,194 |
| `LeanVmConstraints` | 24,512 | 64 |
| `LeanVmExecutionClaims` | 17,812 | 6,764 |
| `LeanVmWhirRounds` | 24,217 | 359 |

Projects compiling the Solidity sources directly should carry over the optimizer settings in [foundry.toml](verifier/foundry.toml). In the zERC20 v3 integration, solc 0.8.39 needed the custom Yul optimizer steps to avoid a stack-too-deep error.

## Formal Verification

Start with the [Lean 4 proof guide](formal/README.md) for the assumptions and reproduction steps. From the repository root, run all five checks with Lean, Python 3, Cargo, and Foundry installed.

```sh
./formal/check-all.sh lean vectors guest solidity evm
```

- [One masked execution](formal/Extraction.md) has an executable extractor that runs the prover once in the random-permutation model.
- [One-level extraction](formal/OneLevel.md) uses two query logs. A successful return certifies one Node and both Lift executions. The failure bound includes a gap between fixed and ideal permutations. [Deeper recursion](formal/Recursion.md) requires evidence for the selected execution and its descendants.
- [Solidity acceptance](formal/Solidity.md) implies Lean terminal acceptance for the selected program in the source model. The proof reconstructs the paths from the same calldata. It trusts the compiler, the source translation and the specified behavior of low-level operations. [Optimized Yul proofs](formal/Evm.md) cover individual functions and blocks. A proof from deployed bytecode remains open.

## Prover Profiles

Profiles (`prover/profiles/*.json`) set the WHIR parameters and padded table sizes (`min_table_logs`). The WHIR target is the profile's `security_bits` setting. An end-to-end bound also depends on the model, query budget, and recursive composition.

Browser proving is constrained by wasm32's 4 GiB memory limit, and on-chain submission by the 128 KB transaction size cap.

| Profile | WHIR target | Calldata | Tx Gas | Browser-ready | Notes |
|---|---|---|---|---|---|
| `upstream_100` | 100-bit | ~102 KB | ~5.9M | No (~9 GiB) | Native proving |
| `upstream_100_zk` | 100-bit | ~102 KB | ~5.9M | App layer only (~0.6 GiB) | ZK app proof in tab, server wraps lift + terminal |
| `demo_90_n3` | 90-bit | ~122 KB | ~6.6M | Yes (~3.3 GiB) | Full 3-layer proof in browser |
| `demo_90_n3_g24` | 90-bit | ~128 KB | ~6.9M | Yes | Faster browser proving (24-bit PoW vs 28-bit) |

Only `upstream_100_zk` sets `"zk": true` in `direct`. This enables both execution masking and hiding WHIR openings. Omission defaults to `false`. PCD steps and the private WASM entry points require `direct.zk` to be true. The standard lift and terminal profiles remain plain. See [`leanvm/SECURITY_ACCOUNTING.md`](leanvm/SECURITY_ACCOUNTING.md) for security parameter details.

Update the prover and WASM before switching profiles. Older clients can silently ignore `zk` and produce plain proofs. The new reader accepts legacy JSON when `zk_whir` and `zk_piop` are both present and equal. It rejects partial, conflicting, and mixed settings. Regenerate binary profiles because the two booleans are now one.

## Zero-Knowledge & Recursive Proofs

- **The application layer** combines [hiding WHIR](leanvm/crates/whir/src/zk.rs) with [random polynomial padding and Libra sumcheck masking](leanvm/crates/sub_protocols/src/zk_pads.rs) when `zk` is enabled. The Merkle leaves of the hiding opening are salted. Table heights, memory size, public inputs, and the program remain public. Use `min_table_logs` to pad table heights. A `StepProgram` pads both tables and memory to its fixed shape.
- **Recursive chains** use `rec_aggregation::StepProgram` for fixed-shape steps with custom guest rules, including SHA-256 for EVM compatibility. Each step verifies child proofs of its own program. When two chains agree on a statement, `step_calldata` in `terminal/src/lib.rs` wraps their final proofs with a lift and a terminal node. The verifier binds both programs as a pair, so one can change while proofs of the other remain readable. In a local `zerc20v3` exit, the verification transaction used ~102 KB of calldata and ~5.9M gas, including ~4.3M for execution. A step fits in ~1.5 GiB of WASM memory (`node run-node.mjs pcd 20,19,18,15 2 profiles/upstream_100_zk.json 2`).

Each PCD parent uses a fresh private nonce in the existing claim-count block before sampling the reduction challenge. Reusing a prepared witness repeats its public claim, so call `prepare` afresh for each proof. Recompile step programs and update their pinned IDs together. Old proofs need the original program for verification.

**Known limitations:**
- Multi-threaded WASM PCD runs at 8 threads intermittently hit an out-of-bounds memory error (2 threads is stable).
- The lift of a recursive step is not yet enforced to pad to a single fixed shape.
- For arbitrary-depth chains, the [recursive argument](formal/Recursion.md) still needs a bound on the probability that evidence for a descendant is missing.

## Upstream & License

- `leanvm/` is forked from [Client-Side-Proving/leanVM](https://github.com/Client-Side-Proving/leanVM) (`recursive-verifier`, Apache-2.0).
- `verifier/` is adapted from [privacy-ethereum/sol-spartan-whir](https://github.com/privacy-ethereum/sol-spartan-whir) (MIT) and bundles `forge-std` (MIT).
