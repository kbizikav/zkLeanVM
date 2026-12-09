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
- **Terminal layer (Keccak)** switches to Keccak Merkle trees and grouped LogUp so Ethereum can verify the proof in a transaction of ~8.0M–9.2M gas.
- **Universal Solidity verifier (`LeanVmGroupedTerminalVerifier`)** takes the verifying key (`Program`) as an argument to `verify(program, proof)` and returns `programId = keccak256(abi.encode(program))`. One deployment verifies any program; callers must check `programId` and `proof.applicationRoot` against expected values.

## Repository Layout

| Path | Description |
|---|---|
| `leanvm/` | Forked leanVM with WASM/SIMD support, ZK masking (`zk_whir` / `zk_piop`), recursive PCD (`rec_aggregation`), XMSS signature aggregation (`xmss_aggregation`), and a SHA-256 guest |
| `terminal/` | Lift and terminal node over a proof, the calldata of the Solidity verifier, and the WebAssembly allocator and thread pool |
| `prover/` | Native and WebAssembly prover, XMSS signature aggregation demo, browser UI (`web/`), and WHIR profiles |
| `verifier/` | Foundry project for the split Solidity terminal verifier and differential/end-to-end tests |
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

To stay within Ethereum's 24 KB contract size limit (EIP-170), verification is split across 4 contracts: `LeanVmGroupedTerminalVerifier`, `LeanVmExecutionClaims`, `LeanVmConstraints`, and `LeanVmWhirRounds`.

Build and deploy with `FOUNDRY_PROFILE=deploy` (strips revert strings; requires `forge` 1.10+):

```sh
cd verifier
FOUNDRY_PROFILE=deploy forge script script/TerminalDemo.s.sol:Deploy \
  --rpc-url <sepolia-rpc> --private-key <key> --broadcast
```

## Prover Profiles

Profiles (`prover/profiles/*.json`) set the WHIR parameters and padded table sizes (`min_table_logs`). Browser proving is constrained by wasm32's 4 GiB memory limit, and on-chain submission by the 128 KB transaction size cap.

| Profile | Security | Calldata | Tx Gas | Browser-ready | Notes |
|---|---|---|---|---|---|
| `upstream_100` | 100-bit | ~102 KB | ~8.0M | No (~9 GiB) | Native proving |
| `upstream_100_zk` | 100-bit | ~100 KB | ~8.0M | App layer only (~0.6 GiB) | ZK app proof in tab; server wraps lift + terminal |
| `demo_90_n3` | 90-bit | ~122 KB | ~9.0M | Yes (~3.3 GiB) | Full 3-layer proof in browser |
| `demo_90_n3_g24` | 90-bit | ~128 KB | ~9.2M | Yes | Faster browser proving (24-bit PoW vs 28-bit) |

Only `upstream_100_zk` enables zero-knowledge masking. See [`leanvm/SECURITY_ACCOUNTING.md`](leanvm/SECURITY_ACCOUNTING.md) for security parameter details.

## Zero-Knowledge & Recursive Proofs

- **Zero-knowledge application layer (`zk_whir` + `zk_piop`):** Combines hiding WHIR ([`leanvm/crates/whir/src/zk.rs`](leanvm/crates/whir/src/zk.rs)) with random polynomial padding and Libra sumcheck masking ([`leanvm/crates/sub_protocols/src/zk_pads.rs`](leanvm/crates/sub_protocols/src/zk_pads.rs)). The Merkle leaves of the hiding opening are salted. Table heights and the memory size (pad the former with `min_table_logs`; a `StepProgram` pads both to its shape), public inputs, and the program remain public by design.
- **Recursive chains (`rec_aggregation::StepProgram`):** Proves fixed-shape steps that verify child proofs of themselves with custom guest rules (including a SHA-256 guest for EVM compatibility). The last proofs of two chains, each of its own step program, that state the same thing wrap via one lift + a terminal node over both into Solidity calldata (`step_calldata` in `terminal/src/lib.rs`, ~102 KB / ~8.0M tx gas, of which the verifier executes ~6.5M): the program a proof is checked against is of the two as a pair, so one of them is replaced while the proofs of the other stay readable. A step proves in a browser tab within ~1.5 GiB of wasm memory (`node run-node.mjs pcd 20,19,18,15 2 profiles/upstream_100_zk.json 2`). Built as the proving backend for `zerc20v3`.

**Known limitations:**
- Multi-threaded WASM PCD runs at 8 threads intermittently hit an out-of-bounds memory error (2 threads is stable).
- The lift of a recursive step is not yet enforced to pad to a single fixed shape.
- Soundness for unbounded-depth recursive chains has not been analyzed.

## Upstream & License

- `leanvm/` is forked from [Client-Side-Proving/leanVM](https://github.com/Client-Side-Proving/leanVM) (`recursive-verifier`, Apache-2.0).
- `verifier/` is adapted from [privacy-ethereum/sol-spartan-whir](https://github.com/privacy-ethereum/sol-spartan-whir) (MIT) and bundles `forge-std` (MIT).
