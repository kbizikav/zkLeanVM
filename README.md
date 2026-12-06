# zkLeanVM

leanVM (KoalaBear, WHIR) with zero-knowledge proofs, chains of proofs that read themselves,
and a Solidity verifier for what comes out: a proof is verified recursively inside leanVM, and
the resulting root proof is checked on chain by a terminal verifier.

**The masking that makes the proofs zero knowledge is this repository's own construction and
has had no outside review.**

| Path | Contents |
|---|---|
| `verifier/` | Foundry project: the leanVM grouped terminal verifier and its tests |
| `tools/verifier-gas/` | Gas measurement and profiling scripts for the verifier |
| `leanvm/` | The leanVM fork the proofs come from: builds for WebAssembly, masks its proofs, and proves steps of a chain |
| `prover/` | XMSS signature aggregation proved natively or in a browser, for that verifier |

## Verifier

A terminal proof is checked against a *program*: the commitment to the three leanVM programs
(application, lift, terminal node), their layout, and the WHIR parameters. It is the verifying
key, about 90 words, and it is an argument rather than a generated contract:

`LeanVmGroupedTerminalVerifier.verify(Program, Proof)` reverts unless the proof is valid for
the program, and returns `programId = keccak256(abi.encode(program))`. One deployment verifies
every program and profile. A caller must compare `programId` with the one it expects, as it
does `proof.applicationRoot`: a valid proof of a program nobody vetted proves nothing, since
the program also carries the WHIR parameters.

The verification runs in four contracts, because one would exceed the 24,576 bytes of EIP-170:

| contract | role |
|---|---|
| `LeanVmGroupedTerminalVerifier` | public inputs, the statements, the final check |
| `LeanVmExecutionClaims` | first half: reads the transcript down to the claimed evaluations |
| `LeanVmConstraints` | the AIR and LogUp constraint polynomial |
| `LeanVmWhirRounds` | WHIR sumcheck and query rounds: Merkle paths, folding |

Needs [Foundry](https://getfoundry.sh) (`forge`, `anvil`) and Python 3 (standard library only).

```sh
cd verifier && forge test
tools/verifier-gas/measure.sh      # tests, deployable build, gas of one real transaction
```

`FOUNDRY_PROFILE=deploy` strips revert reasons; that build is the one measured and the one to
deploy. Verifying the upstream fixture (99,044 bytes of proof, 2,912 of program) costs
7,988,906 gas as one Cancun transaction, against 10,032,238 for upstream's single contract.
`tools/verifier-gas/profile.py` gives gas per source function and `probe.py` gas per phase;
usage is at the top of each.

The tests are upstream's end-to-end suite (one accepted proof, corrupted proofs that must be
rejected), `TerminalDemo.t.sol` (two programs on one deployment, the prover's calldata as it
is), and the `*Diff.t.sol` suites, which fuzz each rewritten routine against the unmodified
upstream sources in `test/ref/src/`.

## XMSS aggregation in the browser

`prover/` proves that a set of XMSS (hash-based) signatures on one message is valid, in a form
the terminal verifier accepts. The chain is: leanVM's aggregation proof (Poseidon), a lift
proof, then one terminal node (Keccak Merkle trees, grouped LogUp). The same Rust code runs
natively and as WebAssembly, and encodes the result as calldata of `verify(program, proof)`.

```sh
cd prover
cargo run --release -- 4 profiles/demo_90_n3.json ../verifier   # native: also writes the calldata
(cd ../verifier && forge test --match-contract TerminalDemo -vv)  # the verifier accepts it; prints programId

./build-wasm.sh                                       # wasm threads into pkg/ (wasm-pack, rust-src)
node run-node.mjs 4 profiles/demo_90_n3.json 8 [dir]  # the wasm prover on 8 threads, as in a browser
node web/serve.mjs                                    # the demo page and its prover, http://127.0.0.1:8080/web/
```

The page (`web/`) gets a proof and sends it with the program to `TerminalDemo.submit` on
Sepolia. By default the server proves (`POST /prove?count=N`, the native prover under
`upstream_100`); the tab can prove instead at 90 bits (`demo_90_n3`). The page signs the
transaction itself with a key it makes and keeps in the browser, to be funded with a little
Sepolia ETH: a browser wallet refuses a request of this size.

Deploying takes four transactions and forge 1.10 or later:

```sh
cd verifier && FOUNDRY_PROFILE=deploy forge script script/TerminalDemo.s.sol:Deploy \
    --rpc-url <sepolia rpc> --private-key <key> --broadcast
```

A deployment on Sepolia with sources verified on Etherscan, which
`http://127.0.0.1:8080/web/?verifier=0x5980531C582B0354Db3Bd56f1Fa0BC7C53591651` uses:

| contract | Sepolia address |
|---|---|
| `TerminalDemo` | `0x5980531C582B0354Db3Bd56f1Fa0BC7C53591651` |
| `LeanVmExecutionClaims` | `0x59dC215c564Fc05E5A83205027DA4ebAd9560f2C` |
| `LeanVmConstraints` | `0x203076D97B40d3aF59A8d0F6AFA490D96436A67f` |
| `LeanVmWhirRounds` | `0x9ED2A4cf552ec23174DC8E9551259d8B88b1f5c0` |

### Profiles

A profile (`prover/profiles/*.json`) fixes the WHIR parameters of the three layers and the
table heights the aggregation is padded to (`min_table_logs`; `[13, 8, 11]` fits up to 8
signatures). Together with the programs it decides the program a proof is checked against.

| profile | security | terminal rate | calldata | transaction gas | fits a browser |
|---|---|---|---|---|---|
| `upstream_100` | 100 bit | 1/64 | 100,772 B | 7,930,807 | no: 10.8 GiB at peak |
| `demo_90_n2` | 90 bit | 1/4 | 148,612 B | 10,101,450 | yes, but over the 128 KB transaction size limit of geth |
| `demo_90_n3` | 90 bit | 1/8 | 121,252 B | 8,931,704 | yes |
| `demo_90_n3_g24` | 90 bit | 1/8 | 128,388 B | 9,234,390 | yes; 24 bits of proof-of-work instead of 28 |
| `upstream_100_zk` | 100 bit | 1/64 | 101,892 B | | no; the application layer is masked (below) |

The security level is the parameter each layer's WHIR queries are derived from, under the
Johnson bound and counting the proof-of-work; `leanvm/SECURITY_ACCOUNTING.md` has the composed
error. The constraints behind the table: wasm32 addresses 4 GiB, and a transaction must stay
under 128 KB and 2^24 gas.

8 signatures on a 14-core Apple Silicon machine: 28 s natively with `upstream_100`, about 25 s
natively and 60 s in wasm (12 threads, 3.2 GiB) with `demo_90_n3`, 24 s in wasm with
`demo_90_n3_g24`.

In wasm the host starts one worker per thread on a shared memory, so the page must be
cross-origin isolated (`web/serve.mjs` sets the headers). The field has a simd128 backend, and
the terminal node's Keccak proof-of-work can run in a WebGPU compute shader
(`web/gpu-grind.js`), with the CPU as fallback.

Except with `upstream_100_zk`, none of the three layers is zero knowledge: a proof may leak
parts of the signatures it was made from, which are public here.

## Zero-knowledge application layer (an unreviewed construction)

`upstream_100_zk` is `upstream_100` with `"zk_whir": true` and `"zk_piop": true` on the
application layer. The terminal node and the contracts do not change; the lift is another
program, so `programId` differs.

- `zk_whir`: the aggregation's polynomial commitment is opened with hiding WHIR (eprint
  2026/391; `leanvm/crates/whir/src/zk.rs`). Alone it is not zero knowledge: the rest of the
  proof still sends values that depend on the witness.
- `zk_piop` masks those (`leanvm/crates/sub_protocols/src/zk_pads.rs`): random pads in the
  last cells of the committed polynomial, Libra's masking on every sumcheck, and the
  verifier's checks turned into linear forms over the pads that the hiding opening proves.

The lift verifies both in the guest (`zkdsl_implem/zk_whir.py`, `zk_piop.py`).

With both flags, two application proofs of one statement share only the five public sizes they
start with (`lean_prover/tests/zk_whir_execution.rs`), and the lift and the terminal node see
nothing but that proof. Still:

- The masking is this repository's own composition of known techniques. It has had no outside
  review, and its soundness and zero-knowledge arguments are the comments in `zk_pads.rs`,
  not a written proof. Do not put value behind it before someone else has checked it.
- The soundness analysis of hiding WHIR is the reference implementation's and was not
  re-derived here. The layout of the mask codes and the last sumcheck on the revealed message
  differ from the paper and are argued in the code only.
- Public by design: the table heights (pad them with `min_table_logs`), the public input, and
  the program.
- Whoever runs the application prover sees the witness. The page therefore proves the
  application layer in the tab (2.3 s, 0.67 GiB) and posts the proof to `POST /wrap`, where the
  server proves the lift and the terminal node, whose memory does not fit wasm32.

## A chain of zero-knowledge proofs

`rec_aggregation::StepProgram` (`zkdsl_implem/pcd_step.py`, `src/pcd.rs`) is a program that
reads up to `max_children` masked proofs of itself and is proved masked: one step of
proof-carrying data. Every step is padded to one shape, so the shape says nothing of what a
step did, and whoever receives the last proof compares the capacity and the carried bytecode
claim with the program (`StepProgram::verify`).

What a step states, given what its children state, is the rule of an application: a guest
module named at `StepProgram::compile`, in this repository or given as source from another.
`pcd_hash.py` is a stand-in; `tests/pcd_step.rs` proves with it. SHA-256 is available in the
guest (`zkdsl_implem/sha256.py`, 126,467 cycles a block) for statements that a contract
computes again without Poseidon.

A step over two proofs at 100 bits and rate 1/2 takes 2.0 s and 3.0 GiB natively on 14 cores,
with a 314 KB proof; in wasm (`node run-node.mjs pcd 20,19,18,15 2
profiles/upstream_100_zk.json 8`) it takes 5.0 to 6.7 s and 2.33 GiB.

The last proof of a chain goes to the Solidity verifier as XMSS aggregation does:
`StepProgram::lift` lifts it, the terminal node reads the lift, and
`LeanVmGroupedTerminalVerifier.verify(program, proof)` checks the node. Here `applicationRoot`
is the step's statement as it is, so a contract compares it with a value it hashes itself.
`step_calldata` of `prover/src/lib.rs` does all of it: about 20 to 30 s and 16 to 17 GiB on 14
cores, 102 KB of calldata, 6.46 million gas of execution.

Known gaps:

- Two of five wasm runs of the step on 8 threads died with "memory access out of bounds" in a
  pool worker; none on 2 threads did. The cause is not found.
- The lift of a step is not padded to one shape: its program id was the same over the runs
  made, but nothing enforces it.
- There is no argument yet for the soundness of a chain of unbounded depth.

The application these were made for is zERC20 v3; its rule, contract and prover are in the
repository `zerc20v3`, which builds against this one.

## Changes to leanVM

`leanvm/` is [Client-Side-Proving/leanVM](https://github.com/Client-Side-Proving/leanVM) at
`fb0909d0dc3ab4cffd1910c065998effd44a5ee3` (branch `recursive-verifier`, Apache-2.0) without
`crates/spartan_whir_guest`, plus:

- wasm32 support: threads started by the host, a simd128 field backend, 64-bit domain sizes,
  no mmap, no `Instant`.
- `fiat-shamir`: `KECCAK_GRINDER`, the hook for an external proof-of-work solver.
- `whir`: hiding WHIR (`zk.rs`); `sub_protocols`: the masking (`zk_pads.rs`); `lean_prover`:
  the profile flags `zk_whir` and `zk_piop`.
- `rec_aggregation`: aggregation under an explicit WHIR profile; the guest verifiers of masked
  proofs; the step of a chain, its lift and a stand-in rule; SHA-256 in the guest; a terminal
  node whose application root is its children's statement (off by default).
- `lean_compiler`: `CompilationFlags::modules`, guest modules given as source.
- `sub_protocols`: a shift that underflowed with the scalar field packing.

## Origin and license

`verifier/src`, `verifier/test/ref/src`, the end-to-end test and `verifier/testdata` come
from [privacy-ethereum/sol-spartan-whir](https://github.com/privacy-ethereum/sol-spartan-whir)
at commit `b82359ec98e1e3c9f6f39ebf984e7aefb0eeb9be` (MIT);
`diff -r verifier/test/ref/src verifier/src` shows every change made here.
`verifier/lib/forge-std` is the `src/` directory of forge-std 1.17.0 (MIT).
