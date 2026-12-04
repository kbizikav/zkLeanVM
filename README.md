# whir-playground

Experiments with Spartan + WHIR proofs verified on the EVM, along the PSE recursion path:
a Spartan-WHIR proof is verified recursively inside leanVM (KoalaBear), and the resulting
root proof is checked on chain by a Solidity terminal verifier.

| Path | Contents |
|---|---|
| `verifier/` | Foundry project: the leanVM grouped terminal verifier and its tests |
| `tools/verifier-gas/` | Gas measurement and profiling scripts for the verifier |

## Verifier

`LeanVmGroupedTerminal_KeccakPow28T6.verifyGroupedLogupV1(Proof)` verifies one leanVM root
proof. It does not depend on the program proved inside the recursion.

Needs [Foundry](https://getfoundry.sh) (`forge`, `anvil`) and Python 3 (standard library only).

```sh
cd verifier && forge test          # 42 tests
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

## Origin and license

`verifier/src`, `verifier/test/ref/src`, the end-to-end test and `verifier/testdata` come
from [privacy-ethereum/sol-spartan-whir](https://github.com/privacy-ethereum/sol-spartan-whir)
at commit `b82359ec98e1e3c9f6f39ebf984e7aefb0eeb9be` (MIT). `tools/verifier-gas/mkproj.py`
extracted them: it copies the import closure of the terminal verifier test.
`diff -r verifier/test/ref/src verifier/src` shows every change made here.

`verifier/lib/forge-std` is the `src/` directory of forge-std 1.17.0 (MIT).
