#!/bin/sh
# Run every test (build with revert reasons), then build the deployable profile and report
# the verification transaction gas and runtime sizes measured on a throwaway local anvil, which
# enforces the 24,576-byte code size limit.
cd "$(dirname "$0")/../../verifier" || exit 1
out=$(forge test --offline --threads 1 --fuzz-runs "${FUZZ_RUNS:-64}" 2>&1) || {
    printf '%s\n' "$out" | tail -30 >&2
    exit 1
}
printf '%s\n' "$out" | grep -E 'test suites?|FAIL|^Error' | tail -8
printf '%s\n' "$out" | grep -Eq '[1-9][0-9]* tests? passed, 0 failed' || {
    echo "no passing test summary; not measuring" >&2
    exit 1
}
FOUNDRY_PROFILE=deploy forge build --offline >/dev/null 2>&1 || { echo "deploy build failed"; exit 1; }
python3 -I ../tools/verifier-gas/txgas.py "$PWD/out-deploy/LeanVmGroupedTerminalVerifier.sol/LeanVmGroupedTerminalVerifier.json" "$PWD/testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/calldata.bin" cancun
