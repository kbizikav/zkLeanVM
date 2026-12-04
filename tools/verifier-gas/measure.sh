#!/bin/sh
# Run every test (build with revert reasons), then build the deployable profile and report
# the verification transaction gas and runtime size measured on a throwaway local anvil.
cd "$(dirname "$0")/../../verifier" || exit 1
out=$(forge test --offline --threads 1 --fuzz-runs "${FUZZ_RUNS:-64}" 2>&1)
echo "$out" | grep "test suites\|FAIL\|^Error" | tail -8
echo "$out" | grep -q "0 failed" || { echo "tests did not pass; not measuring"; exit 1; }
FOUNDRY_PROFILE=deploy forge build --offline src/leanvm/generated/LeanVmGroupedTerminal_KeccakPow28T6.sol >/dev/null 2>&1 || { echo "deploy build failed"; exit 1; }
python3 -I ../tools/verifier-gas/txgas.py "$PWD/out-deploy/LeanVmGroupedTerminal_KeccakPow28T6.sol/LeanVmGroupedTerminal_KeccakPow28T6.json" "$PWD/testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/calldata.bin" cancun
