#!/usr/bin/env bash
# Builds and checks the Lean, then compares it with this repository's Rust.
#
#   ./check-all.sh [lean] [vectors] [guest] [evm]      (default: lean vectors)
#
# lean:    no proof escape (tools/escape-scan.py), the statement imports nothing but itself, and
#          every package builds with warnings as errors.
# vectors: the Rust writes executions and proofs (needs cargo), and the compiled Lean checks them:
#          the VM semantics accepts each execution and rejects it with a cell changed, the
#          verifiers (the statement's, and the terminal form's) accept each proof and reject it
#          with an element changed; the node's parameter table is the one the Lean has checked.
# guest:   the node's, the lift's and the two steps' programs as the Rust compiled them
#          (`vectors` writes them) become Lean code (ZkGuest/*/Code*.lean, not in the
#          repository), with the proofs of their families of functions (ZkGuest/*/Gen*.lean,
#          tools/gen_guest.py). Replay the node, both Lift proofs and both reductions.
# evm:     the terminal verifier's four contracts as the Solidity compiler wrote them (needs
#          forge: the optimized Yul of the deployable build) become Lean code (ZkEvm/Code.lean,
#          not in the repository, tools/gen_yul.py), and the model of Yul runs them on the
#          node's proof (`vectors` writes the call): it accepts it, and not with a bit changed.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
[ $# -gt 0 ] || set -- lean vectors
step() { printf '\n==> %s\n' "$*"; }
target_dir=../leanvm/target

for target in "$@"; do
  case $target in
  lean)
    step "no proof escape"
    python3 -I tools/escape-scan.py ZkStatement ZkLeanVM cli
    step "the statement imports only itself"
    if grep -rnE --include='*.lean' '^(public )?import ' ZkStatement | grep -v 'import ZkStatement\.'; then
      echo "error: the statement imports a library" >&2
      exit 1
    fi
    step "build the statement"
    (cd ZkStatement && lake build)
    if find ZkLeanVM -name '*.lean' | grep -q .; then
      step "build the proofs"
      lake build
    fi
    ;;
  vectors)
    step "the Rust writes executions and proofs"
    (cd ../leanvm && cargo test --release -p lean_prover --lib -- --ignored \
      dump_execution_vectors_for_lean dump_test_vectors_for_python_verifier \
      dump_profile_vectors_for_lean dump_grouped_vectors_for_lean)
    cargo test --release --manifest-path ../terminal/Cargo.toml -- --ignored dump_node_vector_for_lean
    python3 tools/dump_python_whir_configs.py "$target_dir/zkvm_test_vectors/whir_configs.json"
    step "the VM semantics on the Rust's executions"
    (cd ZkStatement && lake exe vm-check ../"$target_dir"/lean_execution_vectors/*/)
    step "the verifier on the Rust's proofs"
    (cd ZkStatement && lake exe verify-check ../"$target_dir"/zkvm_test_vectors/whir_configs.json \
      ../"$target_dir"/zkvm_test_vectors/[0-9]*/ ../"$target_dir"/lean_profile_vectors/[0-9]*/)
    step "the masked direct profile and both first-commitment decoders"
    lake build ZkLeanVM.Extract.Reduction ZkLeanVM.Extract.Terminal ZkLeanVM.Terminal.Keccak
    lake env lean -DwarningAsError=true --run cli/ExtractionCheck.lean "$target_dir/lean_profile_vectors/2"
    step "the terminal verifier on the Rust's proofs"
    lake exe terminal-check "$target_dir"/lean_grouped_vectors/[0-9]*/ \
      "$target_dir"/lean_node_vectors/[0-9]*/
    step "the node's parameter table is the one checked (Chain/TableData.lean)"
    python3 -I tools/params-cert.py "$target_dir"/lean_node_vectors/0/proof.json \
      > "$target_dir"/lean_node_vectors/TableData.lean
    diff "$target_dir"/lean_node_vectors/TableData.lean ZkLeanVM/Chain/TableData.lean
    step "the Solidity verifier on the node's proof"
    (cd ../verifier && forge test --offline --match-test testLeanVector)
    ;;
  guest)
    step "the node's, the lift's and the two steps' programs, as the Rust compiled them"
    for name in Node Lift Step0 Step1; do
      mkdir -p ZkGuest/$name
      python3 -I tools/gen_program.py \
        "$target_dir"/lean_node_vectors/0/"$(echo $name | tr A-Z a-z)"_program.json \
        ZkGuest.$name --chunks ZkGuest/$name
      python3 -I tools/gen_guest.py \
        "$target_dir"/lean_node_vectors/0/"$(echo $name | tr A-Z a-z)"_program.json \
        ZkGuest.$name ZkGuest/$name
    done
    # Main follows the same control flow in both steps. BaseRun checks each rule's own salt.
    sed 's/Step0/Step1/g' ZkGuest/Step0/Main.lean > ZkGuest/Step1/Main.lean
    step "no proof escape"
    python3 -I tools/escape-scan.py ZkGuest
    step "what the guest programs' executions do"
    lake build ZkGuest TerminalInput
    step "node replay, prover log, both Lift proofs and both reductions"
    statement_lib=$(lake query ZkStatement:shared)
    lake env lean -s 65536 --load-dynlib="$statement_lib" -DwarningAsError=true \
      --run cli/GuestExtractionCheck.lean "$target_dir"/lean_node_vectors/0
    step "the compiled node's reader capacities"
    lake env lean --load-dynlib="$statement_lib" --run cli/CapacityCheck.lean
    ;;
  evm)
    step "the terminal verifier's contracts, as the Solidity compiler wrote them"
    # The claims profile also emits a verifier. Select the deploy profile's verifier artifact.
    (cd ../verifier && FOUNDRY_PROFILE=deploy forge build --extra-output-files irOptimized)
    yul=()
    for pair in Verifier:LeanVmGroupedTerminalVerifier \
        Claims:LeanVmExecutionClaims Constraints:LeanVmConstraints Rounds:LeanVmWhirRounds; do
      contract=${pair#*:}
      yul+=("${pair%%:*}=../verifier/out-deploy/$contract.sol/$contract.iropt")
    done
    python3 -I tools/gen_yul.py ZkEvm/Code.lean "${yul[@]}"
    step "no proof escape"
    python3 -I tools/escape-scan.py ZkEvm
    step "what is proved of the contracts"
    lake build ZkEvm
    if [ -f ../verifier/testdata/lean_node/calldata.bin ]; then
      step "the contracts on the node's proof, by the model of Yul"
      lake exe evm-check ../verifier/testdata/lean_node/calldata.bin
    fi
    ;;
  *)
    echo "usage: ./check-all.sh [lean] [vectors] [guest] [evm]" >&2
    exit 2
    ;;
  esac
done
