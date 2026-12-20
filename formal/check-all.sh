#!/usr/bin/env bash
# Run targets in argument order. With no arguments, run lean and vectors.
#
#   ./check-all.sh lean vectors guest solidity
#
# lean     Scan the core proofs, check statement imports and build both packages.
# vectors  Generate Rust fixtures, run Lean replay and mutation checks, and
#          compare the direct profile and terminal parameters with the fixtures.
# guest    Generate Lean from the four compiled programs, build the guest proofs
#          and replay the Node, its two Lift proofs and both reductions.
# solidity Check the source translation, the acceptance theorem and raw calldata replay.
#
# Run vectors before guest or for the extra Node replay. All but lean and guest need Forge.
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
  solidity)
    step "the Solidity entry points and pinned source translation"
    # The AST reader needs one current build-info file per optimizer configuration.
    (cd ../verifier && FOUNDRY_PROFILE=deploy forge build --force --ast --build-info)
    python3 -IB tools/gen_solidity.py --check
    python3 -I tools/escape-scan.py ZkSolidity cli
    step "from Solidity acceptance to the Lean terminal verifier"
    lake build ZkSolidity solidity-check
    python3 -IB tools/test_solidity.py -v
    step "the source model and Lean verifier on raw calldata"
    for path in leanvm_terminal/GroupedLogupKeccakPow28T6 xmss_terminal; do
      .lake/build/bin/solidity-check "../verifier/testdata/$path/calldata.bin"
    done
    if [ -f ../verifier/testdata/lean_node/calldata.bin ] &&
       [ -f "$target_dir"/lean_node_vectors/0/proof.json ]; then
      .lake/build/bin/solidity-check ../verifier/testdata/lean_node/calldata.bin \
        "$target_dir"/lean_node_vectors/0/proof.json
    fi
    ;;
  *)
    echo "usage: ./check-all.sh [lean] [vectors] [guest] [solidity]" >&2
    exit 2
    ;;
  esac
done
