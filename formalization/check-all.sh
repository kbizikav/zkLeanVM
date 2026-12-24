#!/usr/bin/env bash
# Run targets in argument order. With no arguments, run lean and vectors.
#
#   ./check-all.sh lean vectors guest solidity
#
# lean     Scan the core proofs, check statement imports and build both packages.
# vectors  Generate Rust fixtures, replay them through the Lean VM, verifier and
#          terminal verifier, and compare the Node parameter table.
# guest    Generate Lean from the four compiled programs, build the guest proofs
#          and the main theorems (Results), with their axiom audit, and run the
#          zero-knowledge simulator on a synthetic input.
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
    python3 -I tools/escape-scan.py LeanVMStatement LeanVM cli
    step "the statement imports only itself"
    if grep -rnE --include='*.lean' '^(public )?import ' LeanVMStatement | grep -v 'import LeanVMStatement\.'; then
      echo "error: the statement imports a library" >&2
      exit 1
    fi
    step "build the statement"
    (cd LeanVMStatement && lake build)
    if find LeanVM -name '*.lean' | grep -q .; then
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
    (cd LeanVMStatement && lake exe vm-check ../"$target_dir"/lean_execution_vectors/*/)
    step "the verifier on the Rust's proofs"
    (cd LeanVMStatement && lake exe verify-check ../"$target_dir"/zkvm_test_vectors/whir_configs.json \
      ../"$target_dir"/zkvm_test_vectors/[0-9]*/ ../"$target_dir"/lean_profile_vectors/[0-9]*/)
    step "the terminal verifier on the Rust's proofs"
    lake exe terminal-check "$target_dir"/lean_grouped_vectors/[0-9]*/ \
      "$target_dir"/lean_node_vectors/[0-9]*/
    step "the node's parameter table is the one checked (Chain/TableData.lean)"
    python3 -I tools/params-cert.py "$target_dir"/lean_node_vectors/0/proof.json \
      > "$target_dir"/lean_node_vectors/TableData.lean
    diff "$target_dir"/lean_node_vectors/TableData.lean LeanVM/Chain/TableData.lean
    step "the Solidity verifier on the node's proof"
    (cd ../verifier && forge test --offline --match-test testLeanVector)
    ;;
  guest)
    step "the node's, the lift's and the two steps' programs, as the Rust compiled them"
    # The node's capacities of the step programs are parameters of its program and proofs.
    vectors="$target_dir"/lean_node_vectors/0
    for name in Lift Step0 Step1; do
      mkdir -p Guest/$name
      python3 -I tools/gen_program.py "$vectors/$(echo $name | tr A-Z a-z)_program.json" \
        Guest.$name --chunks Guest/$name
      python3 -I tools/gen_guest.py "$vectors/$(echo $name | tr A-Z a-z)_program.json" \
        Guest.$name Guest/$name
    done
    mkdir -p Guest/Node
    python3 -I tools/gen_program.py "$vectors/node_program.json" Guest.Node --chunks Guest/Node \
      --holes "$vectors/node_caps.json"
    python3 -I tools/gen_guest.py "$vectors/node_program.json" Guest.Node Guest/Node --param
    # Main follows the same control flow in both steps. BaseRun checks each rule's own salt.
    sed 's/Step0/Step1/g' Guest/Step0/Main.lean > Guest/Step1/Main.lean
    step "no proof escape"
    python3 -I tools/escape-scan.py Guest
    step "what the guest programs' executions do, and the main theorems"
    python3 -I tools/escape-scan.py Results
    lake build Guest TerminalInput Results
    step "the zero-knowledge simulator on a synthetic input"
    lake env lean --run cli/ZeroKnowledgeCheck.lean
    ;;
  solidity)
    step "the Solidity entry points and pinned source translation"
    # The AST reader needs one current build-info file per optimizer configuration.
    (cd ../verifier && FOUNDRY_PROFILE=deploy forge build --force --ast --build-info)
    python3 -IB tools/gen_solidity.py --check
    python3 -I tools/escape-scan.py Solidity cli
    step "from Solidity acceptance to the Lean terminal verifier"
    lake build Solidity solidity-check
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
