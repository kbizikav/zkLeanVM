//! Turns a native terminal proof into what the Solidity verifier takes: calldata for
//! `verifyGroupedLogupV1(Proof)` and the contract that pins programs and parameters.
//! Same encoding as sol-spartan-whir's `generate_leanvm_grouped_terminal_fixture.py`.
use backend::{BasedVectorSpace, PrimeField32, WhirConfig};
use lean_prover::{
    TWO_COMMITMENT_WHIR_MODE_TAG, WhirExecutionProfile, two_commitment_fiat_shamir_domain_sep,
};
use lean_vm::{Bytecode, EF, F};
use rec_aggregation::*;

/// keccak256("verifyGroupedLogupV1((bytes,bytes,uint256[8],uint256[],uint256,uint256[],uint256,uint256))")[..4]
const SELECTOR: [u8; 4] = [0x58, 0x01, 0xce, 0x09];
const EXTENSION_DEGREE: usize = <EF as BasedVectorSpace<F>>::DIMENSION;

fn word(value: usize) -> [u8; 32] {
    let mut out = [0; 32];
    out[24..].copy_from_slice(&(value as u64).to_be_bytes());
    out
}

fn base(value: F) -> [u8; 32] {
    word(value.as_canonical_u32() as usize)
}

/// Five 32-bit lanes from the top of the word, the verifier's packed extension element.
fn packed(value: EF) -> [u8; 32] {
    let mut out = [0; 32];
    let coefficients: &[F] = value.as_basis_coefficients_slice();
    for (lane, coefficient) in coefficients.iter().enumerate() {
        out[4 * lane..4 * lane + 4].copy_from_slice(&coefficient.as_canonical_u32().to_be_bytes());
    }
    out
}

fn bytes_tail(data: &[u8]) -> Vec<u8> {
    let mut out = word(data.len()).to_vec();
    out.extend_from_slice(data);
    out.resize(out.len() + data.len().wrapping_neg() % 32, 0);
    out
}

fn words_tail(values: &[[u8; 32]]) -> Vec<u8> {
    [word(values.len()).as_slice(), values.concat().as_slice()].concat()
}

/// ABI tuple encoding of (is dynamic, encoded item) pairs.
fn tuple(items: &[(bool, Vec<u8>)]) -> Vec<u8> {
    let head_size: usize = items.iter().map(|(dynamic, data)| if *dynamic { 32 } else { data.len() }).sum();
    let (mut head, mut tail) = (Vec::new(), Vec::new());
    for (dynamic, data) in items {
        if *dynamic {
            head.extend_from_slice(&word(head_size + tail.len()));
            tail.extend_from_slice(data);
        } else {
            head.extend_from_slice(data);
        }
    }
    [head, tail].concat()
}

pub fn calldata(
    root: &BinaryNodeProof,
    verified: &InnerVerified,
    config: &WhirConfig<EF>,
) -> Vec<u8> {
    let transcript: Vec<u8> =
        verified.raw_proof.transcript.iter().flat_map(|v| v.as_canonical_u32().to_le_bytes()).collect();

    // Leaf widths: the three initial commitments hold base-field rows, later rounds extension rows.
    let mut widths = vec![1usize << config.round_parameters[0].folding_factor; 3];
    widths.extend(config.round_parameters[1..].iter().map(|round| EXTENSION_DEGREE << round.folding_factor));
    widths.push(EXTENSION_DEGREE << config.final_round_config().folding_factor);
    let groups = root.proof.proof.merkle_paths();
    assert_eq!(groups.len(), widths.len(), "opening groups");
    let mut openings = Vec::new();
    for (group, width) in groups.iter().zip(widths) {
        for row in &group.leaf_data {
            assert!(row.len() <= width, "leaf width");
            openings.extend(row.iter().flat_map(|v| v.as_canonical_u32().to_be_bytes()));
            openings.resize(openings.len() + 4 * (width - row.len()), 0);
        }
        for digest in &group.sibling_hashes {
            // Two halves of four 30-bit limbs, each half 15 big-endian bytes.
            for half in digest.chunks(4) {
                let value = half.iter().fold(0u128, |acc, limb| (acc << 30) | limb.as_canonical_u32() as u128);
                openings.extend_from_slice(&value.to_be_bytes()[1..]);
            }
        }
    }

    let point = |claim: &backend::Evaluation<EF>| words_tail(&claim.point.0.iter().map(|c| packed(*c)).collect::<Vec<_>>());
    let spark = &root.info.original_bytecode_claim;
    let lift = &root.info.child_bytecode_claim;
    let proof = tuple(&[
        (true, bytes_tail(&transcript)),
        (true, bytes_tail(&openings)),
        (false, root.info.application_root.iter().flat_map(|v| base(*v)).collect()),
        (true, point(spark)),
        (false, packed(spark.value).to_vec()),
        (true, point(lift)),
        (false, packed(lift.value).to_vec()),
        (false, packed(verified.bytecode_evaluation.value).to_vec()),
    ]);
    [SELECTOR.as_slice(), &tuple(&[(true, proof)])].concat()
}

fn list(values: impl IntoIterator<Item = String>) -> String {
    let values: Vec<String> = values.into_iter().collect();
    format!("[uint256({}){}]", values[0], values[1..].iter().map(|v| format!(", {v}")).collect::<String>())
}

fn bases(values: &[F]) -> String {
    list(values.iter().map(|v| v.as_canonical_u32().to_string()))
}

fn hex(bytes: [u8; 32]) -> String {
    format!("0x{}", bytes.iter().map(|b| format!("{b:02x}")).collect::<String>())
}

/// The contract that pins the three programs and the terminal profile.
pub fn contract(
    name: &str,
    programs: [&Bytecode; 3],
    node: &WhirExecutionProfile,
    preprocessing: &TerminalC1VerifierPreprocessing,
    root: &BinaryNodeProof,
    verified: &InnerVerified,
    config: &WhirConfig<EF>,
) -> String {
    let [child, lift, node_code] = programs;
    let variables = preprocessing.num_variables;
    let statements = preprocessing.public_statements(&root.info).unwrap();
    let bindings = terminal_c1_statement_public_memory_bindings_for_dimension(child, lift, variables).unwrap();
    let execution_prefix = terminal_c1_execution_program_prefix(node_code, variables).unwrap();
    let capacity = two_commitment_fiat_shamir_domain_sep(
        node,
        node_code,
        variables,
        preprocessing.actual_data_len,
        &statements,
        &bindings,
        &execution_prefix,
        TERMINAL_C1_TWO_COMMITMENT_BATCHING_POW_BITS,
    );
    let round = |r: &backend::RoundConfig<EF>| {
        format!(
            "Whir.Round({}, {}, {}, {}, {}, {}, {}, {})",
            r.num_variables,
            r.folding_factor,
            r.domain_size,
            r.folded_domain_gen.as_canonical_u32(),
            r.num_queries,
            r.ood_samples,
            r.query_pow_bits,
            r.folding_pow_bits
        )
    };
    let rounds: String = config
        .round_parameters
        .iter()
        .enumerate()
        .map(|(i, r)| format!("        config.whir.rounds[{i}] = {};\n", round(r)))
        .collect();
    let prefixes = |field: &str, values: Vec<EF>| {
        let mut out = format!("        config.{field} = new uint256[]({});\n", values.len());
        for (i, value) in values.into_iter().enumerate() {
            out += &format!("        config.{field}[{i}] = {};\n", hex(packed(value)));
        }
        out
    };
    format!(
        r#"// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

// Generated by prover/src/export.rs. Do not edit.
import {{ LeanVmGroupedTerminalVerifier }} from "../LeanVmGroupedTerminalVerifier.sol";
import {{ LeanVmTwoCommitmentExecution as Execution }} from "../LeanVmTwoCommitmentExecution.sol";
import {{ LeanVmWhir as Whir }} from "../LeanVmWhir.sol";

contract {name} is LeanVmGroupedTerminalVerifier {{
    function rootConfig() internal pure virtual override returns (Execution.Config memory config) {{
        config.bytecodeLog = {bytecode_log};
        config.endingPc = {ending_pc};
        config.rate = {rate};
        config.capacity = {capacity};
        config.whir.variables = {whir_variables};
        config.whir.firstFold = {first_fold};
        config.whir.nextFold = {next_fold};
        config.whir.commitmentOod = {ood};
        config.whir.firstPow = {first_pow};
        config.whir.finalRounds = {final_rounds};
        config.whir.rounds = new Whir.Round[]({n_rounds});
{rounds}        config.whir.finalRound = {final_round};
        config.whir.openingsCodec = 1;
    }}

    function fixedProgramConfig() internal pure virtual override returns (Execution.TwoCommitmentConfig memory config) {{
        config.modeTag = {mode_tag};
        config.batchingPowBits = {batching};
        config.programDimensions = {dimensions};
        config.secondaryActualDataLength = {data_length};
        config.secondaryStatementPublicMemoryOffsets = {offsets};
        config.secondaryStatementPointPrefixLengths = {prefix_lengths};
{statement_prefixes}{execution_prefixes}        config.expectedSecondaryRoot = {secondary_root};
    }}

    function liftedCapacity() internal pure virtual override returns (uint256[8] memory) {{
        return {lifted_capacity};
    }}
}}
"#,
        bytecode_log = node_code.log_size(),
        ending_pc = node_code.ending_pc(),
        rate = node.log_inv_rate,
        capacity = bases(&capacity),
        whir_variables = config.num_variables,
        first_fold = node.first_folding_factor,
        next_fold = node.subsequent_folding_factor,
        ood = config.commitment_ood_samples,
        first_pow = config.starting_folding_pow_bits,
        final_rounds = config.final_sumcheck_rounds,
        n_rounds = config.round_parameters.len(),
        final_round = round(&config.final_round_config()),
        mode_tag = TWO_COMMITMENT_WHIR_MODE_TAG,
        batching = TERMINAL_C1_TWO_COMMITMENT_BATCHING_POW_BITS,
        dimensions = list(preprocessing.program_dimensions.iter().map(|d| d.to_string())),
        data_length = preprocessing.actual_data_len,
        offsets = list(bindings.iter().map(|b| b.public_memory_offset.to_string())),
        prefix_lengths = list(bindings.iter().map(|b| b.point_prefix.len().to_string())),
        statement_prefixes = prefixes(
            "secondaryStatementPointPrefixes",
            bindings.iter().flat_map(|b| b.point_prefix.iter().copied()).collect()
        ),
        execution_prefixes = prefixes("executionBytecodePointPrefix", execution_prefix.clone()),
        secondary_root = bases(&preprocessing.expected_keccak240_root),
        // The lifted program's capacity sits in the node's public memory after the lift claim.
        lifted_capacity = bases(&verified.input_data[120..128]),
    )
}
