//! Turns a native terminal proof into calldata for the Solidity verifier,
//! `LeanVmGroupedTerminalVerifier.verify(Program, Proof)`. The proof is encoded as by
//! sol-spartan-whir's `generate_leanvm_grouped_terminal_fixture.py`; the program holds what
//! that project compiles into a contract per program.
use backend::{BasedVectorSpace, PrimeField32, WhirConfig};
use lean_prover::{
    TWO_COMMITMENT_WHIR_MODE_TAG, WhirExecutionProfile, two_commitment_fiat_shamir_domain_sep,
};
use lean_vm::{Bytecode, EF, F};
use rec_aggregation::*;

/// Selector of `verify(Program, Proof)`; verifier/test/TerminalDemo.t.sol checks it.
const SELECTOR: [u8; 4] = [0x48, 0xa7, 0x91, 0xc6];
const EXTENSION_DEGREE: usize = <EF as BasedVectorSpace<F>>::DIMENSION;

fn word(value: usize) -> [u8; 32] {
    let mut out = [0; 32];
    out[24..].copy_from_slice(&(value as u64).to_be_bytes());
    out
}

fn words(values: &[usize]) -> Vec<u8> {
    values.iter().flat_map(|v| word(*v)).collect()
}

fn base(value: F) -> [u8; 32] {
    word(value.as_canonical_u32() as usize)
}

fn bases(values: &[F]) -> Vec<u8> {
    values.iter().flat_map(|v| base(*v)).collect()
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

/// The `Proof` tuple.
fn proof(root: &BinaryNodeProof, verified: &InnerVerified, config: &WhirConfig<EF>) -> Vec<u8> {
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
    tuple(&[
        (true, bytes_tail(&transcript)),
        (true, bytes_tail(&openings)),
        (false, bases(&root.info.application_root)),
        (true, point(spark)),
        (false, packed(spark.value).to_vec()),
        (true, point(lift)),
        (false, packed(lift.value).to_vec()),
        (false, packed(verified.bytecode_evaluation.value).to_vec()),
    ])
}

/// The `Program` tuple, what a proof is checked against: the commitment to the three programs,
/// their layout and the terminal profile. The verifier returns its hash as the program id.
fn program(
    programs: [&Bytecode; 3],
    node: &WhirExecutionProfile,
    preprocessing: &TerminalC1VerifierPreprocessing,
    root: &BinaryNodeProof,
    verified: &InnerVerified,
    config: &WhirConfig<EF>,
) -> Vec<u8> {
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
        words(&[
            r.num_variables,
            r.folding_factor,
            usize::try_from(r.domain_size).unwrap(),
            r.folded_domain_gen.as_canonical_u32() as usize,
            r.num_queries,
            r.ood_samples,
            r.query_pow_bits,
            r.folding_pow_bits,
        ])
    };
    let points = |values: Vec<EF>| words_tail(&values.into_iter().map(packed).collect::<Vec<_>>());
    let rounds = &config.round_parameters;
    let whir = tuple(&[
        (
            false,
            words(&[
                config.num_variables,
                node.first_folding_factor,
                node.subsequent_folding_factor,
                config.commitment_ood_samples,
                config.starting_folding_pow_bits,
                config.final_sumcheck_rounds,
            ]),
        ),
        (true, [word(rounds.len()).to_vec(), rounds.iter().flat_map(round).collect()].concat()),
        (false, round(&config.final_round_config())),
        (false, word(1).to_vec()), // openings codec
    ]);
    let execution = tuple(&[
        (false, words(&[node_code.log_size(), node_code.ending_pc(), node.log_inv_rate])),
        (false, bases(&capacity)),
        (true, whir),
    ]);
    let fixed_programs = tuple(&[
        (false, words(&[TWO_COMMITMENT_WHIR_MODE_TAG as usize, TERMINAL_C1_TWO_COMMITMENT_BATCHING_POW_BITS])),
        (false, words(&preprocessing.program_dimensions)),
        (false, words(&[preprocessing.actual_data_len])),
        (false, bindings.iter().flat_map(|b| word(b.public_memory_offset)).collect()),
        (false, bindings.iter().flat_map(|b| word(b.point_prefix.len())).collect()),
        (true, points(bindings.iter().flat_map(|b| b.point_prefix.iter().copied()).collect())),
        (true, points(execution_prefix)),
        (false, bases(&preprocessing.expected_keccak240_root)),
    ]);
    tuple(&[
        (true, execution),
        (true, fixed_programs),
        // The lifted program's capacity sits in the node's public memory after the lift claim.
        (false, bases(&verified.input_data[120..128])),
    ])
}

/// Calldata of `verify(program, proof)`. `programs` are the child, the lift and the node.
pub fn calldata(
    programs: [&Bytecode; 3],
    node: &WhirExecutionProfile,
    preprocessing: &TerminalC1VerifierPreprocessing,
    root: &BinaryNodeProof,
    verified: &InnerVerified,
    config: &WhirConfig<EF>,
) -> Vec<u8> {
    let arguments = [
        (true, program(programs, node, preprocessing, root, verified, config)),
        (true, proof(root, verified, config)),
    ];
    [SELECTOR.as_slice(), &tuple(&arguments)].concat()
}

