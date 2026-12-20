#![cfg_attr(not(test), allow(unused_crate_dependencies))]
mod binary_recursion;
mod bytecode_claims;
mod compilation;
mod error;
pub mod keccak;
mod pcd;
pub mod sha256;

use backend::{Evaluation, RawProof, precompute_dft_twiddles};
pub use binary_recursion::{
    BINARY_NODE_INFO_DOMAIN, BinaryNodeInfo, BinaryNodeProof, LIFTED_INFO_DOMAIN, LiftedExecutionInfo,
    LiftedExecutionProof, RECURSIVE_VERIFIER_PREAMBLE_MEMORY_LEN, TERMINAL_C1_EXECUTION_PROGRAM_PREFIX,
    TERMINAL_C1_TWO_COMMITMENT_BATCHING_POW_BITS, TERMINAL_NODE_INFO_ADDRESS, TERMINAL_NODE_INFO_SIZE,
    TERMINAL_NODE_PREAMBLE_MEMORY_LEN, TerminalC1FixedPrograms, TerminalC1VerifierPreprocessing,
    binary_application_root, compile_binary_node_bytecode, compile_binary_node_bytecode_for_dimension_with_options,
    compile_binary_node_bytecode_for_fixed_shape_with_options, compile_binary_node_bytecode_with_options,
    compile_binary_node_bytecode_with_profile, compile_lifted_execution_bytecode,
    compile_lifted_execution_bytecode_for_dimension_with_options,
    compile_lifted_execution_bytecode_for_fixed_shape_with_options, compile_lifted_execution_bytecode_with_options,
    compile_lifted_execution_bytecode_with_profile, compile_terminal_binary_node_bytecode_for_dimension_with_options,
    compile_terminal_binary_node_bytecode_for_fixed_shape_with_options,
    compile_terminal_statement_node_bytecode_for_fixed_shape_with_options,
    compile_terminal_binary_node_bytecode_with_options, lift_execution_proof, lift_execution_proof_with_profiles, prepare_lifted_execution_with_profiles,
    prepare_binary_node_with_profiles, prepare_terminal_binary_node_with_profiles, prove_binary_node,
    prove_binary_node_with_profiles, prove_binary_node_with_profiles_and_hash,
    prove_terminal_binary_node_c1_v1_with_preprocessing, prove_terminal_binary_node_c1_v1_with_profiles,
    prove_terminal_binary_node_with_profiles_and_hash, terminal_binary_node_public_memory,
    terminal_c1_execution_program_prefix, terminal_c1_fixed_programs, terminal_c1_fixed_programs_for_dimension,
    terminal_c1_statement_public_memory_bindings, terminal_c1_statement_public_memory_bindings_for_dimension,
    verify_binary_node, verify_binary_node_with_profiles, verify_binary_node_with_profiles_and_hash,
    verify_lifted_execution_proof, verify_lifted_execution_proof_with_profiles,
    verify_terminal_binary_node_c1_v1_with_preprocessing, verify_terminal_binary_node_c1_v1_with_profiles,
    verify_terminal_binary_node_with_profiles_and_hash,
};
pub use bytecode_claims::{
    ReducedBytecodeClaims, compute_bytecode_value_at_for, extract_bytecode_claim_from_input_data,
    flatten_bytecode_claim, reduce_evaluations_for_bytecode,
};
pub use compilation::{
    NUM_REPEATED_ONES, RecursiveChildShape, RecursiveVerifierOptions, ZERO_VEC_LEN, build_replacements,
    compile_with_modules,
};
pub use error::AggregationError;
pub use lean_prover::ProverError;
pub use pcd::{PreparedStep, StepHint, StepProgram, StepProof};
use lean_vm::{DIGEST_LEN, EF, F};

/// Call once before proving or checking the proofs of a [`StepProgram`], or of the lift and the
/// nodes over one.
pub fn setup_step_prover_without_arena() {
    parallel::init();
    precompute_dft_twiddles::<F>(1 << 24);
}

#[allow(missing_debug_implementations)]
pub struct InnerVerified {
    pub input_data: Vec<F>,
    pub input_data_hash: [F; DIGEST_LEN],
    pub bytecode_evaluation: Evaluation<EF>,
    pub raw_proof: RawProof<F>,
    pub sorted_table_perm: Vec<usize>,
    pub zk_pad_weights: Vec<EF>,
}

pub use binary_recursion::{
    pair_bytecode, prepare_terminal_statement_node_with_profiles, terminal_statement_node_capacities,
    prove_terminal_binary_node_grouped_logup_with_preprocessing,
    prove_terminal_statement_node_grouped_logup_with_preprocessing,
    verify_terminal_binary_node_grouped_logup_with_preprocessing,
};
