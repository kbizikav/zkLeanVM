//! The program that aggregates XMSS signatures (`zkdsl_implem/main.py`), on the recursive
//! verifier of `rec_aggregation`.
use std::collections::BTreeMap;
use std::sync::OnceLock;

use backend::*;
use lean_vm::*;
use rec_aggregation::{RECURSIVE_VERIFIER_PREAMBLE_MEMORY_LEN, build_replacements, compile_with_modules};
use tracing::instrument;
use xmss::{LOG_LIFETIME, PUBLIC_PARAM_LEN_FE, RANDOMNESS_LEN_FE, TARGET_SUM, V, W, XMSS_DIGEST_LEN};

use crate::single_message_aggregation::TWEAK_TABLE_SIZE_FE_PADDED;

// preamble memory layout: the recursive verifier's (`build_preamble_memory` in utils.py), then the tweak table
pub const PREAMBLE_MEMORY_LEN: usize = RECURSIVE_VERIFIER_PREAMBLE_MEMORY_LEN + TWEAK_TABLE_SIZE_FE_PADDED;

pub(crate) const MERKLE_LEVELS_PER_CHUNK_FOR_SLOT: usize = 4;
pub(crate) const N_MERKLE_CHUNKS_FOR_SLOT: usize = LOG_LIFETIME / MERKLE_LEVELS_PER_CHUNK_FOR_SLOT;

static BYTECODE: OnceLock<Bytecode> = OnceLock::new();

pub fn get_aggregation_bytecode() -> &'static Bytecode {
    BYTECODE
        .get()
        .unwrap_or_else(|| panic!("call init_aggregation_bytecode() first"))
}

pub fn try_get_aggregation_bytecode() -> Option<&'static Bytecode> {
    BYTECODE.get()
}

pub fn init_aggregation_bytecode() {
    BYTECODE.get_or_init(compile_main_program_self_referential);
}

pub const MAX_RECURSIONS: usize = 16;
pub const MAX_XMSS_AGGREGATED: usize = 1 << 15; // TODO increase (we would need a bigger minimal memory size, totally doable)
pub const MAX_XMSS_DUPLICATES: usize = 1 << 15; // ...same

pub(crate) const SINGLE_MESSAGE_FLAG: usize = 1;
pub(crate) const MULTI_MESSAGE_FLAG: usize = 0;

pub(crate) const BYTECODE_CLAIM_OFFSET: usize = DIGEST_LEN;
/// Single-message component data: pubkeys_hash | message | merkle_chunks | tweaks_hash.
pub(crate) const COMPONENT_DATA_SIZE: usize = DIGEST_LEN + DIGEST_LEN + N_MERKLE_CHUNKS_FOR_SLOT + DIGEST_LEN; // pubkeys_hash + hashed message + merkle chunks + tweaks_hash

pub(crate) fn bytecode_claim_size_padded(program_log_size: usize) -> usize {
    let bytecode_point_n_vars = program_log_size + log2_ceil_usize(N_INSTRUCTION_COLUMNS);
    ((bytecode_point_n_vars + 1) * DIMENSION).next_multiple_of(DIGEST_LEN)
}

pub(crate) fn initial_fiat_shamir_cap_offset(program_log_size: usize) -> usize {
    BYTECODE_CLAIM_OFFSET + bytecode_claim_size_padded(program_log_size)
}

pub(crate) fn component_data_offset(program_log_size: usize) -> usize {
    initial_fiat_shamir_cap_offset(program_log_size) + DIGEST_LEN
}

pub(crate) fn single_message_input_data_size_padded(program_log_size: usize) -> usize {
    component_data_offset(program_log_size) + COMPONENT_DATA_SIZE
}

fn compile_main_program(program_log_size: usize, bytecode_zero_eval: F) -> Bytecode {
    let mut replacements = build_replacements(program_log_size, bytecode_zero_eval);

    // XMSS-specific replacements
    replacements.insert("V_PLACEHOLDER".to_string(), V.to_string());
    replacements.insert("W_PLACEHOLDER".to_string(), W.to_string());
    replacements.insert("TARGET_SUM_PLACEHOLDER".to_string(), TARGET_SUM.to_string());
    replacements.insert("LOG_LIFETIME_PLACEHOLDER".to_string(), LOG_LIFETIME.to_string());
    replacements.insert("MESSAGE_LEN_PLACEHOLDER".to_string(), DIGEST_LEN.to_string()); // the hashed message is one digest
    replacements.insert("RANDOMNESS_LEN_PLACEHOLDER".to_string(), RANDOMNESS_LEN_FE.to_string());
    replacements.insert(
        "PUBLIC_PARAM_LEN_FE_PLACEHOLDER".to_string(),
        PUBLIC_PARAM_LEN_FE.to_string(),
    );
    replacements.insert(
        "MERKLE_LEVELS_PER_CHUNK_PLACEHOLDER".to_string(),
        MERKLE_LEVELS_PER_CHUNK_FOR_SLOT.to_string(),
    );
    replacements.insert("XMSS_DIGEST_LEN_PLACEHOLDER".to_string(), XMSS_DIGEST_LEN.to_string());

    replacements.insert(
        "SINGLE_MESSAGE_FLAG_PLACEHOLDER".to_string(),
        SINGLE_MESSAGE_FLAG.to_string(),
    );
    replacements.insert(
        "MULTI_MESSAGE_FLAG_PLACEHOLDER".to_string(),
        MULTI_MESSAGE_FLAG.to_string(),
    );
    replacements.insert(
        "MAX_XMSS_AGGREGATED_PLACEHOLDER".to_string(),
        MAX_XMSS_AGGREGATED.to_string(),
    );
    replacements.insert(
        "MAX_XMSS_DUPLICATES_PLACEHOLDER".to_string(),
        MAX_XMSS_DUPLICATES.to_string(),
    );
    replacements.insert("MAX_RECURSIONS_PLACEHOLDER".to_string(), MAX_RECURSIONS.to_string());

    // the modules of this crate: the others are `rec_aggregation`'s
    let modules: BTreeMap<String, String> = [
        ("main.py", include_str!("../zkdsl_implem/main.py")),
        ("xmss_aggregate.py", include_str!("../zkdsl_implem/xmss_aggregate.py")),
    ]
    .into_iter()
    .map(|(name, source)| (name.to_string(), source.to_string()))
    .collect();
    compile_with_modules("main.py", replacements, modules)
}

#[instrument(skip_all)]
fn compile_main_program_self_referential() -> Bytecode {
    let mut log_size_guess = 18;
    let bytecode_zero_eval = F::ZERO;
    for _ in 0..10 {
        let bytecode = compile_main_program(log_size_guess, bytecode_zero_eval);
        let actual_log_size = bytecode.log_size();
        assert_eq!(bytecode.ending_pc(), (1 << actual_log_size) - 1);
        assert_eq!(bytecode_zero_eval, bytecode.instructions_multilinear()[0]);
        if actual_log_size == log_size_guess {
            return bytecode;
        }
        eprintln!(
            "Wrong guess at `compile_main_program_self_referential` (log_size {log_size_guess}->{actual_log_size})"
        );
        log_size_guess = actual_log_size;
    }
    panic!("`compile_main_program_self_referential` did not converge");
}
