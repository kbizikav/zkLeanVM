use backend::*;

pub use backend::ProofError;
pub use rec_aggregation::{
    AggregationError, MAX_RECURSIONS, MAX_XMSS_AGGREGATED, MAX_XMSS_DUPLICATES, MultiMessageAggregateSignature,
    ProverError, SingleMessageAggregateSignature, SingleMessageCore, SingleMessageInfo,
    aggregate_single_message_signatures, merge_single_message_aggregates, split_multi_message_aggregate,
    verify_multi_message_aggregate, verify_single_message_aggregate,
};
pub use xmss::{
    MESSAGE_LEN_BYTES, PUB_KEY_SSZ_LEN, SIGNATURE_SSZ_LEN, XmssKeyGenError, XmssPublicKey, XmssSecretKey,
    XmssSignature, XmssSignatureError, XmssVerifyError, xmss_key_gen, xmss_key_gen_from_seed, xmss_sign, xmss_verify,
};

pub type F = KoalaBear;

/// Call once before proving.
///
/// # Safety
/// Never generate two proofs concurrently in one process.
///
/// (The arena allocator has a single shared region per process, so concurrent proving corrupts each proof's buffers)
/// Use separate processes to parallelize
pub fn setup_prover() {
    zk_alloc::enable_arena();
    setup_prover_without_arena();
}

/// similar to [`setup_prover`], but for memory-constrained devices
/// -> slower proving time, but less memory usage
/// (uses the system allocator instead of the arena)
pub fn setup_prover_without_arena() {
    setup_step_prover_without_arena();
    rec_aggregation::init_aggregation_bytecode();
}

/// [`setup_prover_without_arena`] for whoever proves and verifies only the steps of a
/// `rec_aggregation::StepProgram`, which never read the aggregation bytecode: compiling it takes
/// 3 s in a browser's tab.
pub fn setup_step_prover_without_arena() {
    parallel::init();
    precompute_dft_twiddles::<F>(1 << 24);
}

/// Call once before verifying (not needed if `setup_prover` was already called).
pub fn setup_verifier() {
    rec_aggregation::init_aggregation_bytecode();
}
