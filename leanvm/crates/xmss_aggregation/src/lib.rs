//! Aggregation of XMSS signatures: a program (`zkdsl_implem/main.py`) that checks signatures
//! and proofs of itself, on the recursive verifier of `rec_aggregation`.
#![cfg_attr(not(test), allow(unused_crate_dependencies))]
pub mod benchmark;
mod bytecode_claims;
mod compilation;
mod multi_message_aggregation;
mod single_message_aggregation;

use backend::{Proof, ProofError, poseidon_hash_slice};
pub use compilation::{
    MAX_RECURSIONS, MAX_XMSS_AGGREGATED, MAX_XMSS_DUPLICATES, PREAMBLE_MEMORY_LEN, get_aggregation_bytecode,
    init_aggregation_bytecode,
};
use lean_prover::verify_execution::verify_execution;
use lean_vm::F;
pub use multi_message_aggregation::{
    MultiMessageAggregateSignature, merge_single_message_aggregates, split_multi_message_aggregate,
    split_multi_message_aggregate_by_message, verify_multi_message_aggregate,
};
pub use rec_aggregation::{AggregationError, InnerVerified, ProverError};
pub use single_message_aggregation::{
    SingleMessageAggregateSignature, SingleMessageCore, SingleMessageInfo, aggregate_raw_xmss_with_profile,
    aggregate_single_message_signatures, verify_single_message_aggregate,
};

pub(crate) fn verify_inner(input_data: Vec<F>, proof: Proof<F>) -> Result<InnerVerified, ProofError> {
    let input_data_hash = poseidon_hash_slice(&input_data);
    let bytecode = get_aggregation_bytecode();
    let (verif, raw_proof) = verify_execution(bytecode, &input_data_hash, proof)?;
    Ok(InnerVerified {
        input_data,
        input_data_hash,
        bytecode_evaluation: verif.bytecode_evaluation,
        raw_proof,
        sorted_table_perm: verif.sorted_table_perm,
        zk_pad_weights: verif.zk_pad_weights,
    })
}
