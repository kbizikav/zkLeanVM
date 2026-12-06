//! The claims on the aggregation program's bytecode that its proofs leave.
use backend::*;
use lean_vm::*;
pub(crate) use rec_aggregation::flatten_bytecode_claim;
use rec_aggregation::{
    InnerVerified, ReducedBytecodeClaims, compute_bytecode_value_at_for, extract_bytecode_claim_from_input_data,
    reduce_evaluations_for_bytecode,
};

use crate::compilation::{BYTECODE_CLAIM_OFFSET, get_aggregation_bytecode};

pub(crate) fn compute_bytecode_value_at(point: &MultilinearPoint<EF>) -> EF {
    compute_bytecode_value_at_for(get_aggregation_bytecode(), point)
}

pub(crate) fn reduce_bytecode_claims(verified: &[InnerVerified]) -> ReducedBytecodeClaims {
    let bytecode = get_aggregation_bytecode();

    if verified.is_empty() {
        let zero_point = MultilinearPoint(vec![EF::ZERO; bytecode.cumulated_n_vars()]);
        let zero_value = compute_bytecode_value_at(&zero_point);
        return ReducedBytecodeClaims {
            final_claim: Evaluation::new(zero_point, zero_value),
            sumcheck_transcript: vec![],
        };
    }

    let mut claims = Vec::with_capacity(2 * verified.len());
    for v in verified {
        claims.push(extract_bytecode_claim_from_input_data(
            &v.input_data[BYTECODE_CLAIM_OFFSET..],
            bytecode.cumulated_n_vars(),
        ));
        claims.push(v.bytecode_evaluation.clone());
    }
    reduce_evaluations_for_bytecode(bytecode, &claims)
}
