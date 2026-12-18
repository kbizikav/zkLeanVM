use backend::{ArenaVec, PrimeCharacteristicRing, PrimeField32, arena_vec};
use lean_compiler::{ProgramSource, compile_program};
use lean_prover::{
    WhirExecutionProfile, prove_execution::prove_execution_with_profile,
    verify_execution::verify_execution_with_profile,
};
use lean_vm::{ExecutionWitness, F, try_execute_bytecode};
use rec_aggregation::{
    RecursiveChildShape, RecursiveVerifierOptions, compile_lifted_execution_bytecode_for_fixed_shape_with_options,
    lift_execution_proof_with_profiles, prepare_lifted_execution_with_profiles, verify_lifted_execution_proof_with_profiles,
};

#[test]
fn lift_verifies_plain_and_masked_children() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| {
            let child = compile_program(&ProgramSource::Raw(
                "def main():\n    public = 0\n    assert public[0] == 1\n    return\n".into(),
            ));
            // prover/profiles/upstream_100.json, with less grinding
            let plain = WhirExecutionProfile {
                security_bits: 100,
                grinding_bits: 16,
                first_folding_factor: 6,
                subsequent_folding_factor: 4,
                rs_domain_initial_reduction_factor: 2,
                max_num_variables_to_send_coeffs: 5,
                log_inv_rate: 1,
                zk: false,
            };
            let lift_profile = WhirExecutionProfile {
                first_folding_factor: 5,
                rs_domain_initial_reduction_factor: 1,
                max_num_variables_to_send_coeffs: 3,
                log_inv_rate: 4,
                ..plain
            };
            let options = RecursiveVerifierOptions {
                horner_evaluation: true,
                fft_poseidon_mds: true,
                extension_subtractions: true,
            };
            let mut input = [F::ZERO; 8];
            input[0] = F::ONE;

            let masked = WhirExecutionProfile { zk: true, ..plain };
            for child_profile in [plain, masked] {
                let proof =
                    prove_execution_with_profile(&child, &input, &ExecutionWitness::default(), &child_profile, false)
                        .unwrap();
                let (_, raw) =
                    verify_execution_with_profile(&child, &input, proof.proof.clone(), &child_profile).unwrap();
                let shape = RecursiveChildShape::from_verified_raw_proof(&raw).unwrap();
                let lift_code = compile_lifted_execution_bytecode_for_fixed_shape_with_options(
                    &child,
                    &child_profile,
                    &options,
                    &shape,
                );
                let lifted = lift_execution_proof_with_profiles(
                    &child,
                    &lift_code,
                    &input,
                    &proof,
                    &child_profile,
                    &lift_profile,
                    false,
                )
                .unwrap();
                let verified = verify_lifted_execution_proof_with_profiles(
                    &child,
                    &lift_code,
                    &lifted,
                    &child_profile,
                    &lift_profile,
                )
                .unwrap();
                if child_profile.zk {
                    // The guest itself, on a transcript the host would never hand it: the end
                    // of the transcript is the opening's last sumcheck, which only the final
                    // relation of the opening can reject.
                    let (_, guest_input, mut witness) =
                        prepare_lifted_execution_with_profiles(&child, &lift_code, &input, &proof, &child_profile)
                            .unwrap();
                    try_execute_bytecode(&lift_code, &guest_input, &witness, false).unwrap();
                    let transcript = witness.hints.entries(lift_code.hint_slot("proof_transcript"))[0].to_vec();
                    for back in [1, 2, 3, 4, 5, 9, 17] {
                        let mut wrong = transcript.clone();
                        let at = wrong.len() - back * 8;
                        wrong[at] += F::ONE;
                        witness
                            .hints
                            .insert(&lift_code, "proof_transcript", arena_vec![ArenaVec::from_slice(&wrong)]);
                        assert!(
                            try_execute_bytecode(&lift_code, &guest_input, &witness, false).is_err(),
                            "{back}"
                        );
                    }
                    witness.hints.insert(
                        &lift_code,
                        "proof_transcript",
                        arena_vec![ArenaVec::from_slice(&transcript)],
                    );
                    // The guest computes with the pads' weights before it can know them:
                    // it must hold every one it is handed to the opening's point.
                    let weights = witness.hints.entries(lift_code.hint_slot("zk_pad_weights"))[0].to_vec();
                    for at in [0, 7, weights.len() / 2, weights.len() - 1] {
                        let mut wrong = weights.clone();
                        wrong[at] += F::ONE;
                        witness
                            .hints
                            .insert(&lift_code, "zk_pad_weights", arena_vec![ArenaVec::from_slice(&wrong)]);
                        assert!(
                            try_execute_bytecode(&lift_code, &guest_input, &witness, false).is_err(),
                            "{at}"
                        );
                    }
                }
                println!(
                    "masked {}: child proof {} field elements, lift bytecode {}, cycles {}, lift dimensions {:?}",
                    child_profile.zk,
                    proof.proof.proof_size_fe(),
                    lift_code.unpadded_size(),
                    lifted.proof.metadata.as_ref().unwrap().cycles,
                    verified.raw_proof.transcript[..5]
                        .iter()
                        .map(|v| v.as_canonical_u32())
                        .collect::<Vec<_>>(),
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
