use backend::PrimeCharacteristicRing;
use lean_compiler::{ProgramSource, compile_program};
use lean_prover::{
    WhirExecutionProfile,
    prove_execution::prove_execution_with_profile, verify_execution::verify_execution_with_profile,
};
use lean_vm::{ExecutionWitness, F, PUBLIC_INPUT_LEN};

#[test]
fn zk_execution_round_trip() {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let bytecode = compile_program(&ProgramSource::Raw(
                "def main():\n    public = 0\n    assert public[0] == 1\n    return\n".to_string(),
            ));
            // The application layer's profile (prover/profiles/upstream_100.json, "direct"),
            // with less grinding.
            let plain_profile = WhirExecutionProfile {
                security_bits: 100,
                grinding_bits: 16,
                first_folding_factor: 6,
                subsequent_folding_factor: 4,
                rs_domain_initial_reduction_factor: 2,
                max_num_variables_to_send_coeffs: 5,
                log_inv_rate: 1,
                zk: false,
            };
            let profile = WhirExecutionProfile {
                zk: true,
                ..plain_profile
            };
            let mut input = [F::ZERO; PUBLIC_INPUT_LEN];
            input[0] = F::ONE;
            let witness = ExecutionWitness::default();

            let prove = || prove_execution_with_profile(&bytecode, &input, &witness, &profile, false).unwrap();
            let mut masked = prove().proof;
            let plain = prove_execution_with_profile(&bytecode, &input, &witness, &plain_profile, false).unwrap();
            println!(
                "proof: {} field elements masked, {} plain",
                masked.proof_size_fe(),
                plain.proof.proof_size_fe()
            );
            let (details, _) = verify_execution_with_profile(&bytecode, &input, masked.clone(), &profile).unwrap();
            assert!(!details.zk_pad_weights.is_empty());

            let mut changed_input = input;
            changed_input[1] = F::ONE;
            assert!(verify_execution_with_profile(&bytecode, &changed_input, masked.clone(), &profile).is_err());
            let mut changed_profile = profile;
            changed_profile.security_bits -= 1;
            assert!(verify_execution_with_profile(&bytecode, &input, masked.clone(), &changed_profile).is_err());
            // The two modes do not verify each other's proofs.
            assert!(verify_execution_with_profile(&bytecode, &input, masked.clone(), &plain_profile).is_err());
            assert!(verify_execution_with_profile(&bytecode, &input, plain.proof, &profile).is_err());

            // Any changed field element is rejected, wherever it is.
            let n = masked.transcript_mut().len();
            for at in (0..n).step_by(n / 61) {
                let mut wrong = masked.clone();
                wrong.transcript_mut()[at] += F::ONE;
                assert!(
                    verify_execution_with_profile(&bytecode, &input, wrong, &profile).is_err(),
                    "{at}"
                );
            }
            // Two proofs of the same statement share the sizes they start with and nothing else:
            // every other field element is masked or a commitment to masked data.
            let mut again = prove().proof;
            let (a, b) = (masked.transcript_mut(), again.transcript_mut());
            let same = a.iter().zip(b.iter()).filter(|(x, y)| x == y).count();
            println!("{same} of {n} field elements repeat between two masked proofs");
            assert!(a.len() == b.len() && same < 16);
        })
        .unwrap()
        .join()
        .unwrap();
}
