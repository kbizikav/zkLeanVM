// One step of a zero-knowledge chain: a lift that is itself proved masked reads a masked proof,
// and the next one reads that. Prints what a step costs. RATE (log inverse rate, default 1),
// STEPS (default 2) and CHILD_CYCLES_LOG (pads the first child, default none) are read from
// the environment; STEP_TABLE_LOGS (as "20,19,16") pads every step's tables, to see a step
// that does more than read one proof.
//   cargo test --release -p rec_aggregation --test zk_chain -- --nocapture
use backend::{PrimeCharacteristicRing, PrimeField32};
use lean_compiler::{ProgramSource, compile_program};
use lean_prover::{
    WhirExecutionProfile, prove_execution::prove_execution_with_profile,
    verify_execution::verify_execution_with_profile,
};
use lean_vm::{ALL_TABLES, ExecutionWitness, F};
use rec_aggregation::{
    LiftedExecutionProof, RecursiveChildShape, RecursiveVerifierOptions,
    compile_lifted_execution_bytecode_for_fixed_shape_with_options, prepare_lifted_execution_with_profiles,
    verify_lifted_execution_proof_with_profiles,
};

fn env(name: &str, default: usize) -> usize {
    std::env::var(name).map_or(default, |value| value.parse().unwrap())
}

#[test]
fn a_masked_lift_reads_a_masked_lift() {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            // prover/profiles/upstream_100_zk.json, "direct", at the rate asked for
            let masked = WhirExecutionProfile {
                security_bits: 100,
                grinding_bits: 22,
                first_folding_factor: 6,
                subsequent_folding_factor: 4,
                rs_domain_initial_reduction_factor: 2,
                max_num_variables_to_send_coeffs: 5,
                log_inv_rate: env("RATE", 1),
                zk_whir: env("ZK", 1) == 1,
                zk_piop: env("ZK", 1) == 1,
            };
            let options = RecursiveVerifierOptions {
                horner_evaluation: true,
                fft_poseidon_mds: true,
                extension_subtractions: true,
            };
            let mut program = compile_program(&ProgramSource::Raw(
                "def main():\n    public = 0\n    assert public[0] == 1\n    return\n".into(),
            ));
            let mut input = [F::ZERO; 8];
            input[0] = F::ONE;
            let mut witness = ExecutionWitness::default();
            if let Some(log) = std::env::var("CHILD_CYCLES_LOG").ok().map(|v| v.parse().unwrap()) {
                witness.min_table_log_n_rows = [(ALL_TABLES[0], log)].into();
            }
            let mut proof = prove_execution_with_profile(&program, &input, &witness, &masked, false).unwrap();

            for step in 1..=env("STEPS", 2) {
                let (_, raw) = verify_execution_with_profile(&program, &input, proof.proof.clone(), &masked).unwrap();
                let shape = RecursiveChildShape::from_verified_raw_proof(&raw).unwrap();
                let lift = compile_lifted_execution_bytecode_for_fixed_shape_with_options(
                    &program, &masked, &options, &shape,
                );
                let start = std::time::Instant::now();
                let (info, lift_input, mut witness) =
                    prepare_lifted_execution_with_profiles(&program, &lift, &input, &proof, &masked).unwrap();
                if let Ok(logs) = std::env::var("STEP_TABLE_LOGS") {
                    witness.min_table_log_n_rows =
                        ALL_TABLES.into_iter().zip(logs.split(',').map(|log| log.parse().unwrap())).collect();
                }
                let step_proof = prove_execution_with_profile(&lift, &lift_input, &witness, &masked, false).unwrap();
                let lifted = LiftedExecutionProof { info, proof: step_proof };
                let seconds = start.elapsed().as_secs_f64();
                let verified =
                    verify_lifted_execution_proof_with_profiles(&program, &lift, &lifted, &masked, &masked).unwrap();
                println!(
                    "step {step}: child shape {:?} (memory 2^{}), child proof {} B, step bytecode {}, cycles {}, \
                     proved in {seconds:.1} s, step proof {} B, step dimensions {:?}",
                    shape.table_log_heights,
                    shape.log_memory,
                    proof.proof.proof_size_fe() * 31 / 8,
                    lift.unpadded_size(),
                    lifted.proof.metadata.as_ref().unwrap().cycles,
                    lifted.proof.proof.proof_size_fe() * 31 / 8,
                    verified.raw_proof.transcript[..5].iter().map(|v| v.as_canonical_u32()).collect::<Vec<_>>(),
                );
                (program, input, proof) = (lift, verified.input_data_hash, lifted.proof);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
