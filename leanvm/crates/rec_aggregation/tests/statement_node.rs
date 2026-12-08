// A terminal node over the chains of two step programs that state the same thing: each chain is
// lifted by the one lift of both, and the node's claim of the program below the lift is of the two
// as a pair. Then the same with another program in place of the second: the proofs of the first
// are read as they were, and the node compiled for the pair they were in refuses the new one.
//   cargo test --release -p rec_aggregation --test statement_node -- --nocapture
use backend::PrimeCharacteristicRing;
use lean_prover::WhirExecutionProfile;
use lean_vm::{F, try_execute_bytecode};
use rec_aggregation::{
    RecursiveChildShape, RecursiveVerifierOptions, StepProgram,
    compile_terminal_statement_node_bytecode_for_fixed_shape_with_options, pair_bytecode,
    prepare_terminal_statement_node_with_profiles, prove_terminal_statement_node_grouped_logup_with_preprocessing,
    terminal_c1_fixed_programs, verify_lifted_execution_proof_with_profiles,
    verify_terminal_binary_node_grouped_logup_with_preprocessing,
};

// A rule that states what it is handed. SALT is in the program and in nothing it states: two
// programs of one size that differ in it.
const RULE: &str = "
SALT = SALT_PLACEHOLDER


def step_statement(n_children, child_statements, max_children: Const, statement):
    hint_witness(\"stated\", statement)
    salt = Array(1)
    salt[0] = SALT
    return
";

#[test]
fn a_node_reads_the_chains_of_two_programs_that_state_the_same() {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            // prover/profiles/upstream_100_zk.json
            let direct = WhirExecutionProfile {
                security_bits: 100,
                grinding_bits: 22,
                first_folding_factor: 6,
                subsequent_folding_factor: 4,
                rs_domain_initial_reduction_factor: 2,
                max_num_variables_to_send_coeffs: 5,
                log_inv_rate: 1,
                zk_whir: true,
                zk_piop: true,
            };
            let lift = WhirExecutionProfile {
                grinding_bits: 24,
                first_folding_factor: 5,
                rs_domain_initial_reduction_factor: 1,
                max_num_variables_to_send_coeffs: 3,
                log_inv_rate: 4,
                zk_whir: false,
                zk_piop: false,
                ..direct
            };
            let node = WhirExecutionProfile {
                grinding_bits: 28,
                max_num_variables_to_send_coeffs: 6,
                log_inv_rate: 6,
                ..lift
            };
            let options = RecursiveVerifierOptions {
                horner_evaluation: true,
                fft_poseidon_mds: true,
                extension_subtractions: true,
            };
            let shape = RecursiveChildShape {
                log_memory: 20,
                table_log_heights: [19, 18, 15],
            };
            let program = |salt: usize| {
                StepProgram::compile(direct, options, shape.clone(), 2, "rule", Some(RULE), &[("SALT_PLACEHOLDER", salt)])
            };
            let programs = [program(1), program(2), program(3)];
            let [first, second, third] = &programs;
            assert_ne!(first.bytecode, second.bytecode);
            assert!(first.shares_lift_with(second) && first.shares_lift_with(third));

            let statement: [F; 8] = std::array::from_fn(|i| F::from_usize(100 + i));
            let lift_code = first.compile_lift(options);
            let lifted = programs.each_ref().map(|program| {
                let proof = program.prove(&[], statement, &[("stated", vec![statement.to_vec()])]).unwrap();
                let lifted = program.lift(&lift_code, &proof, &lift).unwrap();
                let verified =
                    verify_lifted_execution_proof_with_profiles(&program.bytecode, &lift_code, &lifted, &direct, &lift);
                (lifted, RecursiveChildShape::from_verified_raw_proof(&verified.unwrap().raw_proof).unwrap())
            });
            let lift_shape = &lifted[0].1;
            assert!(lifted.iter().all(|(_, shape)| shape == lift_shape));

            let node_of = |halves: [&StepProgram; 2]| {
                compile_terminal_statement_node_bytecode_for_fixed_shape_with_options(
                    halves.map(|half| &half.bytecode),
                    &direct,
                    &lift_code,
                    &lift,
                    &options,
                    lift_shape,
                )
            };
            // (first, second), then (first, third): the first program's lift is read in both
            for (other, lifted_other) in [(second, &lifted[1].0), (third, &lifted[2].0)] {
                let halves = [&first.bytecode, &other.bytecode];
                let pair = pair_bytecode(halves);
                let node_code = node_of([first, other]);
                let fixed = terminal_c1_fixed_programs(&pair, &lift_code, &node_code, &node).unwrap();
                let secondary = fixed.preprocess_keccak240();
                let preprocessing = fixed.verifier_preprocessing_with_root(secondary.root);
                let start = std::time::Instant::now();
                let root = prove_terminal_statement_node_grouped_logup_with_preprocessing(
                    halves,
                    &pair,
                    &lift_code,
                    &node_code,
                    [&lifted[0].0, lifted_other],
                    &direct,
                    &lift,
                    &node,
                    fixed,
                    secondary,
                    false,
                )
                .unwrap();
                println!(
                    "node: cycles {}, proved in {:.1} s",
                    root.proof.metadata.as_ref().unwrap().cycles,
                    start.elapsed().as_secs_f64()
                );
                assert_eq!(root.info.application_root, statement);
                verify_terminal_binary_node_grouped_logup_with_preprocessing(
                    &pair, &lift_code, &node_code, &root, &lift, &node, &preprocessing,
                )
                .unwrap();
            }

            // The guest of the node of (first, second), on the lifts of first and third: the
            // third's lift is a proof of the lift it reads, and it is the capacity and the claim
            // it carries that are not the second program's.
            let old = node_of([first, second]);
            let halves = [&first.bytecode, &third.bytecode];
            let (_, public_input, witness) = prepare_terminal_statement_node_with_profiles(
                halves,
                &pair_bytecode(halves),
                &lift_code,
                &node_of([first, third]),
                [&lifted[0].0, &lifted[2].0],
                &direct,
                &lift,
            )
            .unwrap();
            assert!(try_execute_bytecode(&node_of([first, third]), &public_input, &witness, false).is_ok());
            assert!(try_execute_bytecode(&old, &public_input, &witness, false).is_err());
        })
        .unwrap()
        .join()
        .unwrap();
}
