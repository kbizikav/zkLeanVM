//! One terminal node's proof for both verifiers of it: for `formalization`'s `terminal-check`, the
//! proof with what its verifier is given and the two claims and the capacity its input is built
//! from (`../leanvm/target/lean_node_vectors/0/proof.json`, and beside it the node's, the lift's
//! and the two steps' programs, `*_program.json`); for the Solidity verifier, the
//! calldata (`../verifier/testdata/lean_node/calldata.bin`, read by LeanVector.t.sol). The node
//! is as in rec_aggregation's statement_node.rs. `formalization/check-all.sh vectors` runs all three.
//! `guest.json` contains the synthetic node memory and both Lift proofs for the Lean reader test.
//!   cargo test --release --manifest-path terminal/Cargo.toml -- --ignored --nocapture
use backend::{BasedVectorSpace, PrimeField32, WhirConfig};
use lean_prover::{
    TWO_COMMITMENT_WHIR_BATCHING_POW_BITS, WhirExecutionProfile,
    two_commitment_fiat_shamir_domain_sep,
};
use lean_vm::{EF, F};
use rec_aggregation::*;

const RULE: &str = "
SALT = SALT_PLACEHOLDER


def step_statement(n_children, child_statements, max_children: Const, statement):
    hint_witness(\"stated\", statement)
    salt = Array(1)
    salt[0] = SALT
    return
";

fn list<T>(items: impl IntoIterator<Item = T>, f: impl Fn(T) -> String) -> String {
    format!(
        "[{}]",
        items.into_iter().map(f).collect::<Vec<_>>().join(",")
    )
}

fn fe(xs: &[F]) -> String {
    list(xs, |x| x.as_canonical_u32().to_string())
}

fn proof_json(proof: &backend::RawProof<F>) -> String {
    let openings = list(&proof.merkle_openings, |o| {
        format!(
            "{{\"leaf_data\":{},\"path\":{}}}",
            fe(&o.leaf_data),
            list(&o.path, |d| fe(d))
        )
    });
    format!(
        "{{\"transcript\":{},\"merkle_openings\":{openings}}}",
        fe(&proof.transcript)
    )
}

fn ef(x: &EF) -> String {
    fe(x.as_basis_coefficients_slice())
}

fn efs(xs: &[EF]) -> String {
    list(xs, ef)
}

fn whir_config(config: &WhirConfig<EF>, max_send: usize) -> String {
    let rounds = list(0..=config.n_rounds(), |i| {
        let folding_pow_bits = match i {
            0 => config.starting_folding_pow_bits,
            _ => config.round_parameters[i - 1].folding_pow_bits,
        };
        let (num_queries, ood_samples, query_pow_bits) = match config.round_parameters.get(i) {
            Some(round) => (round.num_queries, round.ood_samples, round.query_pow_bits),
            None => (config.final_queries, 0, config.final_query_pow_bits),
        };
        format!(
            "{{\"num_queries\":{num_queries},\"ood_samples\":{ood_samples},\"query_pow_bits\":{query_pow_bits},\"folding_pow_bits\":{folding_pow_bits}}}"
        )
    });
    format!(
        "{{\"log_inv_rate\":{},\"num_variables\":{},\"commitment_ood_samples\":{},\"first_folding_factor\":{},\"subsequent_folding_factor\":{},\"max_num_variables_to_send_coeffs\":{max_send},\"rs_domain_initial_reduction_factor\":{},\"rounds\":{rounds}}}",
        config.starting_log_inv_rate,
        config.num_variables,
        config.commitment_ood_samples,
        config.folding_factor.at_round(0),
        config.folding_factor.at_round(1),
        config.rs_domain_initial_reduction_factor,
    )
}

/// A program's instructions and labels, as `formalization/tools/gen_program.py` reads them (the form of
/// lean_prover's `dump_program_for_lean`).
fn program_json(bytecode: &lean_vm::Bytecode) -> String {
    use lean_vm::{
        ExtensionOp, Hint, Instruction, MemOrConstant, MemOrFpOrConstant, Operation,
        PrecompileCompTimeArgs,
    };
    let moc = |o: &MemOrConstant| match o {
        MemOrConstant::MemoryAfterFp { offset } => format!("{{\"m\":{offset}}}"),
        MemOrConstant::Constant(c) => format!("{{\"c\":{}}}", c.as_canonical_u32()),
    };
    let op = |o: &MemOrFpOrConstant| match o {
        MemOrFpOrConstant::MemoryAfterFp { offset } => format!("{{\"m\":{offset}}}"),
        MemOrFpOrConstant::FpRelative { offset } => format!("{{\"fp\":{offset}}}"),
        MemOrFpOrConstant::Constant(c) => format!("{{\"c\":{}}}", c.as_canonical_u32()),
    };
    let code = list(bytecode.code(), |entry| match &entry.instruction {
        Instruction::Computation {
            operation,
            arg_a,
            arg_c,
            res,
        } => format!(
            "{{\"op\":\"{}\",\"a\":{},\"c\":{},\"res\":{}}}",
            match operation {
                Operation::Add => "add",
                Operation::Mul => "mul",
            },
            moc(arg_a),
            op(arg_c),
            moc(res)
        ),
        Instruction::Deref {
            shift_0,
            shift_1,
            res,
        } => {
            format!(
                "{{\"op\":\"deref\",\"s0\":{shift_0},\"s1\":{shift_1},\"res\":{}}}",
                op(res)
            )
        }
        Instruction::Jump {
            condition,
            dest,
            updated_fp,
            ..
        } => format!(
            "{{\"op\":\"jump\",\"cond\":{},\"dest\":{},\"fp\":{}}}",
            moc(condition),
            moc(dest),
            op(updated_fp)
        ),
        Instruction::Precompile(p) => {
            let head = match p.data {
                PrecompileCompTimeArgs::Poseidon16 {
                    half_output,
                    hardcoded_offset_left,
                    permute,
                } => format!(
                    "\"op\":\"poseidon\",\"half\":{half_output},\"left\":{},\"permute\":{permute}",
                    hardcoded_offset_left.map_or("null".to_string(), |o| o.to_string())
                ),
                PrecompileCompTimeArgs::ExtensionOp { size, mode } => format!(
                    "\"op\":\"ext\",\"size\":{size},\"be\":{},\"kind\":\"{}\"",
                    mode.flag_be,
                    match mode.op {
                        ExtensionOp::Add => "add",
                        ExtensionOp::DotProduct => "dot",
                        ExtensionOp::Eq => "eq",
                    }
                ),
            };
            format!(
                "{{{head},\"a\":{},\"b\":{},\"res\":{}}}",
                op(&p.arg_0),
                op(&p.arg_1),
                op(&p.res)
            )
        }
    });
    let labels = list(
        bytecode.code().iter().enumerate().flat_map(|(pc, entry)| {
            entry.hints.iter().filter_map(move |hint| match hint {
                Hint::Label { label } => Some(format!("[\"{label}\",{pc}]")),
                _ => None,
            })
        }),
        |label| label,
    );
    format!("{{\"code\":{code},\"labels\":{labels}}}")
}

#[test]
#[ignore]
fn dump_node_vector_for_lean() {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            let direct = WhirExecutionProfile {
                security_bits: 100,
                grinding_bits: 22,
                first_folding_factor: 6,
                subsequent_folding_factor: 4,
                rs_domain_initial_reduction_factor: 2,
                max_num_variables_to_send_coeffs: 5,
                log_inv_rate: 1,
                zk: true,
            };
            let lift = WhirExecutionProfile {
                grinding_bits: 24,
                first_folding_factor: 5,
                rs_domain_initial_reduction_factor: 1,
                max_num_variables_to_send_coeffs: 3,
                log_inv_rate: 4,
                zk: false,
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
            let programs = [program(1), program(2)];
            let statement: [F; 8] = std::array::from_fn(|i| <F as backend::PrimeCharacteristicRing>::from_usize(100 + i));
            let lift_code = programs[0].compile_lift(options);
            let lifted = programs.each_ref().map(|program| {
                let proof = program.prove(&[], statement, &[("stated", vec![statement.to_vec()])]).unwrap();
                let lifted = program.lift(&lift_code, &proof, &lift).unwrap();
                let verified =
                    verify_lifted_execution_proof_with_profiles(&program.bytecode, &lift_code, &lifted, &direct, &lift);
                let raw = verified.unwrap().raw_proof;
                let shape = RecursiveChildShape::from_verified_raw_proof(&raw).unwrap();
                (lifted, shape, proof_json(&raw))
            });
            let halves = [&programs[0].bytecode, &programs[1].bytecode];
            let pair = pair_bytecode(halves);
            let node_code = compile_terminal_statement_node_bytecode_for_fixed_shape_with_options(
                halves, &direct, &lift_code, &lift, &options, &lifted[0].1,
            );
            let fixed = terminal_c1_fixed_programs(&pair, &lift_code, &node_code, &node).unwrap();
            let secondary = fixed.preprocess_keccak240();
            let preprocessing = fixed.verifier_preprocessing_with_root(secondary.root);
            let root = prove_terminal_statement_node_grouped_logup_with_preprocessing(
                halves,
                &pair,
                &lift_code,
                &node_code,
                [&lifted[0].0, &lifted[1].0],
                &direct,
                &lift,
                &node,
                fixed,
                secondary,
                false,
            )
            .unwrap();
            let verified = verify_terminal_binary_node_grouped_logup_with_preprocessing(
                &pair, &lift_code, &node_code, &root, &lift, &node, &preprocessing,
            )
            .unwrap();

            // Recreate the node memory independently of the Lean reader's offsets.
            let (_, input, witness) = prepare_terminal_statement_node_with_profiles(
                halves,
                &pair,
                &lift_code,
                &node_code,
                [&lifted[0].0, &lifted[1].0],
                &direct,
                &lift,
            )
            .unwrap();
            let execution = lean_vm::execute_bytecode(&node_code, &input, &witness, false);
            let fp = execution.fps[0];
            let trace = lean_prover::get_execution_trace(&node_code, execution, &witness.min_table_log_n_rows);
            let guest = format!(
                "{{\"fp\":{fp},\"memory\":{},\"lifts\":[{},{}]}}",
                fe(&trace.memory),
                lifted[0].2,
                lifted[1].2,
            );

            // what the verifier was given, as it built it
            let n_vars = preprocessing.num_variables;
            let region = terminal_binary_node_public_memory(&pair, &lift_code, &root.info, &lift).unwrap();
            let statements = preprocessing.public_statements(&root.info).unwrap();
            let bindings =
                terminal_c1_statement_public_memory_bindings_for_dimension(&pair, &lift_code, n_vars).unwrap();
            let prefix = terminal_c1_execution_program_prefix(&node_code, n_vars).unwrap();
            let capacity = two_commitment_fiat_shamir_domain_sep(
                &node,
                &node_code,
                n_vars,
                preprocessing.actual_data_len,
                &statements,
                &bindings,
                &prefix,
                TWO_COMMITMENT_WHIR_BATCHING_POW_BITS,
            );
            let configs = list(
                (10..=30).filter(|&n| node.validate_for_n_vars(n).is_ok()),
                |n| whir_config(&WhirConfig::new(&node.whir_config(), n), node.max_num_variables_to_send_coeffs),
            );
            let claim = |c: &backend::Evaluation<EF>| format!("{{\"point\":{},\"value\":{}}}", efs(&c.point.0), ef(&c.value));
            let json = format!(
                "{{\"capacity\":{},\"profile\":{{\"security_bits\":{},\"grinding_bits\":{},\"first_folding_factor\":{},\"subsequent_folding_factor\":{},\"rs_domain_initial_reduction_factor\":{},\"max_num_variables_to_send_coeffs\":{},\"log_inv_rate\":{}}},\"bytecode_log_size\":{},\"public_input\":{},\"region\":{{\"start\":{},\"values\":{}}},\"fixed\":{{\"num_variables\":{n_vars},\"root\":{},\"statements\":{},\"bindings\":{},\"program_prefix\":{}}},\"whir_configs\":{configs},\"proof\":{},\"node\":{{\"spark\":{},\"lift\":{},\"cap\":{}}}}}",
                fe(&capacity),
                node.security_bits,
                node.grinding_bits,
                node.first_folding_factor,
                node.subsequent_folding_factor,
                node.rs_domain_initial_reduction_factor,
                node.max_num_variables_to_send_coeffs,
                node.log_inv_rate,
                node_code.log_size(),
                fe(&root.info.application_root),
                region.start,
                fe(&region.values),
                fe(&preprocessing.expected_keccak240_root),
                list(&statements, |s| format!(
                    "{{\"total_num_variables\":{},\"point\":{},\"values\":{},\"is_next\":{}}}",
                    s.total_num_variables,
                    efs(&s.point.0),
                    list(&s.values, |v| format!("[{},{}]", v.selector, ef(&v.value))),
                    s.is_next,
                )),
                list(&bindings, |b| format!(
                    "{{\"offset\":{},\"prefix\":{}}}",
                    b.public_memory_offset,
                    efs(&b.point_prefix)
                )),
                efs(&prefix),
                proof_json(&verified.raw_proof),
                claim(&root.info.original_bytecode_claim),
                claim(&root.info.child_bytecode_claim),
                fe(&lift.fiat_shamir_domain_sep(&lift_code)),
            );
            let variables = super::report("node", &node_code, &root.proof, &verified.raw_proof, 0.0, &node, &|_| ());
            let config = WhirConfig::<EF>::new(&node.whir_config(), variables);
            let calldata =
                super::export::calldata([&pair, &lift_code, &node_code], &node, &preprocessing, &root, &verified, &config);
            let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
            let listings = [&node_code, &lift_code, &programs[0].bytecode, &programs[1].bytecode].map(program_json);
            // The constants the node takes from the step programs, for `gen_program.py --holes`.
            let (half_caps, pair_cap) = terminal_statement_node_capacities(halves, &direct);
            let list = |cap: &[F; 8]| {
                let values = cap.iter().map(|x| x.as_canonical_u32().to_string()).collect::<Vec<_>>();
                format!("[{}]", values.join(", "))
            };
            let caps = format!(
                "{{\"half\": [{}, {}], \"pair\": {}}}\n",
                list(&half_caps[0]),
                list(&half_caps[1]),
                list(&pair_cap)
            );
            for (dir, name, data) in [
                ("leanvm/target/lean_node_vectors/0", "proof.json", json.as_bytes()),
                ("leanvm/target/lean_node_vectors/0", "guest.json", guest.as_bytes()),
                ("leanvm/target/lean_node_vectors/0", "node_program.json", listings[0].as_bytes()),
                ("leanvm/target/lean_node_vectors/0", "node_caps.json", caps.as_bytes()),
                ("leanvm/target/lean_node_vectors/0", "lift_program.json", listings[1].as_bytes()),
                ("leanvm/target/lean_node_vectors/0", "step0_program.json", listings[2].as_bytes()),
                ("leanvm/target/lean_node_vectors/0", "step1_program.json", listings[3].as_bytes()),
                ("verifier/testdata/lean_node", "calldata.bin", &calldata[..]),
            ] {
                std::fs::create_dir_all(repo.join(dir)).unwrap();
                std::fs::write(repo.join(dir).join(name), data).unwrap();
                println!("wrote {dir}/{name}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
