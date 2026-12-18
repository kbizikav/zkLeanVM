// A program that reads masked proofs of itself: base steps, a step over one proof, and a step
// over MAX_CHILDREN of them, each proved masked. Prints what the widest step costs.
// The environment sets RATE (log inverse rate, default 1), MAX_CHILDREN (default 2) and SHAPE
// (log memory, then the table log heights, default "20,19,18,15").
//   cargo test --release -p rec_aggregation --test pcd_step -- --nocapture
use backend::{ArenaVec, PrimeCharacteristicRing, arena_vec, poseidon_hash_slice};
use lean_prover::WhirExecutionProfile;
use lean_vm::{Bytecode, EF, F, try_execute_bytecode};
use rec_aggregation::{RecursiveChildShape, RecursiveVerifierOptions, StepProgram, StepProof};

fn env(name: &str, default: &str) -> Vec<usize> {
    let value = std::env::var(name).unwrap_or_else(|_| default.into());
    value.split(',').map(|part| part.parse().unwrap()).collect()
}

#[test]
fn a_step_reads_masked_proofs_of_its_own_program() {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            // prover/profiles/upstream_100_zk.json, "direct", at the rate asked for
            let profile = WhirExecutionProfile {
                security_bits: 100,
                grinding_bits: 22,
                first_folding_factor: 6,
                subsequent_folding_factor: 4,
                rs_domain_initial_reduction_factor: 2,
                max_num_variables_to_send_coeffs: 5,
                log_inv_rate: env("RATE", "1")[0],
                zk: true,
            };
            let options = RecursiveVerifierOptions {
                horner_evaluation: true,
                fft_poseidon_mds: true,
                extension_subtractions: true,
            };
            let shape = env("SHAPE", "20,19,18,15");
            let shape = RecursiveChildShape {
                log_memory: shape[0],
                table_log_heights: shape[1..].try_into().unwrap(),
            };
            let max_children = env("MAX_CHILDREN", "2")[0];
            let start = std::time::Instant::now();
            let program = StepProgram::compile(profile, options, shape, max_children, "pcd_hash", None, &[]);
            println!(
                "compiled in {:.1} s: bytecode {} (2^{})",
                start.elapsed().as_secs_f64(),
                program.bytecode.unpadded_size(),
                program.bytecode.log_size(),
            );
            // whoever does not compile the program reads its bytecode: the one written
            let written = postcard::to_allocvec(&program.bytecode).unwrap();
            assert_eq!(postcard::from_bytes::<Bytecode>(&written).unwrap(), program.bytecode);
            // and whoever holds its hash beside it reads the same bytecode, with nothing hashed
            let mut read = postcard::Deserializer::from_bytes(&written);
            let hashed = Bytecode::deserialize_hashed(&mut read, *program.bytecode.hash());
            assert_eq!(hashed.unwrap(), program.bytecode);
            // pcd_hash.py: the hash of the number of children, their statements and 8 local values
            let application = |children: &[StepProof], seed: usize| {
                let local: [F; 8] = std::array::from_fn(|i| F::from_usize(seed + i));
                let mut preimage = vec![F::from_usize(children.len())];
                preimage.resize(8, F::ZERO);
                preimage.extend(children.iter().flat_map(|child| child.statement));
                preimage.resize((1 + max_children) * 8, F::ZERO);
                preimage.extend(local);
                (poseidon_hash_slice(&preimage), [("local", vec![local.to_vec()])])
            };

            let mut proofs = vec![];
            // enough base steps for the last one to have MAX_CHILDREN proofs to read
            for children in std::iter::repeat_n(0, max_children.saturating_sub(1)).chain([1, max_children]) {
                let children: Vec<_> = proofs.iter().rev().take(children).cloned().collect();
                let start = std::time::Instant::now();
                let (statement, hints) = application(&children, proofs.len());
                let proof = program
                    .prove(&children, statement, &hints)
                    .unwrap_or_else(|error| panic!("{error:?}"));
                println!(
                    "step over {} proofs: cycles {}, proved (children and result checked) in {:.1} s, proof {} B",
                    children.len(),
                    proof.proof.metadata.as_ref().unwrap().cycles,
                    start.elapsed().as_secs_f64(),
                    proof.proof.proof.proof_size_fe() * 31 / 8,
                );
                proofs.push(proof);
            }

            // The claim a step carries does not tell one without children from the others.
            let zero = |proof: &StepProof| proof.bytecode_claim.point.iter().all(|x| *x == EF::ZERO);
            assert!(!proofs.iter().any(zero));

            // What a receiver refuses: another statement, and a claim that is not the program's.
            let mut wrong = proofs.last().unwrap().clone();
            wrong.statement[0] += F::ONE;
            assert!(program.verify(&wrong).is_err());
            let mut wrong = proofs.last().unwrap().clone();
            wrong.bytecode_claim.value += F::ONE;
            assert!(program.verify(&wrong).is_err());
            // Even the exact same child and application inputs must not identify the reduction.
            let (statement, hints) = application(&proofs[..1], 7);
            let first = program.prove(&proofs[..1], statement, &hints).unwrap();
            let second = program.prove(&proofs[..1], statement, &hints).unwrap();
            assert_eq!(first.statement, second.statement);
            assert_ne!(first.bytecode_claim.point, second.bytecode_claim.point);
            program.verify(&first).unwrap();
            program.verify(&second).unwrap();
            let mut swapped = first;
            swapped.bytecode_claim = second.bytecode_claim;
            assert!(program.verify(&swapped).is_err());

            // Changing just the private nonce must invalidate the original sumcheck.
            let code = &program.bytecode;
            let mut step = program.prepare(&proofs[..1], statement, &hints).unwrap();
            try_execute_bytecode(code, &step.public_input, &step.witness, false).unwrap();
            for (hint, back) in [
                ("child_info", 1),
                ("child_info", 9),
                ("step_info", 1),
                ("pcd_reduction_nonce", 1),
            ] {
                let right = step.witness.hints.entries(code.hint_slot(hint))[0].to_vec();
                let mut wrong = right.clone();
                let at = wrong.len() - back;
                wrong[at] += F::ONE;
                step.witness
                    .hints
                    .insert(code, hint, arena_vec![ArenaVec::from_slice(&wrong)]);
                assert!(
                    try_execute_bytecode(code, &step.public_input, &step.witness, false).is_err(),
                    "{hint} {back}"
                );
                step.witness
                    .hints
                    .insert(code, hint, arena_vec![ArenaVec::from_slice(&right)]);
            }

            // A proof of another program of the chain's shape is not a child.
            let other = StepProgram::compile(
                profile,
                options,
                program.shape.clone(),
                max_children + 1,
                "pcd_hash",
                None,
                &[],
            );
            assert!(other.prove(&proofs[..1], statement, &hints).is_err());
        })
        .unwrap()
        .join()
        .unwrap();
}
