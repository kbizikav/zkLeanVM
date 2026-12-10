//! The last layers of a chain of proofs: the lift of its last proof and a terminal binary node
//! (Keccak, grouped LogUp) over the lift, with native verification of every layer, and the
//! export the Solidity verifier takes. On wasm, the provers' allocator and thread pool.
mod export;
#[cfg(test)]
mod lean_vector;
#[cfg(target_arch = "wasm32")]
mod thread_cache;

#[cfg(target_arch = "wasm32")]
#[global_allocator]
static ALLOCATOR: thread_cache::ThreadCache = thread_cache::ThreadCache;

use backend::{Air, PrimeField32, RawProof, WhirConfig};
use lean_prover::{WhirExecutionProfile, prove_execution::ExecutionProof};
use lean_vm::{Bytecode, EF, F};
use rec_aggregation::*;

#[derive(serde::Deserialize)]
pub struct Profiles {
    pub direct: WhirExecutionProfile,
    pub lift: WhirExecutionProfile,
    pub node: WhirExecutionProfile,
    pub verifier_options: RecursiveVerifierOptions,
    /// Aggregation table heights (execution, extension op, Poseidon) are padded up to these, so
    /// that every signature count that fits has one proof shape, hence one program id.
    pub min_table_logs: [usize; lean_vm::N_TABLES],
}

/// Seconds since some fixed point. `Instant` panics on wasm32-unknown-unknown.
pub fn now() -> f64 {
    #[cfg(target_arch = "wasm32")]
    return js_sys::Date::now() / 1000.0;
    #[cfg(not(target_arch = "wasm32"))]
    {
        static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
        START.get_or_init(std::time::Instant::now).elapsed().as_secs_f64()
    }
}

/// Describes one proved layer and returns the number of variables of its stacked polynomial.
pub fn report(
    name: &str,
    code: &Bytecode,
    proof: &ExecutionProof,
    raw: &RawProof<F>,
    seconds: f64,
    profile: &WhirExecutionProfile,
    log: &dyn Fn(&str),
) -> usize {
    let dims: Vec<usize> =
        raw.transcript[..2 + lean_vm::N_TABLES].iter().map(|v| v.as_canonical_u32() as usize).collect();
    let mut entries = 0;
    let mut tallest = code.code().len();
    for (i, table) in lean_vm::ALL_TABLES.iter().enumerate() {
        entries += table.n_columns() << dims[i + 2];
        tallest = tallest.max(1 << dims[i + 2]);
    }
    let variables = ((2usize << dims[1]) + tallest + entries).next_power_of_two().ilog2() as usize;
    log(&format!(
        "{name}: {seconds:.3} s, proof {} B, bytecode {} (2^{}), cycles {}, log memory {}, table logs {:?}, stacked 2^{variables}, peak memory {:.2} GiB",
        postcard::to_allocvec(&proof.proof).unwrap().len(),
        code.unpadded_size(),
        code.code().len().ilog2(),
        proof.metadata.as_ref().unwrap().cycles,
        dims[1],
        &dims[2..],
        system_info::peak_rss_bytes() as f64 / (1u64 << 30) as f64,
    ));
    let mut config = WhirConfig::<EF>::new(&profile.whir_config(), variables);
    let mut hiding = String::new();
    if profile.zk_whir {
        let zk = lean_prover::zk_whir_config(&profile.whir_config(), variables).unwrap();
        hiding = format!(" (hiding, {} spot checks on the masks)", zk.mask_queries);
        config = zk.whir;
    }
    log(&format!(
        "  whir{hiding}: rate 1/{}, rounds (queries, query pow, folding pow) {:?}, final ({}, {})",
        1 << profile.log_inv_rate,
        config.round_parameters.iter().map(|r| (r.num_queries, r.query_pow_bits, r.folding_pow_bits)).collect::<Vec<_>>(),
        config.final_queries,
        config.final_query_pow_bits,
    ));
    variables
}

/// Proves the terminal node over a lifted proof of `child`, read twice, and returns the
/// calldata of `verify(program, proof)` for the Solidity verifier. `lift_raw` is the lift's proof
/// as verified.
pub fn terminal(
    child: &Bytecode,
    lift_code: &Bytecode,
    lifted: &LiftedExecutionProof,
    lift_raw: &RawProof<F>,
    profiles: &Profiles,
    log: &dyn Fn(&str),
) -> Vec<u8> {
    // ponytail: the same lifted proof fills both child slots; aggregate two halves when
    // there are two proofs to read.
    node(None, child, lift_code, [lifted, lifted], lift_raw, profiles, log)
}

/// The terminal node over `lifted`, and its calldata. `child` is the program below the lift.
/// With `halves`, the node is a statement node: `lifted[i]` is of a chain of `halves[i]`, `child`
/// is their pair, and the proof's `applicationRoot` is what both chains state, as it is.
fn node(
    halves: Option<[&Bytecode; 2]>,
    child: &Bytecode,
    lift_code: &Bytecode,
    lifted: [&LiftedExecutionProof; 2],
    lift_raw: &RawProof<F>,
    profiles: &Profiles,
    log: &dyn Fn(&str),
) -> Vec<u8> {
    let Profiles { direct, lift, node, verifier_options: options, .. } = profiles;
    let lift_shape = RecursiveChildShape::from_verified_raw_proof(lift_raw).unwrap();

    let node_code = match halves {
        Some(halves) => compile_terminal_statement_node_bytecode_for_fixed_shape_with_options(
            halves,
            direct,
            lift_code,
            lift,
            options,
            &lift_shape,
        ),
        None => compile_terminal_binary_node_bytecode_for_fixed_shape_with_options(child, lift_code, lift, options, &lift_shape),
    };
    // ponytail: assumes the minimal dimension; a node whose stack outgrows it needs
    // terminal_c1_fixed_programs_for_dimension with the node's own dimension.
    let fixed = terminal_c1_fixed_programs(child, lift_code, &node_code, node).unwrap();
    let secondary = fixed.preprocess_keccak240();
    let preprocessing = fixed.verifier_preprocessing_with_root(secondary.root);
    let t = now();
    let root = match halves {
        Some(halves) => prove_terminal_statement_node_grouped_logup_with_preprocessing(
            halves, child, lift_code, &node_code, lifted, direct, lift, node, fixed, secondary, false,
        ),
        None => prove_terminal_binary_node_grouped_logup_with_preprocessing(
            child, lift_code, &node_code, lifted, direct, lift, node, fixed, secondary, false,
        ),
    }
    .unwrap();
    let seconds = now() - t;
    let verified = verify_terminal_binary_node_grouped_logup_with_preprocessing(
        child, lift_code, &node_code, &root, lift, node, &preprocessing,
    )
    .unwrap();
    let variables = report("terminal node", &node_code, &root.proof, &verified.raw_proof, seconds, node, log);
    log("native verification passed at every layer");

    let config = WhirConfig::<EF>::new(&node.whir_config(), variables);
    export::calldata([child, lift_code, &node_code], node, &preprocessing, &root, &verified, &config)
}

/// The calldata of the Solidity verifier for the last proofs of two chains of steps
/// (`rec_aggregation::StepProgram`), each of its own program, which state the same thing: their
/// lifts, then a terminal node whose `applicationRoot` is that statement as it is. The programs
/// are of one size, shape and profile, and the proof's program is of the two as a pair: with
/// another program in place of one of them, the proofs of the other are read as they were.
pub fn step_calldata(chains: [(&StepProgram, &StepProof); 2], profiles: &Profiles, log: &dyn Fn(&str)) -> Vec<u8> {
    let programs = chains.map(|(program, _)| program);
    assert!(programs[0].shares_lift_with(programs[1]), "one lift reads the chains of both programs");
    let lift_code = programs[0].compile_lift(profiles.verifier_options);
    let [first, second] = chains.map(|(program, proof)| {
        let t = now();
        let lifted = program.lift(&lift_code, proof, &profiles.lift).unwrap();
        let seconds = now() - t;
        let verified = verify_lifted_execution_proof_with_profiles(
            &program.bytecode,
            &lift_code,
            &lifted,
            &profiles.direct,
            &profiles.lift,
        )
        .unwrap();
        report("lift", &lift_code, &lifted.proof, &verified.raw_proof, seconds, &profiles.lift, log);
        (lifted, verified.raw_proof)
    });
    // The node is compiled for one shape of the proofs it reads.
    let shape = |raw: &RawProof<F>| RecursiveChildShape::from_verified_raw_proof(raw).unwrap();
    assert_eq!(shape(&first.1), shape(&second.1), "the two lifts are of one shape");
    let halves = programs.map(|program| &program.bytecode);
    let pair = pair_bytecode(halves);
    node(Some(halves), &pair, &lift_code, [&first.0, &second.0], &first.1, profiles, log)
}

/// Body of pool worker `id` in `1..threads`: each one runs in its own Web Worker, on the same
/// module and shared memory as the one that proves. Never returns.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn pool_worker(id: usize, threads: usize) {
    system_info::set_num_threads(threads); // whichever worker comes first sizes the pool
    backend::parallel::run_worker(id);
}
