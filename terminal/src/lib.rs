//! The last layers of a chain of proofs: the lift of its last proof and a terminal binary node
//! (Keccak, grouped LogUp) over the lift, with native verification of every layer, and the
//! export the Solidity verifier takes. On wasm, the provers' allocator and thread pool.
mod export;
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

/// Proves the terminal node over a lifted proof of `child` and returns the calldata of
/// `verify(program, proof)` for the Solidity verifier. `lift_raw` is the lift's proof as verified.
/// With `statement`, the proof's `applicationRoot` is what the lifted proof states, as it is.
pub fn terminal(
    child: &Bytecode,
    lift_code: &Bytecode,
    lifted: &LiftedExecutionProof,
    lift_raw: &RawProof<F>,
    profiles: &Profiles,
    statement: bool,
    log: &dyn Fn(&str),
) -> Vec<u8> {
    let Profiles { direct, lift, node, verifier_options: options, .. } = profiles;
    let lift_shape = RecursiveChildShape::from_verified_raw_proof(lift_raw).unwrap();

    let node_code = if statement {
        compile_terminal_statement_node_bytecode_for_fixed_shape_with_options(child, lift_code, lift, options, &lift_shape)
    } else {
        compile_terminal_binary_node_bytecode_for_fixed_shape_with_options(child, lift_code, lift, options, &lift_shape)
    };
    // ponytail: assumes the minimal dimension; a node whose stack outgrows it needs
    // terminal_c1_fixed_programs_for_dimension with the node's own dimension.
    let fixed = terminal_c1_fixed_programs(child, lift_code, &node_code, node).unwrap();
    let secondary = fixed.preprocess_keccak240();
    let preprocessing = fixed.verifier_preprocessing_with_root(secondary.root);
    let t = now();
    // ponytail: the same lifted proof fills both child slots; aggregate two halves when a
    // real statement needs both.
    let root = prove_terminal_binary_node_grouped_logup_with_preprocessing(
        child, lift_code, &node_code, [lifted, lifted], direct, lift, node, fixed, secondary, false,
    )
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

/// The calldata of the Solidity verifier for the last proof of a chain of steps
/// (`rec_aggregation::StepProgram`): its lift, then a terminal node whose `applicationRoot` is
/// the step's statement as it is.
pub fn step_calldata(program: &StepProgram, proof: &StepProof, profiles: &Profiles, log: &dyn Fn(&str)) -> Vec<u8> {
    let lift_code = program.compile_lift(profiles.verifier_options);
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
    terminal(&program.bytecode, &lift_code, &lifted, &verified.raw_proof, profiles, true, log)
}

/// Body of pool worker `id` in `1..threads`: each one runs in its own Web Worker, on the same
/// module and shared memory as the one that proves. Never returns.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn pool_worker(id: usize, threads: usize) {
    system_info::set_num_threads(threads); // whichever worker comes first sizes the pool
    backend::parallel::run_worker(id);
}
