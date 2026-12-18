//! XMSS aggregation -> lift -> terminal binary node (`terminal`), and the steps of a chain of
//! proofs, as demos for a terminal, a browser and Node.
use backend::PrimeCharacteristicRing;
use lean_prover::verify_execution::verify_execution_with_profile;
use lean_vm::F;
use rec_aggregation::*;
use terminal::{Profiles, now, report};
use xmss::{MESSAGE_LEN_BYTES, XmssPublicKey, XmssSignature, xmss_key_gen_from_seed, xmss_sign};
use xmss_aggregation::{SingleMessageAggregateSignature, aggregate_raw_xmss_with_profile, get_aggregation_bytecode};

/// `count` signers with deterministic keys, all signing `message` at `slot`.
pub fn demo_signatures(count: usize, message: &[u8; MESSAGE_LEN_BYTES], slot: u32) -> Vec<(XmssPublicKey, XmssSignature)> {
    (0..count)
        .map(|i| {
            let mut seed = [0; 32];
            seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
            let (public, secret) = xmss_key_gen_from_seed(seed, slot as u64, 1).unwrap();
            (public, xmss_sign(&secret, slot, message).unwrap())
        })
        .collect()
}

/// Proves that every signature is valid for `(message, slot)` and wraps the proof for the EVM.
/// Call `lean_multisig::setup_prover_without_arena()` once before.
pub fn prove(
    signatures: Vec<(XmssPublicKey, XmssSignature)>,
    message: [u8; MESSAGE_LEN_BYTES],
    slot: u32,
    profiles: &Profiles,
    log: &dyn Fn(&str),
) -> Vec<u8> {
    wrap(&aggregate(signatures, message, slot, profiles, log), profiles, log).unwrap()
}

/// The application layer alone: the one that sees the signatures. Its proof serializes with
/// postcard, for whoever runs [`wrap`].
pub fn aggregate(
    signatures: Vec<(XmssPublicKey, XmssSignature)>,
    message: [u8; MESSAGE_LEN_BYTES],
    slot: u32,
    profiles: &Profiles,
    log: &dyn Fn(&str),
) -> SingleMessageAggregateSignature {
    let padding = lean_vm::ALL_TABLES.into_iter().zip(profiles.min_table_logs).collect();
    let child = get_aggregation_bytecode();
    let direct = &profiles.direct;
    let t = now();
    let aggregate = aggregate_raw_xmss_with_profile(signatures, message, slot, direct, padding).unwrap();
    let seconds = now() - t;
    let input = aggregate.info.public_input();
    let (_, raw) = verify_execution_with_profile(child, &input, aggregate.proof.proof.clone(), direct).unwrap();
    report("aggregate", child, &aggregate.proof, &raw, seconds, direct, log);
    aggregate
}

/// Lifts an application proof, which may come from someone else, and wraps it for the EVM.
pub fn wrap(
    aggregate: &SingleMessageAggregateSignature,
    profiles: &Profiles,
    log: &dyn Fn(&str),
) -> Result<Vec<u8>, &'static str> {
    let Profiles { direct, lift, verifier_options: options, .. } = profiles;
    let child = get_aggregation_bytecode();
    let input = aggregate.info.public_input();
    let (_, raw) = verify_execution_with_profile(child, &input, aggregate.proof.proof.clone(), direct)
        .map_err(|_| "the application proof does not verify under this profile")?;
    let shape = RecursiveChildShape::from_verified_raw_proof(&raw).unwrap();

    let lift_code = compile_lifted_execution_bytecode_for_fixed_shape_with_options(child, direct, options, &shape);
    let t = now();
    let lifted = lift_execution_proof_with_profiles(child, &lift_code, &input, &aggregate.proof, direct, lift, false).unwrap();
    let seconds = now() - t;
    let verified = verify_lifted_execution_proof_with_profiles(child, &lift_code, &lifted, direct, lift).unwrap();
    report("lift", &lift_code, &lifted.proof, &verified.raw_proof, seconds, lift, log);
    Ok(terminal::terminal(child, &lift_code, &lifted, &verified.raw_proof, profiles, log))
}

/// Proves steps of a chain of masked proofs of one program (`rec_aggregation::StepProgram`)
/// under the application layer's profile: base steps, then a step over `max_children` of them.
/// `shape` is the log size of the memory, then of the tables. Logs what each step costs.
pub fn pcd_steps(profiles: &Profiles, shape: &[usize], max_children: usize, log: &dyn Fn(&str)) {
    let shape = RecursiveChildShape { log_memory: shape[0], table_log_heights: shape[1..].try_into().unwrap() };
    let t = now();
    let program = rec_aggregation::StepProgram::compile(
        profiles.direct,
        profiles.verifier_options,
        shape,
        max_children,
        "pcd_hash",
        None,
        &[],
    );
    log(&format!("step program: {:.3} s, bytecode {}", now() - t, program.bytecode.unpadded_size()));
    let mut proofs: Vec<StepProof> = vec![];
    for children in std::iter::repeat_n(0, max_children).chain([max_children]) {
        let children: Vec<_> = proofs.iter().rev().take(children).cloned().collect();
        let t = now();
        // pcd_hash.py, with zeros as the local values
        let mut preimage = vec![F::from_usize(children.len())];
        preimage.resize(8, F::ZERO);
        preimage.extend(children.iter().flat_map(|child| child.statement));
        preimage.resize((2 + max_children) * 8, F::ZERO);
        let statement = backend::poseidon_hash_slice(&preimage);
        let proof = program.prove(&children, statement, &[("local", vec![vec![F::ZERO; 8]])]).unwrap();
        log(&format!(
            "step over {} proofs: {:.3} s, proof {} B, cycles {}, peak memory {:.2} GiB",
            children.len(),
            now() - t,
            postcard::to_allocvec(&proof.proof.proof).unwrap().len(),
            proof.proof.metadata.as_ref().unwrap().cycles,
            system_info::peak_rss_bytes() as f64 / (1u64 << 30) as f64,
        ));
        proofs.push(proof);
    }
}

// The server cannot undo disclosure by rejecting an unmasked application proof after upload.
#[cfg(target_arch = "wasm32")]
fn private_profiles(json: &str) -> Result<Profiles, String> {
    let profiles: Profiles = serde_json::from_str(json).map_err(|error| error.to_string())?;
    if !profiles.direct.zk {
        return Err("private proving requires direct.zk = true".into());
    }
    Ok(profiles)
}

/// [`pcd_steps`] for a browser or Node.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn prove_pcd_demo(
    shape: Vec<usize>,
    max_children: usize,
    profiles_json: &str,
    threads: usize,
    log: &js_sys::Function,
) -> Result<(), String> {
    let profiles = private_profiles(profiles_json)?;
    console_error_panic_hook::set_once();
    system_info::set_num_threads(threads);
    lean_multisig::setup_prover_without_arena();
    let log = |line: &str| {
        let _ = log.call1(&wasm_bindgen::JsValue::NULL, &line.into());
    };
    pcd_steps(&profiles, &shape, max_children, &log);
    Ok(())
}

#[cfg(target_arch = "wasm32")]
thread_local! {
    /// The host's Keccak grinding solver, see [`prove_demo`].
    static GRINDER: std::cell::RefCell<Option<js_sys::Function>> = const { std::cell::RefCell::new(None) };
}

/// Hands a grinding job to a host solver as one word array: state (50), blocks (68), block
/// count, witness offset, bits.
#[cfg(target_arch = "wasm32")]
fn grind_with(grind: &js_sys::Function, job: &backend::KeccakGrindJob) -> Option<u32> {
    let words: Vec<u32> =
        job.state.iter().chain(&job.blocks).copied().chain([job.n_blocks, job.offset, job.bits]).collect();
    let answer = grind.call1(&wasm_bindgen::JsValue::NULL, &js_sys::Uint32Array::from(words.as_slice())).ok()?;
    answer.as_f64().map(|witness| witness as u32)
}

#[cfg(target_arch = "wasm32")]
fn grind_in_host(job: &backend::KeccakGrindJob) -> Option<u32> {
    GRINDER.with_borrow(|grind| grind_with(grind.as_ref()?, job))
}

/// Checks a host solver on three jobs: a short input, a witness that straddles two blocks, and
/// a long input. A wrong solver would silently fall back to the CPU, so test it before proving.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn grinder_works(grind: &js_sys::Function) -> bool {
    [7, 133, 300].into_iter().all(|len| {
        let input: Vec<u8> = (0..len).map(|i| (i * 7 + 3) as u8).collect();
        let job = backend::KeccakGrindJob::new(&input, 16);
        grind_with(grind, &job).is_some_and(|witness| job.accepts(witness))
    })
}

/// Browser and Node entry point: proves `count` demo signatures; returns the calldata.
/// With `threads` > 1 it must not run on the browser main thread, which may not block.
/// `grind`, if given, solves Keccak proof-of-work jobs (on a GPU): it takes the job words and
/// returns a witness, or nothing to leave the search to the CPU.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn prove_demo(
    count: usize,
    profiles_json: &str,
    threads: usize,
    log: &js_sys::Function,
    grind: Option<js_sys::Function>,
) -> Vec<u8> {
    if grind.is_some() {
        GRINDER.set(grind);
        let _ = backend::KECCAK_GRINDER.set(grind_in_host);
    }
    let profiles = serde_json::from_str(profiles_json).unwrap();
    let (aggregate, log) = aggregate_demo(count, &profiles, threads, log);
    wrap(&aggregate, &profiles, &log).unwrap()
}

/// [`prove_demo`] up to the application layer: returns that layer's proof, for
/// `xmss-terminal wrap` on a machine with the memory the other layers take.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn prove_application(
    count: usize,
    profiles_json: &str,
    threads: usize,
    log: &js_sys::Function,
) -> Result<Vec<u8>, String> {
    let profiles = private_profiles(profiles_json)?;
    let (aggregate, _) = aggregate_demo(count, &profiles, threads, log);
    postcard::to_allocvec(&aggregate).map_err(|error| error.to_string())
}

#[cfg(target_arch = "wasm32")]
fn aggregate_demo<'a>(
    count: usize,
    profiles: &Profiles,
    threads: usize,
    log: &'a js_sys::Function,
) -> (SingleMessageAggregateSignature, impl Fn(&str) + 'a) {
    console_error_panic_hook::set_once();
    system_info::set_num_threads(threads);
    let log = |line: &str| {
        let _ = log.call1(&wasm_bindgen::JsValue::NULL, &line.into());
    };
    let t = now();
    lean_multisig::setup_prover_without_arena();
    log(&format!("setup: {:.3} s", now() - t));
    let message = std::array::from_fn(|i| i as u8);
    let t = now();
    let signatures = demo_signatures(count, &message, 111);
    log(&format!("{count} signatures: {:.3} s", now() - t));
    let aggregate = aggregate(signatures, message, 111, profiles, &log);
    (aggregate, log)
}
