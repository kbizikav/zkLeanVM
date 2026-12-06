//! XMSS aggregation -> lift -> terminal binary node (Keccak, grouped LogUp), with native
//! verification of every layer, and the export the Solidity verifier takes.
mod export;
#[cfg(target_arch = "wasm32")]
mod thread_cache;

#[cfg(target_arch = "wasm32")]
#[global_allocator]
static ALLOCATOR: thread_cache::ThreadCache = thread_cache::ThreadCache;

use backend::{Air, PrimeCharacteristicRing, PrimeField32, RawProof, WhirConfig};
use lean_prover::{WhirExecutionProfile, prove_execution::ExecutionProof, verify_execution::verify_execution_with_profile};
use lean_vm::{Bytecode, EF, F};
use rec_aggregation::*;
use xmss::{MESSAGE_LEN_BYTES, XmssPublicKey, XmssSignature, xmss_key_gen_from_seed, xmss_sign};

#[derive(serde::Deserialize)]
pub struct Profiles {
    direct: WhirExecutionProfile,
    lift: WhirExecutionProfile,
    node: WhirExecutionProfile,
    verifier_options: RecursiveVerifierOptions,
    /// Aggregation table heights (execution, extension op, Poseidon) are padded up to these, so
    /// that every signature count that fits has one proof shape, hence one program id.
    min_table_logs: [usize; lean_vm::N_TABLES],
}

/// Seconds since some fixed point. `Instant` panics on wasm32-unknown-unknown.
fn now() -> f64 {
    #[cfg(target_arch = "wasm32")]
    return js_sys::Date::now() / 1000.0;
    #[cfg(not(target_arch = "wasm32"))]
    {
        static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
        START.get_or_init(std::time::Instant::now).elapsed().as_secs_f64()
    }
}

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

/// Describes one proved layer and returns the number of variables of its stacked polynomial.
fn report(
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
    Ok(terminal(child, &lift_code, &lifted, &verified.raw_proof, profiles, false, log))
}

/// Proves the terminal node over a lifted proof of `child` and returns the calldata of
/// `verify(program, proof)` for the Solidity verifier. `lift_raw` is the lift's proof as verified.
/// With `statement`, the proof's `applicationRoot` is what the lifted proof states, as it is.
fn terminal(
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

/// A zERC20 withdrawal from the deposits to the calldata of the Solidity verifier: two deposits,
/// a transfer that spends both, withdraws and keeps change, the history of the chain, an exit
/// that hands the withdrawal to the contract, its lift and the terminal node. `shape` is the log
/// size of a step's memory, then of its tables. Returns the calldata, and what happened on
/// chain for the contract's test to replay, as ABI words: the deposits' values and commitments, the
/// transfer's nullifiers and `out_root`, what it withdraws, and the chain after the three.
pub fn zerc20_exit(profiles: &Profiles, shape: &[usize], log: &dyn Fn(&str)) -> (Vec<u8>, Vec<u8>) {
    use rec_aggregation::zerc20::*;
    // the hashes of the one-time keys of verifier/test/Zerc20.t.sol (its `testKeys` logs them)
    const KEYS: [&str; 2] = [
        "7045a6e1f64586d0206203b1d4fb0c3266af4e2e496233acf0cb653ee451b5bf",
        "bf3dfa1f604f5e1f031e2412cadadc01333d0bb99f0d3146345b15103813b6ed",
    ];
    let keys = KEYS.map(|key| -> Bytes32 { std::array::from_fn(|i| u8::from_str_radix(&key[2 * i..2 * i + 2], 16).unwrap()) });
    let shape = RecursiveChildShape { log_memory: shape[0], table_log_heights: shape[1..].try_into().unwrap() };
    let t = now();
    let program = StepProgram::compile(profiles.direct, profiles.verifier_options, shape, 2, "zerc20", &CONSTANTS);
    log(&format!("step program: {:.3} s, bytecode {}", now() - t, program.bytecode.unpadded_size()));
    let step = |what: &str, t: f64, proof: &StepProof| {
        let cycles = proof.proof.metadata.as_ref().unwrap().cycles;
        log(&format!("{what}: {:.3} s, cycles {cycles}", now() - t));
    };
    let digest = |seed: usize| -> Digest { std::array::from_fn(|i| F::from_usize(1000 * seed + i)) };

    let mut history = History::default();
    let values = [60, 52];
    let notes = [0, 1].map(|i| Note { to: address(&digest(i), &nullifier(&keys[i])), value: values[i], salt: digest(20 + i) });
    let inputs = [0, 1].map(|i| {
        let index = history.push(notes[i].deposit());
        (i, index)
    });
    let inputs = inputs.map(|(i, index)| Spent {
        secret: digest(i),
        nullifier: nullifier(&keys[i]),
        value: values[i],
        salt: digest(20 + i),
        event: history.event(index),
        made_by: None,
    });
    let change = [Note { to: address(&digest(3), &digest(13)), value: 12, salt: digest(23) }];
    let root = history.root();
    let t = now();
    let transfer =
        prove_step(&program, &Step { root, previous: None, inputs: &inputs, last: Some((&change, 100)) }).unwrap();
    step("transfer (2 deposits in, 1 note out, 100 withdrawn)", t, &transfer.proof);
    let index = history.push(Event::Spend { nullifiers: keys.to_vec(), out_root: out_root(&change) });

    let t = now();
    let mut proved = prove_history(&program, &history, None, 2).unwrap();
    step("history (2 links)", t, &proved.proof);
    for link in 3..=history.n_links() {
        let t = now();
        proved = prove_history(&program, &history, Some(&proved), link).unwrap();
        step("history (the previous step and 1 link)", t, &proved.proof);
    }
    let withdrawal = Withdrawal {
        proof: transfer.proof,
        root,
        nullifiers: transfer.nullifiers,
        out_root: out_root(&change),
        withdrawn: 100,
        index,
    };
    let t = now();
    let exit = prove_exit(&program, &history, &proved, None, &withdrawal).unwrap();
    step("exit (the history and the transfer)", t, &exit.proof);
    let t = now();
    let exit = prove_fold(&program, &proved, &exit, true).unwrap();
    step("exit (the last fold)", t, &exit.proof);
    assert_eq!(exit.proof.statement, packed(&pay(&history.chain(), index, 100)));

    let lift_code = program.compile_lift(profiles.verifier_options);
    let t = now();
    let lifted = program.lift(&lift_code, &exit.proof, &profiles.lift).unwrap();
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
    let calldata = terminal(&program.bytecode, &lift_code, &lifted, &verified.raw_proof, profiles, true, log);
    let word = |value: u64| [&[0; 24][..], &value.to_be_bytes()].concat();
    let scenario = [
        word(values[0]),
        word(values[1]),
        bytes(&notes[0].commitment()).to_vec(),
        bytes(&notes[1].commitment()).to_vec(),
        keys[0].to_vec(),
        keys[1].to_vec(),
        bytes(&out_root(&change)).to_vec(),
        word(100),
        history.chain().to_vec(),
    ];
    (calldata, scenario.concat())
}

/// What a zERC20 wallet proves and checks, the part that cannot leave the device since it reads
/// the notes' secrets: Alice spends three deposits in two steps and makes three notes for Bob;
/// Bob checks her proof, and the proof of the chain's history for the root she proved under;
/// then he spends the three in two steps, each reading her proof, withdraws and keeps change.
/// The history's proof is of public data: here the caller makes it too, to have one to check.
/// Logs what each costs.
pub fn zerc20_wallet(profiles: &Profiles, shape: &[usize], log: &dyn Fn(&str)) {
    use rec_aggregation::zerc20::*;
    let shape = RecursiveChildShape { log_memory: shape[0], table_log_heights: shape[1..].try_into().unwrap() };
    let t = now();
    let program = StepProgram::compile(profiles.direct, profiles.verifier_options, shape, 2, "zerc20", &CONSTANTS);
    log(&format!("the step program, compiled once: {:.1} s", now() - t));
    let digest = |seed: usize| -> Digest { std::array::from_fn(|i| F::from_usize(1000 * seed + i)) };
    let key = |seed: usize| -> Bytes32 { [seed as u8; 32] }; // on chain, the hash of a one-time key
    let cost = |what: &str, t: f64, proof: &StepProof| {
        log(&format!(
            "{what}: {:.1} s, proof {} KB, {} cycles, peak memory {:.2} GiB",
            now() - t,
            proof.proof.proof.proof_size_fe() * 31 / 8 / 1024,
            proof.proof.metadata.as_ref().unwrap().cycles,
            system_info::peak_rss_bytes() as f64 / (1u64 << 30) as f64,
        ));
    };
    let spend = |what: &str, step: &Step<'_>| {
        let t = now();
        let spending = prove_step(&program, step).unwrap();
        cost(what, t, &spending.proof);
        spending
    };
    let check = |what: &str, proof: &StepProof, statement: Digest| {
        let t = now();
        assert!(proof.statement == statement && program.verify(proof).is_ok(), "{what}");
        log(&format!("{what}: {:.2} s", now() - t));
    };
    let zero: Digest = [F::ZERO; 8];

    let mut history = History::default();
    let alice: Vec<_> = [5, 7, 100]
        .into_iter()
        .enumerate()
        .map(|(i, value)| {
            let (secret, held, salt) = (digest(10 + i), nullifier(&key(20 + i)), digest(30 + i));
            let index = history.push(Note { to: address(&secret, &held), value, salt }.deposit());
            (secret, held, value, salt, index)
        })
        .collect();
    let alice: Vec<Spent> = alice
        .into_iter()
        .map(|(secret, nullifier, value, salt, index)| Spent {
            secret,
            nullifier,
            value,
            salt,
            event: history.event(index),
            made_by: None,
        })
        .collect();
    let root = history.root();

    let t = now();
    let mut proved = prove_history(&program, &history, None, 2).unwrap();
    cost("anyone (public data): the history, 2 deposits", t, &proved.proof);
    let t = now();
    proved = prove_history(&program, &history, Some(&proved), 3).unwrap();
    cost("anyone (public data): the history, the previous step and 1 deposit", t, &proved.proof);

    let bob: Vec<_> = (0..3).map(|i| (digest(40 + i), nullifier(&key(50 + i)), digest(60 + i))).collect();
    let values = [10, 2, 100];
    let outputs: Vec<Note> = (0..3).map(|i| Note { to: address(&bob[i].0, &bob[i].1), value: values[i], salt: bob[i].2 }).collect();
    let first = spend("Alice: spends 2 deposits (5, 7)", &Step { root, previous: None, inputs: &alice[..2], last: None });
    let sent = spend(
        "Alice: the previous step and 1 deposit (100), makes 3 notes for Bob (10, 2, 100)",
        &Step { root, previous: Some(&first), inputs: &alice[2..], last: Some((&outputs, 0)) },
    );

    let nullifiers = chain_nullifiers(zero, alice.iter().map(|note| &note.nullifier));
    check("Bob: checks Alice's transfer", &sent.proof, transfer_statement(&root, &nullifiers, &out_root(&outputs), 0));
    check(
        "Bob: checks the history, for the root her transfer states",
        &proved.proof,
        history_statement(&history.chain(), &root, 3, &zero),
    );

    let transfer = history.push(Event::Spend { nullifiers: (20..23).map(key).collect(), out_root: out_root(&outputs) });
    history.push(Note { to: digest(1), value: 1, salt: digest(2) }.deposit()); // the chain moves on
    let bob: Vec<Spent> = (0..3)
        .map(|i| Spent {
            secret: bob[i].0,
            nullifier: bob[i].1,
            value: values[i],
            salt: bob[i].2,
            event: history.event(transfer),
            made_by: Some(MadeBy {
                proof: sent.proof.clone(),
                root,
                nullifiers,
                withdrawn: 0,
                output: out_path(&outputs, i),
                past: history.past(&root).unwrap(),
            }),
        })
        .collect();
    let root = history.root();
    let change = [Note { to: address(&digest(70), &nullifier(&key(72))), value: 12, salt: digest(71) }];
    let first = spend(
        "Bob: spends 2 notes of that transfer (10, 2), reading its proof twice",
        &Step { root, previous: None, inputs: &bob[..2], last: None },
    );
    let withdrawn = spend(
        "Bob: the previous step and the third note (100), withdraws 100, keeps 12",
        &Step { root, previous: Some(&first), inputs: &bob[2..], last: Some((&change, 100)) },
    );
    let nullifiers = chain_nullifiers(zero, bob.iter().map(|note| &note.nullifier));
    check(
        "anyone: checks Bob's withdrawal",
        &withdrawn.proof,
        transfer_statement(&root, &nullifiers, &out_root(&change), 100),
    );
}

/// [`zerc20_wallet`] for a browser or Node.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn prove_zerc20_demo(shape: Vec<usize>, profiles_json: &str, threads: usize, log: &js_sys::Function) {
    console_error_panic_hook::set_once();
    system_info::set_num_threads(threads);
    lean_multisig::setup_prover_without_arena();
    let log = |line: &str| {
        let _ = log.call1(&wasm_bindgen::JsValue::NULL, &line.into());
    };
    zerc20_wallet(&serde_json::from_str(profiles_json).unwrap(), &shape, &log);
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

/// [`pcd_steps`] for a browser or Node.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn prove_pcd_demo(shape: Vec<usize>, max_children: usize, profiles_json: &str, threads: usize, log: &js_sys::Function) {
    console_error_panic_hook::set_once();
    system_info::set_num_threads(threads);
    lean_multisig::setup_prover_without_arena();
    let log = |line: &str| {
        let _ = log.call1(&wasm_bindgen::JsValue::NULL, &line.into());
    };
    pcd_steps(&serde_json::from_str(profiles_json).unwrap(), &shape, max_children, &log);
}

/// Body of pool worker `id` in `1..threads`: each one runs in its own Web Worker, on the same
/// module and shared memory as the caller of [`prove_demo`]. Never returns.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn pool_worker(id: usize, threads: usize) {
    system_info::set_num_threads(threads); // whichever worker comes first sizes the pool
    backend::parallel::run_worker(id);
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
    let (profiles, aggregate, log) = aggregate_demo(count, profiles_json, threads, log);
    wrap(&aggregate, &profiles, &log).unwrap()
}

/// [`prove_demo`] up to the application layer: returns that layer's proof, for
/// `xmss-terminal wrap` on a machine with the memory the other layers take.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn prove_application(count: usize, profiles_json: &str, threads: usize, log: &js_sys::Function) -> Vec<u8> {
    postcard::to_allocvec(&aggregate_demo(count, profiles_json, threads, log).1).unwrap()
}

#[cfg(target_arch = "wasm32")]
fn aggregate_demo<'a>(
    count: usize,
    profiles_json: &str,
    threads: usize,
    log: &'a js_sys::Function,
) -> (Profiles, SingleMessageAggregateSignature, impl Fn(&str) + 'a) {
    console_error_panic_hook::set_once();
    system_info::set_num_threads(threads);
    let log = |line: &str| {
        let _ = log.call1(&wasm_bindgen::JsValue::NULL, &line.into());
    };
    let profiles: Profiles = serde_json::from_str(profiles_json).unwrap();
    let t = now();
    lean_multisig::setup_prover_without_arena();
    log(&format!("setup: {:.3} s", now() - t));
    let message = std::array::from_fn(|i| i as u8);
    let t = now();
    let signatures = demo_signatures(count, &message, 111);
    log(&format!("{count} signatures: {:.3} s", now() - t));
    let aggregate = aggregate(signatures, message, 111, &profiles, &log);
    (profiles, aggregate, log)
}
