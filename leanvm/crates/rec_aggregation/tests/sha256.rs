// SHA-256 in the guest (zkdsl_implem/sha256.py) against known digests, and what a block costs.
//   cargo test --release -p rec_aggregation --test sha256 -- --nocapture
use backend::{ArenaVec, PrimeCharacteristicRing};
use lean_compiler::{ProgramSource, compile_program};
use lean_vm::{ExecutionWitness, F, Hints, try_execute_bytecode};

/// The cycles of hashing `message`, or none if the guest does not get `digest` (hex).
fn hash(message: &[u8], digest: &str) -> Option<(usize, usize, usize)> {
    let program = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/sha256_check.py");
    let code = compile_program(&ProgramSource::Filepath(program.to_string()));
    let mut padded = message.to_vec();
    padded.push(0x80);
    padded.resize((padded.len() + 8).next_multiple_of(64) - 8, 0);
    padded.extend((8 * message.len() as u64).to_be_bytes());
    let halves = |bytes: &[u8]| -> ArenaVec<F> {
        let halves = bytes
            .chunks(2)
            .map(|half| F::from_usize(256 * half[0] as usize + half[1] as usize));
        ArenaVec::from_slice(&halves.collect::<Vec<_>>())
    };
    let digest: Vec<u8> = (0..32)
        .map(|i| u8::from_str_radix(&digest[2 * i..2 * i + 2], 16).unwrap())
        .collect();
    let mut hints = Hints::default();
    let n_blocks = F::from_usize(padded.len() / 64);
    hints.insert(
        &code,
        "n_blocks",
        [ArenaVec::from_slice(&[n_blocks])].into_iter().collect(),
    );
    hints.insert(&code, "block", padded.chunks(64).map(halves).collect());
    hints.insert(&code, "digest", [halves(&digest)].into_iter().collect());
    let witness = ExecutionWitness {
        hints,
        ..Default::default()
    };
    let run = try_execute_bytecode(&code, &Default::default(), &witness, false).ok()?;
    Some((run.metadata.cycles, run.metadata.memory, padded.len() / 64))
}

#[test]
fn the_guest_hashes_as_sha256() {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            let abc = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
            let (one, one_memory, _) = hash(b"abc", abc).unwrap();
            let long = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
            let (two, two_memory, blocks) =
                hash(long, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1").unwrap();
            assert_eq!(blocks, 2);
            println!(
                "1 block: {one} cycles; 2 blocks: {two} cycles; a block: {} cycles, {} memory cells",
                two - one,
                two_memory - one_memory
            );
            assert!(hash(b"abd", abc).is_none());
            // the host's, which says what a guest must get
            let hex = |bytes: [u8; 32]| bytes.iter().map(|byte| format!("{byte:02x}")).collect::<String>();
            // 11 blocks of bytes of no pattern, which read every row of the guest's tables
            let mut seed = 1u32;
            let noise: Vec<u8> = (0..640)
                .map(|_| {
                    seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                    (seed >> 24) as u8
                })
                .collect();
            assert!(hash(&noise, &hex(rec_aggregation::sha256::sha256(&noise))).is_some());
            assert_eq!(hex(rec_aggregation::sha256::sha256(b"abc")), abc);
            assert_eq!(
                hex(rec_aggregation::sha256::sha256(long)),
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
