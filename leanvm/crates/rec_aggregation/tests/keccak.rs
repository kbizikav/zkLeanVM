// Keccak-256 in the guest (zkdsl_implem/keccak.py) against known digests, and what a block
// costs next to one of SHA-256.
//   cargo test --release -p rec_aggregation --test keccak -- --nocapture
use backend::{ArenaVec, PrimeCharacteristicRing};
use lean_compiler::{ProgramSource, compile_program};
use lean_vm::{Bytecode, ExecutionResult, ExecutionWitness, F, Hints, try_execute_bytecode};

fn compile(program: &str) -> Bytecode {
    let path = format!("{}/tests/{program}", env!("CARGO_MANIFEST_DIR"));
    compile_program(&ProgramSource::Filepath(path))
}

/// The run of hashing `blocks` to `digest`, or none if the guest does not get it.
fn execute(code: &Bytecode, blocks: Vec<ArenaVec<F>>, digest: ArenaVec<F>) -> Option<ExecutionResult> {
    let mut hints = Hints::default();
    let n_blocks = F::from_usize(blocks.len());
    hints.insert(
        code,
        "n_blocks",
        [ArenaVec::from_slice(&[n_blocks])].into_iter().collect(),
    );
    hints.insert(code, "block", blocks.into_iter().collect());
    hints.insert(code, "digest", [digest].into_iter().collect());
    let witness = ExecutionWitness {
        hints,
        ..Default::default()
    };
    try_execute_bytecode(code, &Default::default(), &witness, false).ok()
}

/// Its cycles and its memory.
fn run(code: &Bytecode, blocks: Vec<ArenaVec<F>>, digest: ArenaVec<F>) -> Option<(usize, usize)> {
    let run = execute(code, blocks, digest)?;
    Some((run.metadata.cycles, run.metadata.memory))
}

fn cells(numbers: impl Iterator<Item = usize>) -> ArenaVec<F> {
    ArenaVec::from_slice(&numbers.map(F::from_usize).collect::<Vec<_>>())
}

fn bytes(bytes: &[u8]) -> ArenaVec<F> {
    cells(bytes.iter().map(|&byte| byte as usize))
}

fn padded(message: &[u8]) -> Vec<u8> {
    let mut padded = message.to_vec();
    padded.push(0x01);
    padded.resize(padded.len().next_multiple_of(136), 0);
    *padded.last_mut().unwrap() |= 0x80;
    padded
}

fn keccak(code: &Bytecode, message: &[u8], digest: [u8; 32]) -> Option<(usize, usize)> {
    run(code, padded(message).chunks(136).map(bytes).collect(), bytes(&digest))
}

fn sha256(code: &Bytecode, message: &[u8]) -> Option<(usize, usize)> {
    let mut padded = message.to_vec();
    padded.push(0x80);
    padded.resize((padded.len() + 8).next_multiple_of(64) - 8, 0);
    padded.extend((8 * message.len() as u64).to_be_bytes());
    let halves = |bytes: &[u8]| cells(bytes.chunks(2).map(|half| 256 * half[0] as usize + half[1] as usize));
    let digest = rec_aggregation::sha256::sha256(message);
    run(code, padded.chunks(64).map(halves).collect(), halves(&digest))
}

/// Every cell of the tables that a hash reads, against what the bits say: the digests below do
/// not read every row.
fn the_tables_are_right(code: &Bytecode) {
    // where each table is in the array (KECCAK_RC, KECCAK_ZERO, KECCAK_BYTES, KECCAK_SUMS)
    let (rc, zero, bytes_at, sums_at) = (2, 98, 622, 8814);
    let abc = rec_aggregation::keccak::keccak256(b"abc");
    let run = execute(code, vec![bytes(&padded(b"abc"))], bytes(&abc)).unwrap();
    let memory: Vec<Option<F>> = run.memory.0.iter().copied().collect();
    let cell = |at: usize| memory[at].unwrap();
    let is_byte = |at: usize, byte: usize| memory.get(at).copied().flatten() == Some(F::from_usize(byte));
    // the tables are where 256 rows have their byte in column 1
    let tables: Vec<usize> = (0..memory.len())
        .filter(|at| (0..256).all(|byte| is_byte(at + bytes_at + 32 * byte + 1, byte)))
        .collect();
    let &[tables] = tables.as_slice() else {
        panic!("the tables are not found once")
    };
    let half = cell(tables);
    let sums = F::from_usize(tables + sums_at);
    assert_eq!(half + half, sums);
    assert_eq!(cell(tables + 1), sums + F::from_usize(4 * 3280));
    // the spread of a byte, as a cell has it
    let spread = |byte: usize| half + F::from_usize((0..8).map(|i| 4 * (byte >> i & 1) * 3usize.pow(i)).sum());
    let mut lfsr = 1u32;
    for round in 0..24 {
        let mut constant = 0u64;
        for j in 0..7 {
            constant ^= u64::from(lfsr & 1) << ((1 << j) - 1);
            lfsr <<= 1;
            if lfsr & 0x100 != 0 {
                lfsr ^= 0x171;
            }
        }
        for (i, byte) in [0, 1, 3, 7].into_iter().enumerate() {
            assert_eq!(
                cell(tables + rc + 4 * round + i),
                spread(constant.to_le_bytes()[byte] as usize)
            );
        }
        assert!([2, 4, 5, 6].iter().all(|&byte| constant.to_le_bytes()[byte] == 0));
    }
    for i in 0..200 {
        assert_eq!(
            cell(tables + zero + i),
            spread(if i / 8 % 5 % 2 == 1 { 255 } else { 0 })
        );
    }
    for byte in 0..256 {
        let row = tables + bytes_at + 32 * byte;
        for flip in 0..2 {
            let kept = byte ^ (255 * flip);
            assert_eq!(cell(row + 2 * flip + 1), F::from_usize(kept));
            for shift in 0..8 {
                assert_eq!(cell(row + 4 * shift + 2 * flip), spread(kept << shift & 255));
                if shift > 0 {
                    assert_eq!(cell(row + 4 * shift + 2 * flip + 1), spread(kept >> (8 - shift)) - half);
                }
            }
        }
    }
    for sum in 0..6561 {
        let digit = |i: u32| sum / 3usize.pow(i) % 3;
        let bits = |of: usize| (0..8).map(|i| usize::from(digit(i) == of) << i).sum::<usize>();
        let row = tables + sums_at + 4 * sum;
        assert_eq!(cell(row), spread(bits(1)));
        assert_eq!(cell(row + 1), F::from_usize(tables + bytes_at + 32 * bits(1)));
        assert_eq!(cell(row + 2), spread(bits(2)));
        assert_eq!(cell(row + 3), spread(bits(0)));
    }
}

fn hex(bytes: [u8; 32]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

#[test]
fn the_guest_hashes_as_keccak256() {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(|| {
            use rec_aggregation::keccak::keccak256;
            assert_eq!(
                hex(keccak256(b"")),
                "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
            );
            assert_eq!(
                hex(keccak256(b"abc")),
                "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
            );
            let code = compile("keccak_check.py");
            the_tables_are_right(&code);
            // bytes of no pattern: 136 of them make 2 blocks, 1400 make 11
            let mut seed = 1u32;
            let noise: Vec<u8> = (0..1400)
                .map(|_| {
                    seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                    (seed >> 24) as u8
                })
                .collect();
            let (one, one_memory) = keccak(&code, b"abc", keccak256(b"abc")).unwrap();
            let (two, two_memory) = keccak(&code, &noise[..136], keccak256(&noise[..136])).unwrap();
            assert!(keccak(&code, b"", keccak256(b"")).is_some());
            assert!(keccak(&code, &noise, keccak256(&noise)).is_some());
            assert!(keccak(&code, b"abd", keccak256(b"abc")).is_none());
            // a number that is not a byte is not hashed
            let mut block = vec![0usize; 136];
            (block[0], block[1], block[135]) = (256, 1, 0x80);
            let digest = cells(keccak256(&[0]).iter().map(|&byte| byte as usize));
            assert!(run(&code, vec![cells(block.into_iter())], digest).is_none());

            let sha = compile("sha256_check.py");
            let (sha_one, sha_one_memory) = sha256(&sha, b"abc").unwrap();
            let (sha_two, sha_two_memory) = sha256(&sha, &noise[..64]).unwrap();
            let (block, sha_block) = (two - one, sha_two - sha_one);
            println!(
                "             cycles a block  memory a block  bytes a block  cycles a byte  cycles once  bytecode"
            );
            println!(
                "Keccak-256   {block:>14}  {:>14}  {:>13}  {:>13}  {:>11}  {:>8}",
                two_memory - one_memory,
                136,
                block / 136,
                one - block,
                code.size()
            );
            println!(
                "SHA-256      {sha_block:>14}  {:>14}  {:>13}  {:>13}  {:>11}  {:>8}",
                sha_two_memory - sha_one_memory,
                64,
                sha_block / 64,
                sha_one - sha_block,
                sha.size()
            );
            println!("cycles of a message of n bytes, without what is paid once:");
            for n in [32, 55, 64, 119, 128, 135, 136, 1000] {
                let (keccak, sha) = (block * (n / 136 + 1), sha_block * ((n + 8) / 64 + 1));
                println!("  {n:>5} bytes: Keccak-256 {keccak:>8}, SHA-256 {sha:>8}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
