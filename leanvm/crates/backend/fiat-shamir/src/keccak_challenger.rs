//! Keccak byte transcript with canonical scalar observations.
//! Observations invalidate pending output; digest bytes are sampled from the end.

use symetric::keccak256;

#[derive(Clone, Debug)]
pub(crate) struct KeccakByteChallenger {
    input: Vec<u8>,
    output: [u8; 32],
    remaining: usize,
}

impl KeccakByteChallenger {
    pub fn new(input: Vec<u8>) -> Self {
        Self {
            input,
            output: [0; 32],
            remaining: 0,
        }
    }

    pub fn observe(&mut self, values: &[u8]) {
        if !values.is_empty() {
            self.remaining = 0;
            self.input.extend_from_slice(values);
        }
    }

    fn sample_byte(&mut self) -> u8 {
        if self.remaining == 0 {
            self.output = keccak256(&[&self.input]);
            self.input.clear();
            self.input.extend_from_slice(&self.output);
            self.remaining = 32;
        }
        self.remaining -= 1;
        self.output[self.remaining]
    }

    pub fn sample_u32(&mut self) -> u32 {
        u32::from_le_bytes(std::array::from_fn(|_| self.sample_byte()))
    }

    pub fn check_witness(&self, bits: usize, witness: u32) -> bool {
        let digest = keccak256(&[&self.input, &witness.to_le_bytes()]);
        let value = u32::from_le_bytes([digest[31], digest[30], digest[29], digest[28]]);
        value & ((1u32 << bits) - 1) == 0
    }
}

/// Bytes absorbed per Keccak-256 permutation.
const RATE_BYTES: usize = 136;

/// A proof-of-work search prepared for an external solver (a GPU): find a witness for which
/// the digest of `input ‖ witness` passes [`KeccakByteChallenger::check_witness`]. The solver
/// writes a candidate into `blocks`, absorbs them into `state` and tests one digest word.
#[derive(Clone, Debug)]
pub struct KeccakGrindJob {
    /// Sponge state after the blocks the witness cannot reach: lane `i` is words `2i` (low
    /// half) and `2i + 1`.
    pub state: [u32; 50],
    /// The one or two padded blocks left, with the witness bytes zero, as little-endian words.
    pub blocks: [u32; 68],
    pub n_blocks: u32,
    /// Byte offset in `blocks` of the witness, which is written little-endian.
    pub offset: u32,
    /// A digest passes when the low `bits` bits of the byte-swapped high half of lane 3 are 0.
    pub bits: u32,
}

fn absorb(state: &mut [u64; 25], block: &[u8]) {
    for (lane, bytes) in state.iter_mut().zip(block.chunks_exact(8)) {
        *lane ^= u64::from_le_bytes(bytes.try_into().unwrap());
    }
    keccak::Keccak::new().with_f1600(|permute| permute(state));
}

impl KeccakByteChallenger {
    pub fn grind_job(&self, bits: usize) -> KeccakGrindJob {
        KeccakGrindJob::new(&self.input, bits)
    }
}

impl KeccakGrindJob {
    pub fn new(input: &[u8], bits: usize) -> Self {
        let (full, tail) = input.split_at(input.len() / RATE_BYTES * RATE_BYTES);
        let mut state = [0u64; 25];
        for block in full.chunks_exact(RATE_BYTES) {
            absorb(&mut state, block);
        }
        let n_blocks = (tail.len() + 4) / RATE_BYTES + 1;
        let mut bytes = [0u8; 2 * RATE_BYTES];
        bytes[..tail.len()].copy_from_slice(tail);
        bytes[tail.len() + 4] ^= 0x01;
        bytes[n_blocks * RATE_BYTES - 1] ^= 0x80;
        Self {
            state: std::array::from_fn(|i| (state[i / 2] >> (32 * (i % 2))) as u32),
            blocks: std::array::from_fn(|i| u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap())),
            n_blocks: n_blocks as u32,
            offset: tail.len() as u32,
            bits: bits as u32,
        }
    }

    /// What a solver computes for one candidate: the reference for the GPU kernel.
    pub fn accepts(&self, witness: u32) -> bool {
        self.checker()(witness)
    }

    /// [`Self::accepts`] with the job unpacked once, for a search loop: one or two
    /// permutations per candidate, however long the transcript input was.
    pub fn checker(&self) -> impl Fn(u32) -> bool + Sync + use<> {
        let state: [u64; 25] = std::array::from_fn(|i| self.state[2 * i] as u64 | (self.state[2 * i + 1] as u64) << 32);
        let lanes: [u64; 34] = std::array::from_fn(|i| self.blocks[2 * i] as u64 | (self.blocks[2 * i + 1] as u64) << 32);
        let (lane, shift) = (self.offset as usize / 8, 8 * (self.offset % 8));
        let (n_blocks, mask) = (self.n_blocks as usize, (1u32 << self.bits) - 1);
        let mut permute: keccak::Fn1600 = |_| unreachable!();
        keccak::Keccak::new().with_f1600(|f| permute = f);
        move |witness| {
            let (mut state, mut lanes) = (state, lanes);
            lanes[lane] ^= (witness as u64) << shift;
            if shift > 32 {
                lanes[lane + 1] ^= witness as u64 >> (64 - shift);
            }
            for block in lanes.chunks_exact(17).take(n_blocks) {
                state.iter_mut().zip(block).for_each(|(lane, word)| *lane ^= word);
                permute(&mut state);
            }
            ((state[3] >> 32) as u32).swap_bytes() & mask == 0
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grind_job_matches_check_witness() {
        // Lengths around the block boundary, where the witness or the padding spills over.
        for len in [0, 1, 7, 100, 130, 131, 132, 133, 134, 135, 136, 137, 271, 272, 300] {
            let challenger = KeccakByteChallenger::new((0..len).map(|i| (i * 7 + 3) as u8).collect());
            let job = challenger.grind_job(4);
            let witnesses = (0..400).chain([0x7f00_0000, 0x1234_5678, 0x00ff_00ff]);
            let accepted = witnesses
                .filter(|&witness| {
                    assert_eq!(job.accepts(witness), challenger.check_witness(4, witness), "length {len}");
                    job.accepts(witness)
                })
                .count();
            assert!(accepted > 5, "length {len}: {accepted}");
        }
    }

    #[test]
    fn grinding_matches_existing_standalone_keccak_vector() {
        let initial = KeccakByteChallenger::new(b"Spartan".to_vec());
        assert!(initial.check_witness(8, 64));
        assert!(!initial.check_witness(8, 63));
        let mut replay = initial;
        replay.observe(&64u32.to_le_bytes());
        assert_eq!(replay.sample_u32() & 255, 0);
    }
}
