//! Keccak-256 natively: what `zkdsl_implem/keccak.py` computes in the guest.

pub fn keccak256(message: &[u8]) -> [u8; 32] {
    const RHO: [[u32; 5]; 5] = [
        [0, 36, 3, 41, 18],
        [1, 44, 10, 45, 2],
        [62, 6, 43, 15, 61],
        [28, 55, 25, 21, 56],
        [27, 20, 39, 8, 14],
    ];
    let mut padded = message.to_vec();
    padded.push(0x01);
    padded.resize(padded.len().next_multiple_of(136), 0);
    *padded.last_mut().unwrap() |= 0x80;
    let mut a = [[0u64; 5]; 5]; // [x][y]
    for block in padded.chunks(136) {
        for (i, lane) in block.chunks(8).enumerate() {
            a[i % 5][i / 5] ^= u64::from_le_bytes(lane.try_into().unwrap());
        }
        let mut lfsr = 1u32;
        for _ in 0..24 {
            let c: [u64; 5] = std::array::from_fn(|x| a[x].iter().fold(0, |acc, lane| acc ^ lane));
            let mut b = [[0u64; 5]; 5];
            for x in 0..5 {
                let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
                for y in 0..5 {
                    b[y][(2 * x + 3 * y) % 5] = (a[x][y] ^ d).rotate_left(RHO[x][y]);
                }
            }
            for x in 0..5 {
                for y in 0..5 {
                    a[x][y] = b[x][y] ^ (!b[(x + 1) % 5][y] & b[(x + 2) % 5][y]);
                }
            }
            for j in 0..7 {
                a[0][0] ^= u64::from(lfsr & 1) << ((1 << j) - 1);
                lfsr <<= 1;
                if lfsr & 0x100 != 0 {
                    lfsr ^= 0x171;
                }
            }
        }
    }
    let bytes: Vec<u8> = (0..4).flat_map(|x| a[x][0].to_le_bytes()).collect();
    bytes.try_into().unwrap()
}
