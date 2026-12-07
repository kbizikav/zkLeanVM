# SHA-256 in the guest: its compression function, for what a contract hashes and a proof must
# hash again. A word is WORD cells: its 32 bits, most significant first, then its two halves of
# 16 bits as numbers (a number of 32 bits does not fit a field element).
WORD = 34
HALF = 65536
SHA256_K_HI = [
    17034, 28983, 46528, 59829, 14678, 23025, 37439, 43804,
    55303, 4739, 9265, 21772, 29374, 32990, 39900, 49563,
    58523, 61374, 4033, 9228, 11753, 19060, 23728, 30457,
    38974, 43057, 45059, 48985, 50912, 54695, 1738, 5161,
    10167, 11803, 19756, 21304, 25866, 30314, 33218, 37490,
    41663, 43034, 49739, 51052, 53650, 54937, 62478, 4202,
    6564, 7735, 10056, 13488, 14620, 20184, 23452, 26670,
    29839, 30885, 33992, 36039, 37054, 42064, 48889, 50801,
]
SHA256_K_LO = [
    12184, 17553, 64463, 56229, 49755, 4593, 33444, 24277,
    43672, 23297, 34238, 32195, 23924, 45566, 1703, 61812,
    27073, 18310, 40390, 41420, 11375, 33962, 43484, 35034,
    20818, 50797, 10184, 32711, 3059, 37191, 25425, 10599,
    2693, 8504, 28156, 3347, 29524, 2747, 51502, 11397,
    59553, 26187, 35696, 20899, 59417, 1572, 13701, 41072,
    49430, 27656, 30540, 48309, 3251, 43594, 51791, 28659,
    33518, 25455, 30740, 520, 65530, 27883, 41975, 30962,
]
SHA256_IV_HI = [
    27145, 47975, 15470, 42319, 20750, 39685, 8067, 23520,
]
SHA256_IV_LO = [
    58983, 44677, 62322, 62778, 21119, 26764, 55723, 52505,
]


def sha256_tables():
    # Read by the number of ones among 3 bits, per place in a half: 16 tables of the place's
    # weight where that number is odd, then 16 where it is 2 or 3. Then the round constants.
    tables = Array(128 + 128)
    for j in unroll(0, 16):
        tables[4 * j] = 0
        tables[4 * j + 1] = 2 ** (15 - j)
        tables[4 * j + 2] = 0
        tables[4 * j + 3] = 2 ** (15 - j)
        tables[64 + 4 * j] = 0
        tables[64 + 4 * j + 1] = 0
        tables[64 + 4 * j + 2] = 2 ** (15 - j)
        tables[64 + 4 * j + 3] = 2 ** (15 - j)
    for t in unroll(0, 64):
        tables[128 + 2 * t] = SHA256_K_HI[t]
        tables[128 + 2 * t + 1] = SHA256_K_LO[t]
    return tables


def sha256_iv(state):
    # the state a hash starts from: 8 words
    for i in unroll(0, 8):
        for j in unroll(0, 16):
            state[i * WORD + j] = div_floor(SHA256_IV_HI[i], 2 ** (15 - j)) % 2
            state[i * WORD + 16 + j] = div_floor(SHA256_IV_LO[i], 2 ** (15 - j)) % 2
        state[i * WORD + 32] = SHA256_IV_HI[i]
        state[i * WORD + 33] = SHA256_IV_LO[i]
    return


def sha256_constant(high: Const, low: Const, out):
    # a word that the program fixes, as its two halves (2^31 is past the field)
    for j in unroll(0, 16):
        out[j] = div_floor(high, 2 ** (15 - j)) % 2
        out[16 + j] = div_floor(low, 2 ** (15 - j)) % 2
    out[32] = high
    out[33] = low
    return


def sha256_compress(tables, state, w, out):
    # `state` and `out` are 8 words. `w` has room for 64, of which the first 16 are the block.
    odd = tables
    majority = tables + 64
    k = tables + 128
    for t in range(16, 64):
        s0 = Array(2)
        sha256_small_sigma(odd, w + (t - 15) * WORD, 7, 18, 3, s0)
        s1 = Array(2)
        sha256_small_sigma(odd, w + (t - 2) * WORD, 17, 19, 10, s1)
        w7 = w + (t - 7) * WORD
        w16 = w + (t - 16) * WORD
        sha256_word(s0[0] + s1[0] + w7[32] + w16[32], s0[1] + s1[1] + w7[33] + w16[33], w + t * WORD)

    # round t reads a, b, c, d at as + (t + 3, t + 2, t + 1, t) words, and e, f, g, h likewise
    as = Array(68 * WORD)
    es = Array(68 * WORD)
    for i in unroll(0, 4):
        for c in unroll(0, WORD):
            as[(3 - i) * WORD + c] = state[i * WORD + c]
            es[(3 - i) * WORD + c] = state[(4 + i) * WORD + c]
    for t in range(0, 64):
        a = as + (t + 3) * WORD
        e = es + (t + 3) * WORD
        d = as + t * WORD
        h = es + t * WORD
        wt = w + t * WORD
        s1 = Array(2)
        sha256_big_sigma(odd, e, 6, 11, 25, s1)
        ch = Array(2)
        sha256_choose(e, e - WORD, e - 2 * WORD, ch)
        s0 = Array(2)
        sha256_big_sigma(odd, a, 2, 13, 22, s0)
        mj = Array(2)
        sha256_majority(majority, a, a - WORD, a - 2 * WORD, mj)
        t1_hi = h[32] + s1[0] + ch[0] + k[2 * t] + wt[32]
        t1_lo = h[33] + s1[1] + ch[1] + k[2 * t + 1] + wt[33]
        sha256_word(d[32] + t1_hi, d[33] + t1_lo, es + (t + 4) * WORD)
        sha256_word(t1_hi + s0[0] + mj[0], t1_lo + s0[1] + mj[1], as + (t + 4) * WORD)

    for i in unroll(0, 4):
        old_a = state + i * WORD
        new_a = as + (67 - i) * WORD
        sha256_word(old_a[32] + new_a[32], old_a[33] + new_a[33], out + i * WORD)
        old_e = state + (4 + i) * WORD
        new_e = es + (67 - i) * WORD
        sha256_word(old_e[32] + new_e[32], old_e[33] + new_e[33], out + (4 + i) * WORD)
    return


def sha256_word(sum_hi, sum_lo, out):
    # The word that sums of at most 7 halves make, mod 2^32: its bits are checked to be bits.
    carry: Imm
    lo: Imm
    hint_div_floor(sum_lo, HALF, carry, lo)
    assert carry < 8
    assert carry * HALF + lo == sum_lo
    carried = sum_hi + carry
    over: Imm
    hi: Imm
    hint_div_floor(carried, HALF, over, hi)
    assert over < 8
    assert over * HALF + hi == carried
    sha256_half(hi, out)
    sha256_half(lo, out + 16)
    out[32] = hi
    out[33] = lo
    return


def sha256_half(half, bits):
    # 16 bits that make `half`, which is then below 2^16
    hint_decompose_bits(half, bits, 16)
    sum: Mut = 0
    for j in unroll(0, 16):
        b = bits[j]
        assert b * (1 - b) == 0
        sum += b * 2 ** (15 - j)
    assert sum == half
    return


def sha256_big_sigma(odd, x, r1: Const, r2: Const, r3: Const, out):
    # the halves of x rotated right by r1, by r2 and by r3, xored
    hi: Mut = 0
    for i in unroll(0, 16):
        ones = x[(i + 32 - r1) % 32] + x[(i + 32 - r2) % 32] + x[(i + 32 - r3) % 32]
        hi += odd[4 * i + ones]
    lo: Mut = 0
    for i in unroll(16, 32):
        ones = x[(i + 32 - r1) % 32] + x[(i + 32 - r2) % 32] + x[(i + 32 - r3) % 32]
        lo += odd[4 * (i - 16) + ones]
    out[0] = hi
    out[1] = lo
    return


def sha256_small_sigma(odd, x, r1: Const, r2: Const, s: Const, out):
    # the halves of x rotated right by r1 and by r2 and shifted right by s (below 16), xored
    hi: Mut = 0
    for i in unroll(0, s):
        ones = x[(i + 32 - r1) % 32] + x[(i + 32 - r2) % 32]
        hi += odd[4 * i + ones]
    for i in unroll(s, 16):
        ones = x[(i + 32 - r1) % 32] + x[(i + 32 - r2) % 32] + x[i - s]
        hi += odd[4 * i + ones]
    lo: Mut = 0
    for i in unroll(16, 32):
        ones = x[(i + 32 - r1) % 32] + x[(i + 32 - r2) % 32] + x[i - s]
        lo += odd[4 * (i - 16) + ones]
    out[0] = hi
    out[1] = lo
    return


def sha256_choose(e, f, g, out):
    # the halves of: f where e is 1, g where it is 0, which is g, plus f - g where e is 1
    hi: Mut = g[32]
    for i in unroll(0, 16):
        hi += e[i] * (f[i] - g[i]) * 2 ** (15 - i)
    lo: Mut = g[33]
    for i in unroll(16, 32):
        lo += e[i] * (f[i] - g[i]) * 2 ** (31 - i)
    out[0] = hi
    out[1] = lo
    return


def sha256_majority(majority, a, b, c, out):
    hi: Mut = 0
    for i in unroll(0, 16):
        ones = a[i] + b[i] + c[i]
        hi += majority[4 * i + ones]
    lo: Mut = 0
    for i in unroll(16, 32):
        ones = a[i] + b[i] + c[i]
        lo += majority[4 * (i - 16) + ones]
    out[0] = hi
    out[1] = lo
    return
