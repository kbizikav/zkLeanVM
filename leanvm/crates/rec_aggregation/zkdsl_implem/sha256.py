# SHA-256 in the guest: its compression function, for what a contract hashes and a proof must
# hash again. A word is WORD cells: its two halves of 16 bits as numbers (a number of 32 bits
# does not fit a field element), then for each of its 4 bytes, the least significant first, the
# address of the byte's row in the table of sha256_tables. A word is only ever made by
# sha256_word, which checks that its bytes are bytes, or by sha256_constant.
WORD = 6
HALF = 65536
# A row of the table of bytes, and one of the table of sums.
SHA256_BYTE_ROW = 16
SHA256_SUM_ROW = 8
SHA256_SUMS = 256 * SHA256_BYTE_ROW
SHA256_K = SHA256_SUMS + 256 * SHA256_SUM_ROW
# 4 bits with a zero above each: the sum of 3 of these has, in each pair of bits, how many of
# the 3 have the bit.
SHA256_SPREAD = [0, 1, 4, 5, 16, 17, 20, 21, 64, 65, 68, 69, 80, 81, 84, 85]
# The shifts of the functions of one word: the two of a round, then the two of the schedule,
# whose third shift drops the bits it moves out instead of bringing them around. The first
# of each is 2 or 3 past a multiple of 4: it is read with the address of the table of sums.
SHA256_SHIFTS = [[2, 13, 22], [6, 11, 25], [18, 7, 3], [19, 17, 10]]
# The state through the rounds, a link of SHA256_LINK cells after each: the word `a` then the halves
# of its sigma plus the majority of it and the two before; from SHA256_E_WORD the word `e` then the
# halves of its sigma plus the choice between the two before, plus the `e` of 3 links before,
# which is the `h` of the round that reads them.
SHA256_LINK = 16
SHA256_E_WORD = 8
SHA256_SUMS_OF = WORD
# The schedule, SHA256_SCHEDULED cells a word: its halves, the halves of its first sigma plus the word
# before, the halves of its second sigma plus the word 5 before. Word t is the sum of the
# first of word t - 15 and the second of word t - 2.
SHA256_SCHEDULED = 6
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
    # Three tables in one array.
    #
    # Of bytes, 256 rows. A row serves a byte of a word, and also the 8 bits that the high half
    # of a byte and the low half of the next make: a word is read through 8 such windows, one
    # every 4 bits, the last one wrapping around. Columns, for the 8 bits b:
    #   r - 1, r in 1..4   the spread of the 4 bits of b from bit r, times SHA256_SUM_ROW
    #   r + 2, r in 2..4   the same, plus the address of the table of sums (3 is unused)
    #   6, 7               the spread of the low 4 bits of b shifted down by 2, by 3
    #   8, 9               what the high 4 bits, and the low 4 bits, bring to the address of the
    #                      row of a window: column 9 of a byte plus column 8 of the byte below
    #   10, 11             the spread of the low 4 bits, and of the high 4 bits
    #   12, 13             the same, plus the address of the table of sums
    #   14, 15             the same of the 4 bits inverted
    #
    # Of sums, 256 rows: a sum of 2 or 3 spreads (times SHA256_SUM_ROW, plus the address of the table)
    # is the address of its row. Column i in 0..4 has 16^i times the 4 bits that are odd in the
    # sum, column 4 + i the 4 bits that at least 2 of the summed have.
    #
    # Then the round constants.
    tables = Array(SHA256_K + 128)
    sums = tables + SHA256_SUMS
    for b in unroll(0, 256):
        for r in unroll(1, 4):
            tables[b * SHA256_BYTE_ROW + r - 1] = SHA256_SUM_ROW * SHA256_SPREAD[div_floor(b, 2 ** r) % 16]
        for r in unroll(2, 4):
            tables[b * SHA256_BYTE_ROW + r + 2] = sums + SHA256_SUM_ROW * SHA256_SPREAD[div_floor(b, 2 ** r) % 16]
        tables[b * SHA256_BYTE_ROW + 6] = SHA256_SUM_ROW * SHA256_SPREAD[div_floor(b % 16, 4)]
        tables[b * SHA256_BYTE_ROW + 7] = SHA256_SUM_ROW * SHA256_SPREAD[div_floor(b % 16, 8)]
        tables[b * SHA256_BYTE_ROW + 8] = SHA256_BYTE_ROW * div_floor(b, 16)
        tables[b * SHA256_BYTE_ROW + 9] = tables + 16 * SHA256_BYTE_ROW * (b % 16)
        tables[b * SHA256_BYTE_ROW + 10] = SHA256_SUM_ROW * SHA256_SPREAD[b % 16]
        tables[b * SHA256_BYTE_ROW + 11] = SHA256_SUM_ROW * SHA256_SPREAD[div_floor(b, 16)]
        tables[b * SHA256_BYTE_ROW + 12] = sums + SHA256_SUM_ROW * SHA256_SPREAD[b % 16]
        tables[b * SHA256_BYTE_ROW + 13] = sums + SHA256_SUM_ROW * SHA256_SPREAD[div_floor(b, 16)]
        tables[b * SHA256_BYTE_ROW + 14] = sums + SHA256_SUM_ROW * SHA256_SPREAD[15 - b % 16]
        tables[b * SHA256_BYTE_ROW + 15] = sums + SHA256_SUM_ROW * SHA256_SPREAD[15 - div_floor(b, 16)]
    for s in unroll(0, 256):
        for i in unroll(0, 4):
            tables[SHA256_SUMS + s * SHA256_SUM_ROW + i] = 16 ** i * (
                s % 2 + 2 * (div_floor(s, 4) % 2) + 4 * (div_floor(s, 16) % 2) + 8 * (div_floor(s, 64) % 2)
            )
            tables[SHA256_SUMS + s * SHA256_SUM_ROW + 4 + i] = 16 ** i * (
                div_floor(s, 2) % 2 + 2 * (div_floor(s, 8) % 2) + 4 * (div_floor(s, 32) % 2) + 8 * (div_floor(s, 128) % 2)
            )
    for t in unroll(0, 64):
        tables[SHA256_K + 2 * t] = SHA256_K_HI[t]
        tables[SHA256_K + 2 * t + 1] = SHA256_K_LO[t]
    return tables


def sha256_iv(tables, state):
    # the state a hash starts from: 8 words
    for i in unroll(0, 8):
        state[i * WORD] = SHA256_IV_HI[i]
        state[i * WORD + 1] = SHA256_IV_LO[i]
        state[i * WORD + 2] = tables + SHA256_BYTE_ROW * (SHA256_IV_LO[i] % 256)
        state[i * WORD + 3] = tables + SHA256_BYTE_ROW * div_floor(SHA256_IV_LO[i], 256)
        state[i * WORD + 4] = tables + SHA256_BYTE_ROW * (SHA256_IV_HI[i] % 256)
        state[i * WORD + 5] = tables + SHA256_BYTE_ROW * div_floor(SHA256_IV_HI[i], 256)
    return


def sha256_constant(tables, high: Const, low: Const, out):
    # a word that the program fixes, as its two halves (2^31 is past the field)
    out[0] = high
    out[1] = low
    out[2] = tables + SHA256_BYTE_ROW * (low % 256)
    out[3] = tables + SHA256_BYTE_ROW * div_floor(low, 256)
    out[4] = tables + SHA256_BYTE_ROW * (high % 256)
    out[5] = tables + SHA256_BYTE_ROW * div_floor(high, 256)
    return


def sha256_word(tables, sum_hi, sum_lo, out):
    # The word that two sums of at most 7 halves are, the low one carrying into the high one
    # and what passes 32 bits dropped. Of two numbers that the prover gives, it is a word only
    # if they are halves: the caller compares out[0] with the high one.
    x = Array(WORD)
    sha256_reduce(tables, sum_hi, sum_lo, x, 1)
    for c in unroll(0, WORD):
        out[c] = x[c]
    return


@inline
def sha256_reduce(tables, sum_hi, sum_lo, x, step):
    # x, an array of the caller's frame: the halves at 0 and 1, the row of byte i at 2 + step * i.
    # A carry is less than 8 as the sums are less than 7 * 2^16, and no other value of it leaves
    # a half less than 2^16, which sha256_half checks.
    carry: Imm
    rest: Imm
    hint_div_floor(sum_lo, HALF, carry, rest)
    assert carry < 8
    x[1] = sum_lo - HALF * carry
    sha256_half(tables, x[1], x, 2, 2 + step)
    carried = sum_hi + carry
    dropped: Imm
    rest_hi: Imm
    hint_div_floor(carried, HALF, dropped, rest_hi)
    assert dropped < 8
    x[0] = carried - HALF * dropped
    sha256_half(tables, x[0], x, 2 + 2 * step, 2 + 3 * step)
    return


@inline
def sha256_half(tables, half, x, low, high):
    # x[low] and x[high]: the rows of the two bytes that `half` is. A row is only read at the
    # address of a number that is checked to be a byte.
    byte: Imm
    rest: Imm
    hint_div_floor(half, 256, byte, rest)
    assert byte < 256
    other = half - 256 * byte
    assert other < 256
    x[high] = tables + SHA256_BYTE_ROW * byte
    x[low] = tables + SHA256_BYTE_ROW * other
    return


@inline
def sha256_windows(x):
    # x[2 + k], k in 0..8: the row of the 8 bits of a word from bit 4 * k, around. Those at even
    # k are its bytes, which are there; these are the 4 between.
    for i in unroll(0, 4):
        above = x[2 + (2 * i + 2) % 8]
        below = x[2 + 2 * i]
        x[3 + 2 * i] = above[9] + below[8]
    return


@inline
def sha256_window(x, k, column):
    row = x[2 + k % 8]
    cell = row[column]
    return cell


@inline
def sha256_sigma(x, kind, hi0, lo0):
    # hi0 and lo0 plus the halves of the xor of the 3 shifts of the word of windows x. 4 bits
    # of a word shifted by 4 * q + r are those from bit r of a window, q windows further.
    hi: Mut = hi0
    lo: Mut = lo0
    for j in unroll(0, 8):
        first = sha256_window(x, j + div_floor(SHA256_SHIFTS[kind][0], 4), SHA256_SHIFTS[kind][0] % 4 + 2)
        second = sha256_window(x, j + div_floor(SHA256_SHIFTS[kind][1], 4), SHA256_SHIFTS[kind][1] % 4 - 1)
        row: Imm
        if kind < 2:
            third = sha256_window(x, j + div_floor(SHA256_SHIFTS[kind][2], 4), SHA256_SHIFTS[kind][2] % 4 - 1)
            row = first + second + third
        elif j + div_floor(SHA256_SHIFTS[kind][2], 4) < 7:
            third = sha256_window(x, j + div_floor(SHA256_SHIFTS[kind][2], 4), SHA256_SHIFTS[kind][2] % 4 - 1)
            row = first + second + third
        elif j + div_floor(SHA256_SHIFTS[kind][2], 4) == 7:
            # the top 4 bits of the word, which are the low 4 of the window that wraps
            third = sha256_window(x, 7, SHA256_SHIFTS[kind][2] % 4 + 4)
            row = first + second + third
        else:
            row = first + second
        if j < 4:
            lo += row[j]
        else:
            hi += row[j - 4]
    return hi, lo


@inline
def sha256_majority(x, q, b, c, hi0, lo0):
    # hi0 and lo0 plus the halves of the majority of the word of windows x and the words at
    # q + b and q + c
    hi: Mut = hi0
    lo: Mut = lo0
    for i in unroll(0, 4):
        mine = x[2 + 2 * i]
        second = q[b + 2 + i]
        third = q[c + 2 + i]
        low = mine[12] + second[10] + third[10]
        high = mine[13] + second[11] + third[11]
        if i < 2:
            lo += low[4 + 2 * i]
            lo += high[5 + 2 * i]
        else:
            hi += low[2 * i]
            hi += high[1 + 2 * i]
    return hi, lo


@inline
def sha256_choose(x, q, f, g, hi0, lo0):
    # hi0 and lo0 plus the halves of: the word at q + f where the word of windows x has a 1,
    # the word at q + g where it has a 0. Of 2 bits, both are 1 where at least 2 are.
    hi: Mut = hi0
    lo: Mut = lo0
    for i in unroll(0, 4):
        mine = x[2 + 2 * i]
        first = q[f + 2 + i]
        second = q[g + 2 + i]
        low_1 = mine[12] + first[10]
        low_0 = mine[14] + second[10]
        high_1 = mine[13] + first[11]
        high_0 = mine[15] + second[11]
        if i < 2:
            lo += low_1[4 + 2 * i]
            lo += low_0[4 + 2 * i]
            lo += high_1[5 + 2 * i]
            lo += high_0[5 + 2 * i]
        else:
            hi += low_1[2 * i]
            hi += low_0[2 * i]
            hi += high_1[1 + 2 * i]
            hi += high_0[1 + 2 * i]
    return hi, lo


@inline
def sha256_link_sums(q, xa, xe):
    # the sums of the link at q + 4 * SHA256_LINK, whose words have the windows xa and xe
    e_hi, e_lo = sha256_sigma(xe, 1, q[SHA256_LINK + SHA256_E_WORD], q[SHA256_LINK + SHA256_E_WORD + 1])
    e_hi_2, e_lo_2 = sha256_choose(xe, q, 3 * SHA256_LINK + SHA256_E_WORD, 2 * SHA256_LINK + SHA256_E_WORD, e_hi, e_lo)
    q[4 * SHA256_LINK + SHA256_E_WORD + SHA256_SUMS_OF] = e_hi_2
    q[4 * SHA256_LINK + SHA256_E_WORD + SHA256_SUMS_OF + 1] = e_lo_2
    a_hi, a_lo = sha256_sigma(xa, 0, 0, 0)
    a_hi_2, a_lo_2 = sha256_majority(xa, q, 3 * SHA256_LINK, 2 * SHA256_LINK, a_hi, a_lo)
    q[4 * SHA256_LINK + SHA256_SUMS_OF] = a_hi_2
    q[4 * SHA256_LINK + SHA256_SUMS_OF + 1] = a_lo_2
    return


@inline
def sha256_sigmas(x, wq, at, first, second):
    # of the word at wq + at, of windows x, the sums that later words need
    if first == 1:
        hi, lo = sha256_sigma(x, 2, wq[at - SHA256_SCHEDULED], wq[at - SHA256_SCHEDULED + 1])
        wq[at + 2] = hi
        wq[at + 3] = lo
    if second == 1:
        hi_2, lo_2 = sha256_sigma(x, 3, wq[at - 5 * SHA256_SCHEDULED], wq[at - 5 * SHA256_SCHEDULED + 1])
        wq[at + 4] = hi_2
        wq[at + 5] = lo_2
    return


@inline
def sha256_given(word, wq, at, first, second):
    # the same of a word of the block
    x = Array(10)
    for i in unroll(0, 4):
        x[2 + 2 * i] = word[2 + i]
    sha256_windows(x)
    sha256_sigmas(x, wq, at, first, second)
    return


@inline
def sha256_scheduled(tables, wq, first, second):
    # the word 16 after wq
    x = Array(10)
    sum_hi = wq[14 * SHA256_SCHEDULED + 4] + wq[SHA256_SCHEDULED + 2]
    sum_lo = wq[14 * SHA256_SCHEDULED + 5] + wq[SHA256_SCHEDULED + 3]
    sha256_reduce(tables, sum_hi, sum_lo, x, 2)
    wq[16 * SHA256_SCHEDULED] = x[0]
    wq[16 * SHA256_SCHEDULED + 1] = x[1]
    if first + second != 0:
        sha256_windows(x)
    sha256_sigmas(x, wq, 16 * SHA256_SCHEDULED, first, second)
    return


def sha256_compress(tables, state, block, out):
    # `state` and `out` are 8 words, `block` is 16.
    # The first sigma is read of words 1 to 48, the second of words 14 to 61.
    ws = Array(64 * SHA256_SCHEDULED)
    for t in unroll(0, 16):
        ws[t * SHA256_SCHEDULED] = block[t * WORD]
        ws[t * SHA256_SCHEDULED + 1] = block[t * WORD + 1]
    for t in range(1, 14):
        sha256_given(block + t * WORD, ws + (t - 1) * SHA256_SCHEDULED, SHA256_SCHEDULED, 1, 0)
    for t in range(14, 16):
        sha256_given(block + t * WORD, ws + (t - 5) * SHA256_SCHEDULED, 5 * SHA256_SCHEDULED, 1, 1)
    for t in range(16, 49):
        sha256_scheduled(tables, ws + (t - 16) * SHA256_SCHEDULED, 1, 1)
    for t in range(49, 62):
        sha256_scheduled(tables, ws + (t - 16) * SHA256_SCHEDULED, 0, 1)
    for t in range(62, 64):
        sha256_scheduled(tables, ws + (t - 16) * SHA256_SCHEDULED, 0, 0)

    # Round t reads d, c, b, a in the links t to t + 3, and h, g, f, e likewise, and makes the
    # link t + 4.
    chain = Array(68 * SHA256_LINK)
    for i in unroll(0, 4):
        for c in unroll(0, WORD):
            chain[(3 - i) * SHA256_LINK + c] = state[i * WORD + c]
            chain[(3 - i) * SHA256_LINK + SHA256_E_WORD + c] = state[(4 + i) * WORD + c]
    xa = Array(10)
    xe = Array(10)
    for i in unroll(0, 4):
        xa[2 + 2 * i] = state[2 + i]
        xe[2 + 2 * i] = state[4 * WORD + 2 + i]
    sha256_windows(xa)
    sha256_windows(xe)
    sha256_link_sums(chain - SHA256_LINK, xa, xe)
    for t in range(0, 64):
        sha256_round(tables, chain + t * SHA256_LINK, tables + SHA256_K + 2 * t, ws + t * SHA256_SCHEDULED)

    for i in unroll(0, 4):
        sha256_word(
            tables,
            state[i * WORD] + chain[(67 - i) * SHA256_LINK],
            state[i * WORD + 1] + chain[(67 - i) * SHA256_LINK + 1],
            out + i * WORD,
        )
        sha256_word(
            tables,
            state[(4 + i) * WORD] + chain[(67 - i) * SHA256_LINK + SHA256_E_WORD],
            state[(4 + i) * WORD + 1] + chain[(67 - i) * SHA256_LINK + SHA256_E_WORD + 1],
            out + (4 + i) * WORD,
        )
    return


@inline
def sha256_round(tables, q, k, w):
    # t1 is h, the sigma of e and the choice, which the link of e has summed, plus the round
    # constant and the scheduled word: 5 halves. The new a adds the 2 of the link of a.
    t1_hi = q[3 * SHA256_LINK + SHA256_E_WORD + SHA256_SUMS_OF] + k[0] + w[0]
    t1_lo = q[3 * SHA256_LINK + SHA256_E_WORD + SHA256_SUMS_OF + 1] + k[1] + w[1]
    xe = Array(10)
    sha256_reduce(tables, q[0] + t1_hi, q[1] + t1_lo, xe, 2)
    xa = Array(10)
    a_hi = t1_hi + q[3 * SHA256_LINK + SHA256_SUMS_OF]
    a_lo = t1_lo + q[3 * SHA256_LINK + SHA256_SUMS_OF + 1]
    sha256_reduce(tables, a_hi, a_lo, xa, 2)
    for c in unroll(0, 2):
        q[4 * SHA256_LINK + c] = xa[c]
        q[4 * SHA256_LINK + SHA256_E_WORD + c] = xe[c]
    for i in unroll(0, 4):
        q[4 * SHA256_LINK + 2 + i] = xa[2 + 2 * i]
        q[4 * SHA256_LINK + SHA256_E_WORD + 2 + i] = xe[2 + 2 * i]
    sha256_windows(xa)
    sha256_windows(xe)
    sha256_link_sums(q, xa, xe)
    return
