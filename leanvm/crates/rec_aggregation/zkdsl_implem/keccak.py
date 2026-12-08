# Keccak-f[1600] in the guest, for Keccak-256: what a contract hashes and a proof must hash
# again. Nothing in it is an addition of numbers, so nothing is range checked: a byte of the
# state is one cell, its 8 bits spread as the digits of a number in base 3 (times
# KECCAK_SUM_ROW, plus half the address of the table of sums). The sum of two such cells is
# the address of a row of that table, which has the xor and the and of the two bytes. A
# rotation is read from the row of a byte in the table of bytes.
#
# A lane of the state at an odd x is kept inverted (KECCAK_FLIP): of the two lanes that chi
# ands, one is then inverted and the other is not, and the row of their sum has the and. The
# pair of lanes 4 and 0 is the one that this leaves alike.
#
# A hash reads the tables only at a cell that the tables have, or at the sum of such cells of
# which each digit is at most 2: every address it reads is a row that keccak_tables wrote. The
# bytes that keccak_rows checks are all that comes from outside. A state or rows made elsewhere
# are the caller's to answer for.
#
# A cell of an array of the frame gets what a table has by `row[column] = array[i]`, the one
# instruction that says the two are equal: `array[i] = row[column]` reads into a variable
# first and copies it.
KECCAK_SUM_ROW = 4
KECCAK_BYTE_ROW = 32
# the spread of 4 bits, and of 8 ones
KECCAK_SPREAD = [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40]
KECCAK_ONES = 3280
KECCAK_FLIP = [0, 1, 0, 1, 0]
# the rotation of lane [x][y]
KECCAK_RHO = [
    [0, 36, 3, 41, 18],
    [1, 44, 10, 45, 2],
    [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14],
]
# The bytes 0, 1, 3 and 7 of the constant of each round: its other bytes are zero.
KECCAK_ROUND = [
    [1, 0, 0, 0], [130, 128, 0, 0], [138, 128, 0, 128], [0, 128, 128, 128],
    [139, 128, 0, 0], [1, 0, 128, 0], [129, 128, 128, 128], [9, 128, 0, 128],
    [138, 0, 0, 0], [136, 0, 0, 0], [9, 128, 128, 0], [10, 0, 128, 0],
    [139, 128, 128, 0], [139, 0, 0, 128], [137, 128, 0, 128], [3, 128, 0, 128],
    [2, 128, 0, 128], [128, 0, 0, 128], [10, 128, 0, 0], [10, 0, 128, 128],
    [129, 128, 128, 128], [128, 128, 0, 128], [1, 0, 128, 0], [8, 128, 128, 128],
]
# where byte j of the constant is in a row of KECCAK_ROUND, 8 if it is zero in every round
KECCAK_ROUND_AT = [0, 1, 8, 2, 8, 8, 8, 3]

# The tables, in one array. Cell 0 is half the address of the table of sums, cell 1 what the
# pair of lanes that are alike adds (keccak_chi).
KECCAK_RC = 2
KECCAK_ZERO = KECCAK_RC + 24 * 4
KECCAK_NIBBLES = KECCAK_ZERO + 200
KECCAK_BYTES = KECCAK_NIBBLES + 81 * KECCAK_SUM_ROW
KECCAK_SUMS = KECCAK_BYTES + 256 * KECCAK_BYTE_ROW
KECCAK_TABLES = KECCAK_SUMS + 6561 * KECCAK_SUM_ROW


def keccak_tables():
    # Of sums, 6561 rows: the sum of two spread bytes has a digit 0, 1 or 2 for each bit.
    #   0   the spread of the bits whose digit is 1: the xor
    #   1   the row, in the table of bytes, of the same byte
    #   2   the spread of the bits whose digit is 2: the and
    #   3   the spread of the bits whose digit is 0
    #
    # Of bytes, 256 rows. For a shift s in 0..8, and f = 1 for the byte inverted first:
    #   4 * s + 2 * f       the spread of the bits that stay in the byte shifted up by s
    #   4 * s + 2 * f + 1   the spread of the s bits that leave it, at the bottom of the next
    #   1 + 2 * f           (at s = 0, where no bit leaves) the byte itself
    #
    # A spread is times KECCAK_SUM_ROW, and all but the bits that leave are plus half the
    # address of the table of sums.
    #
    # Then the constants of the rounds, the state of zeros, and what the 4 high digits of a
    # sum bring to its row, from which the table of sums is filled.
    tables = Array(KECCAK_TABLES)
    bytes = tables + KECCAK_BYTES
    sums = tables + KECCAK_SUMS
    half = sums / 2
    tables[0] = half
    tables[1] = sums + KECCAK_SUM_ROW * KECCAK_ONES
    for t in unroll(0, 24):
        for i in unroll(0, 4):
            tables[KECCAK_RC + 4 * t + i] = half + KECCAK_SUM_ROW * (
                KECCAK_SPREAD[KECCAK_ROUND[t][i] % 16] + 81 * KECCAK_SPREAD[div_floor(KECCAK_ROUND[t][i], 16)]
            )
    for i in unroll(0, 200):
        tables[KECCAK_ZERO + i] = half + KECCAK_SUM_ROW * KECCAK_ONES * KECCAK_FLIP[div_floor(i, 8) % 5]
    for c in unroll(0, 256):
        for f in unroll(0, 2):
            # c is the byte of the row, inverted if f
            tables[KECCAK_BYTES + KECCAK_BYTE_ROW * ((1 - f) * c + f * (255 - c)) + 2 * f + 1] = c
            for s in unroll(0, 8):
                tables[KECCAK_BYTES + KECCAK_BYTE_ROW * ((1 - f) * c + f * (255 - c)) + 4 * s + 2 * f] = half + KECCAK_SUM_ROW * (
                    KECCAK_SPREAD[(c * (2 ** s)) % 16] + 81 * KECCAK_SPREAD[div_floor(c * (2 ** s), 16) % 16]
                )
            for s in unroll(1, 8):
                tables[KECCAK_BYTES + KECCAK_BYTE_ROW * ((1 - f) * c + f * (255 - c)) + 4 * s + 2 * f + 1] = KECCAK_SUM_ROW * (
                    KECCAK_SPREAD[div_floor(c, 2 ** (8 - s)) % 16] + 81 * KECCAK_SPREAD[div_floor(c, 2 ** (12 - s))]
                )
    for d0 in unroll(0, 3):
        for d1 in unroll(0, 3):
            for d2 in unroll(0, 3):
                for d3 in unroll(0, 3):
                    tables[KECCAK_NIBBLES + 4 * (d0 + 3 * d1 + 9 * d2 + 27 * d3)] = half + 81 * KECCAK_SUM_ROW * KECCAK_SPREAD[
                        d0 % 2 + 2 * (d1 % 2) + 4 * (d2 % 2) + 8 * (d3 % 2)
                    ]
                    tables[KECCAK_NIBBLES + 4 * (d0 + 3 * d1 + 9 * d2 + 27 * d3) + 1] = bytes + 16 * KECCAK_BYTE_ROW * (
                        d0 % 2 + 2 * (d1 % 2) + 4 * (d2 % 2) + 8 * (d3 % 2)
                    )
                    tables[KECCAK_NIBBLES + 4 * (d0 + 3 * d1 + 9 * d2 + 27 * d3) + 2] = half + 81 * KECCAK_SUM_ROW * KECCAK_SPREAD[
                        div_floor(d0, 2) + 2 * div_floor(d1, 2) + 4 * div_floor(d2, 2) + 8 * div_floor(d3, 2)
                    ]
                    tables[KECCAK_NIBBLES + 4 * (d0 + 3 * d1 + 9 * d2 + 27 * d3) + 3] = half + 81 * KECCAK_SUM_ROW * KECCAK_SPREAD[
                        div_floor(3 - d0, 3) + 2 * div_floor(3 - d1, 3) + 4 * div_floor(3 - d2, 3) + 8 * div_floor(3 - d3, 3)
                    ]
    nibbles = tables + KECCAK_NIBBLES
    for high in range(0, 81):
        # the 81 rows whose 4 high digits are those of `high`: a cell is one of 16 numbers
        part = nibbles + 4 * high
        rows = sums + 81 * KECCAK_SUM_ROW * high
        part_xor = part[0]
        part_row = part[1]
        part_and = part[2]
        part_none = part[3]
        xors = Array(16)
        byte_rows = Array(16)
        ands = Array(16)
        nones = Array(16)
        for n in unroll(0, 16):
            xors[n] = part_xor + KECCAK_SUM_ROW * KECCAK_SPREAD[n]
            byte_rows[n] = part_row + KECCAK_BYTE_ROW * n
            ands[n] = part_and + KECCAK_SUM_ROW * KECCAK_SPREAD[n]
            nones[n] = part_none + KECCAK_SUM_ROW * KECCAK_SPREAD[n]
        for d0 in unroll(0, 3):
            for d1 in unroll(0, 3):
                for d2 in unroll(0, 3):
                    for d3 in unroll(0, 3):
                        rows[4 * (d0 + 3 * d1 + 9 * d2 + 27 * d3)] = xors[d0 % 2 + 2 * (d1 % 2) + 4 * (d2 % 2) + 8 * (d3 % 2)]
                        rows[4 * (d0 + 3 * d1 + 9 * d2 + 27 * d3) + 1] = byte_rows[d0 % 2 + 2 * (d1 % 2) + 4 * (d2 % 2) + 8 * (d3 % 2)]
                        rows[4 * (d0 + 3 * d1 + 9 * d2 + 27 * d3) + 2] = ands[
                            div_floor(d0, 2) + 2 * div_floor(d1, 2) + 4 * div_floor(d2, 2) + 8 * div_floor(d3, 2)
                        ]
                        rows[4 * (d0 + 3 * d1 + 9 * d2 + 27 * d3) + 3] = nones[
                            div_floor(3 - d0, 3) + 2 * div_floor(3 - d1, 3) + 4 * div_floor(3 - d2, 3) + 8 * div_floor(3 - d3, 3)
                        ]
    return tables


@inline
def keccak_rows(tables, block, rows):
    # `rows`, an array of the caller's frame: the rows of the 136 numbers at `block`, which it
    # checks to be bytes
    bytes = tables + KECCAK_BYTES
    for i in unroll(0, 136):
        assert block[i] < 256
        rows[i] = bytes + KECCAK_BYTE_ROW * block[i]
    return


@inline
def keccak_absorb(state, rows, out):
    # `out`, an array of the caller's frame: the state with the 136 bytes xored in whose rows
    # are at `rows`. A hash starts from the state at tables + KECCAK_ZERO.
    for i in unroll(0, 136):
        row = rows[i]
        sum = state[i] + row[0]
        sum[0] = out[i]
    for i in unroll(136, 200):
        state[i] = out[i]
    return


@inline
def keccak_digest(tables, state, out):
    # the first 32 bytes of a state, as numbers
    half = tables[0]
    for i in unroll(0, 32):
        sum = state[i] + half
        row = sum[1]
        row[1 + 2 * KECCAK_FLIP[div_floor(i, 8)]] = out[i]
    return


def keccak_f(tables, state):
    # The address of the permuted state. A state is 200 cells, byte j of lane (x, y) at
    # 8 * (x + 5 * y) + j: it is the state of zeros of the tables, or made by keccak_absorb or here.
    # Two rounds a step: a step reads the state of the one before into its frame.
    links = Array(13)
    links[0] = state
    alike = tables[1]
    constants = tables + KECCAK_RC
    for t in range(0, 12):
        before = links[t]
        a = Array(200)
        for i in unroll(0, 200):
            before[i] = a[i]
        middle = Array(200)
        after = Array(200)
        pair = constants + 8 * t
        keccak_round(alike, pair, 0, a, middle)
        keccak_round(alike, pair, 4, middle, after)
        links[t + 1] = after
    return links[12]


@inline
def keccak_round(alike, constants, round, a, out):
    # `a` and `out` are arrays of the caller's frame, the constant of the round is at
    # constants + round.
    # theta: the row of each byte of the parity of a column, inverted as its lanes are
    parities = Array(40)
    for x in unroll(0, 5):
        for j in unroll(0, 8):
            two = a[8 * x + j] + a[8 * (x + 5) + j]
            three = two[0] + a[8 * (x + 10) + j]
            four = three[0] + a[8 * (x + 15) + j]
            five = four[0] + a[8 * (x + 20) + j]
            five[1] = parities[8 * x + j]
    # what a column adds: the parity of the one before, and of the one after turned by one bit
    adds = Array(40)
    for x in unroll(0, 5):
        for j in unroll(0, 8):
            before = parities[8 * ((x + 4) % 5) + j]
            after = parities[8 * ((x + 1) % 5) + j]
            carried = parities[8 * ((x + 1) % 5) + (j + 7) % 8]
            sum = before[2 * KECCAK_FLIP[(x + 4) % 5]] + after[4 + 2 * KECCAK_FLIP[(x + 1) % 5]] + carried[
                5 + 2 * KECCAK_FLIP[(x + 1) % 5]
            ]
            sum[0] = adds[8 * x + j]
    rows = Array(200)
    for i in unroll(0, 200):
        sum = a[i] + adds[8 * (div_floor(i, 8) % 5) + i % 8]
        sum[1] = rows[i]
    # rho and pi: lane (x, y) turned is lane (y, 2x + 3y), inverted if y is odd
    b = Array(200)
    for x in unroll(0, 5):
        for y in unroll(0, 5):
            for j in unroll(0, 8):
                keccak_turned(
                    rows,
                    b,
                    8 * (x + 5 * y),
                    8 * (y + 5 * ((2 * x + 3 * y) % 5)) + j,
                    j + 8 - div_floor(KECCAK_RHO[x][y], 8),
                    KECCAK_RHO[x][y] % 8,
                    (KECCAK_FLIP[x] + KECCAK_FLIP[y]) % 2,
                )
    # chi and iota
    for y in unroll(0, 5):
        for x in unroll(0, 5):
            for j in unroll(0, 8):
                if x + y == 0:
                    keccak_chi(alike, constants, b, out, j, 8 + j, 16 + j, 1, 0, round + KECCAK_ROUND_AT[j])
                else:
                    keccak_chi(
                        alike,
                        constants,
                        b,
                        out,
                        8 * (x + 5 * y) + j,
                        8 * ((x + 1) % 5 + 5 * y) + j,
                        8 * ((x + 2) % 5 + 5 * y) + j,
                        KECCAK_FLIP[(x + 1) % 5],
                        KECCAK_FLIP[(x + 2) % 5],
                        8,
                    )
    return


@inline
def keccak_turned(rows, b, lane, at, byte, shift, flip):
    # b[at]: a byte of the lane at `lane` turned, its low bits from byte `byte` of the lane
    # and its `shift` high bits from the byte below
    low = rows[lane + byte % 8]
    if shift == 0:
        low[2 * flip] = b[at]
    else:
        high = rows[lane + (byte + 7) % 8]
        b[at] = low[4 * shift + 2 * flip] + high[4 * shift + 2 * flip + 1]
    return


@inline
def keccak_chi(alike, constants, b, out, at, second, third, flip_second, flip_third, constant):
    # out[at]: the byte at `at` xor the and of the byte at `third` and the inverse of the one
    # at `second`. Of the two, the row of the sum has the and if the second is kept inverted,
    # and the bits that neither has if the third is. If neither is, `alike` plus the
    # difference is the row of the sum of the third and the inverse of the second.
    sum: Imm
    if flip_second == flip_third:
        sum = b[third] - b[second] + alike
    else:
        sum = b[second] + b[third]
    both = sum[2 + (1 - flip_second) * flip_third]
    result = b[at] + both
    if constant < 8:
        with_constant = result[0] + constants[constant]
        with_constant[0] = out[at]
    else:
        result[0] = out[at]
    return
