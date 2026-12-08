from ..zkdsl_implem.sha256 import *

# Hashes blocks given as halves of words and compares the result (tests/sha256.rs).


def main():
    tables = sha256_tables()
    n_blocks_buf = Array(1)
    hint_witness("n_blocks", n_blocks_buf)
    n_blocks = n_blocks_buf[0]
    states = Array((n_blocks + 1) * 8 * WORD)
    sha256_iv(tables, states)
    for b in range(0, n_blocks):
        block = Array(16 * WORD)
        halves = Array(32)
        hint_witness("block", halves)
        for i in unroll(0, 16):
            sha256_word(tables, halves[2 * i], halves[2 * i + 1], block + i * WORD)
            assert block[i * WORD] == halves[2 * i]
        sha256_compress(tables, states + b * 8 * WORD, block, states + (b + 1) * 8 * WORD)
    digest = Array(16)
    hint_witness("digest", digest)
    last = states + n_blocks * 8 * WORD
    for i in unroll(0, 8):
        assert last[i * WORD] == digest[2 * i]
        assert last[i * WORD + 1] == digest[2 * i + 1]
    return
