from ..zkdsl_implem.sha256 import *

# Hashes blocks given as halves of words and compares the result (tests/sha256.rs).


def main():
    tables = sha256_tables()
    n_blocks_buf = Array(1)
    hint_witness("n_blocks", n_blocks_buf)
    n_blocks = n_blocks_buf[0]
    states = Array((n_blocks + 1) * 8 * WORD)
    sha256_iv(states)
    for b in range(0, n_blocks):
        w = Array(64 * WORD)
        halves = Array(32)
        hint_witness("block", halves)
        for i in unroll(0, 16):
            sha256_word(halves[2 * i], halves[2 * i + 1], w + i * WORD)
        sha256_compress(tables, states + b * 8 * WORD, w, states + (b + 1) * 8 * WORD)
    digest = Array(16)
    hint_witness("digest", digest)
    last = states + n_blocks * 8 * WORD
    for i in unroll(0, 8):
        assert last[i * WORD + 32] == digest[2 * i]
        assert last[i * WORD + 33] == digest[2 * i + 1]
    return
