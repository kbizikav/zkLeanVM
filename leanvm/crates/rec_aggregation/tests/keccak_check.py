from ..zkdsl_implem.keccak import *

# Hashes blocks given as bytes and compares the result (tests/keccak.rs).


def main():
    tables = keccak_tables()
    n_blocks_buf = Array(1)
    hint_witness("n_blocks", n_blocks_buf)
    n_blocks = n_blocks_buf[0]
    states = Array(n_blocks + 1)
    states[0] = tables + KECCAK_ZERO
    for b in range(0, n_blocks):
        block = Array(136)
        hint_witness("block", block)
        rows = Array(136)
        keccak_rows(tables, block, rows)
        absorbed = Array(200)
        keccak_absorb(states[b], rows, absorbed)
        states[b + 1] = keccak_f(tables, absorbed)
    digest = Array(32)
    hint_witness("digest", digest)
    bytes = Array(32)
    keccak_digest(tables, states[n_blocks], bytes)
    for i in unroll(0, 32):
        assert bytes[i] == digest[i]
    return
