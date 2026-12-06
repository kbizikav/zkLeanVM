from recursion import *
from zk_piop import *
from pcd_info import *

# One step of proof-carrying data: a program that reads up to MAX_CHILDREN masked proofs of
# itself, all of one shape (src/pcd.rs). Its public input is the hash of
#     [domain, 0 x 7] [bytecode claim] [Fiat-Shamir capacity] [statement]
# The capacity names the program and its profile. A step cannot know its own, so it takes it
# from its input and reads its children under the same one; whoever checks the last proof of a
# chain compares it, and the bytecode claim, with the program.
# What a step states, given what its children state, is the application's rule: a module with
#     step_statement(n_children, child_statements, max_children: Const, statement)
# which reads the children's statements (max_children digests, zero past n_children) and writes
# the step's. pcd_hash.py is a stand-in; an application gives its own (src/pcd.rs).
STEP_APPLICATION_PLACEHOLDER

MAX_CHILDREN = MAX_CHILDREN_PLACEHOLDER
# Instructions that never run, for a program of the size its reader wants (src/pcd.rs).
BYTECODE_PAD = BYTECODE_PAD_PLACEHOLDER


def main():
    pub_mem = 0
    build_preamble_memory()
    # Cells the prover asks for and leaves unused, so that the memory of every step has one size.
    memory_padding_buf = Array(1)
    hint_witness("memory_padding", memory_padding_buf)
    memory_padding = memory_padding_buf[0]
    padding = Array(memory_padding + 1)
    padding[memory_padding] = 0
    if runtime_zero() == 1:
        never_run()

    info = Array(STEP_INFO_SIZE)
    hint_witness("step_info", info)
    ensure_well_formed_step_info(info)
    cap = info + INITIAL_FIAT_SHAMIR_CAP_OFFSET

    n_children_buf = Array(1)
    hint_witness("n_children", n_children_buf)
    n_children = n_children_buf[0]
    assert n_children <= MAX_CHILDREN

    child_statements = Array(MAX_CHILDREN * DIGEST_LEN)
    bytecode_claims = Array(2 * n_children)
    for c in range(0, n_children):
        child_info = Array(STEP_INFO_SIZE)
        hint_witness("child_info", child_info)
        ensure_well_formed_step_info(child_info)
        copy_8(cap, child_info + INITIAL_FIAT_SHAMIR_CAP_OFFSET)
        child_public_input = Array(DIGEST_LEN)
        slice_hash(child_info, STEP_INFO_NUM_CHUNKS, child_public_input)
        # the claim the child carries from its own children, and the one its proof leaves
        bytecode_claims[2 * c] = child_info + BYTECODE_CLAIM_OFFSET
        bytecode_claims[2 * c + 1] = zk_recursion(child_public_input, cap, ZK_N_PADS)
        copy_8(child_info + STATEMENT_OFFSET, child_statements + c * DIGEST_LEN)
    for c in range(n_children, MAX_CHILDREN):
        set_to_8_zeros(child_statements + c * DIGEST_LEN)

    step_statement(n_children, child_statements, MAX_CHILDREN, info + STATEMENT_OFFSET)

    bytecode_claim_output = info + BYTECODE_CLAIM_OFFSET
    if n_children == 0:
        for k in unroll(0, BYTECODE_POINT_N_VARS):
            set_to_5_zeros(bytecode_claim_output + k * DIM)
        bytecode_claim_output[BYTECODE_POINT_N_VARS * DIM] = BYTECODE_ZERO_EVAL
        for k in unroll(1, DIM):
            bytecode_claim_output[BYTECODE_POINT_N_VARS * DIM + k] = 0
    else:
        reduce_bytecode_claims(bytecode_claims, 2 * n_children, bytecode_claim_output, cap)

    slice_hash(info, STEP_INFO_NUM_CHUNKS, pub_mem)
    return


def runtime_zero():
    # a call, so that the compiler keeps what depends on it
    return 0


def never_run():
    # a function of its own: its cells are in the memory of a step only if it is called
    cells = Array(BYTECODE_PAD + 1)
    cells[0] = 1
    for j in unroll(0, BYTECODE_PAD):
        cells[j + 1] = cells[j] + 1
    return
