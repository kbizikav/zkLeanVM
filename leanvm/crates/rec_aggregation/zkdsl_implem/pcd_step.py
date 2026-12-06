from recursion import *
from zk_piop import *

# One step of proof-carrying data: a program that reads up to MAX_CHILDREN masked proofs of
# itself, all of one shape (src/pcd.rs). Its public input is the hash of
#     [domain, 0 x 7] [bytecode claim] [Fiat-Shamir capacity] [statement]
# The capacity names the program and its profile. A step cannot know its own, so it takes it
# from its input and reads its children under the same one; whoever checks the last proof of a
# chain compares it, and the bytecode claim, with the program.
# ponytail: the statement is the hash of the children's statements and of 8 local values, a
# stand-in for an application's rule; an application replaces `step_statement`.

STEP_INFO_DOMAIN = 1346585649  # "PCD1"
MAX_CHILDREN = MAX_CHILDREN_PLACEHOLDER
BYTECODE_CLAIM_OFFSET = DIGEST_LEN
BYTECODE_CLAIM_NUM_CHUNKS = BYTECODE_CLAIM_SIZE_PADDED / DIGEST_LEN
INITIAL_FIAT_SHAMIR_CAP_OFFSET = BYTECODE_CLAIM_OFFSET + BYTECODE_CLAIM_SIZE_PADDED
STATEMENT_OFFSET = INITIAL_FIAT_SHAMIR_CAP_OFFSET + DIGEST_LEN
STEP_INFO_SIZE = STATEMENT_OFFSET + DIGEST_LEN
STEP_INFO_NUM_CHUNKS = STEP_INFO_SIZE / DIGEST_LEN
BYTECODE_SUMCHECK_PROOF_SIZE = BYTECODE_SUMCHECK_PROOF_SIZE_PLACEHOLDER


def main():
    pub_mem = 0
    build_preamble_memory()
    # Cells the prover asks for and leaves unused, so that the memory of every step has one size.
    memory_padding_buf = Array(1)
    hint_witness("memory_padding", memory_padding_buf)
    memory_padding = memory_padding_buf[0]
    padding = Array(memory_padding + 1)
    padding[memory_padding] = 0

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

    step_statement(n_children, child_statements, info + STATEMENT_OFFSET)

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


def step_statement(n_children, child_statements, statement):
    preimage = Array((MAX_CHILDREN + 2) * DIGEST_LEN)
    preimage[0] = n_children
    for k in unroll(1, DIGEST_LEN):
        preimage[k] = 0
    for c in unroll(0, MAX_CHILDREN):
        copy_8(child_statements + c * DIGEST_LEN, preimage + (1 + c) * DIGEST_LEN)
    hint_witness("local", preimage + (MAX_CHILDREN + 1) * DIGEST_LEN)
    slice_hash(preimage, MAX_CHILDREN + 2, statement)
    return


@inline
def ensure_well_formed_step_info(info):
    info[0] = STEP_INFO_DOMAIN
    for k in unroll(1, DIGEST_LEN):
        info[k] = 0
    for k in unroll(BYTECODE_CLAIM_OFFSET + BYTECODE_CLAIM_SIZE, INITIAL_FIAT_SHAMIR_CAP_OFFSET):
        info[k] = 0
    return


# as in main.py
def reduce_bytecode_claims(bytecode_claims, n_bytecode_claims, bytecode_claim_output, initial_fiat_shamir_cap):
    debug_assert(n_bytecode_claims != 0)
    bytecode_sumcheck_proof = Array(BYTECODE_SUMCHECK_PROOF_SIZE)
    hint_witness("bytecode_sumcheck_proof", bytecode_sumcheck_proof)
    reduction_capacity = Array(DIGEST_LEN)
    reduction_capacity[0] = initial_fiat_shamir_cap[0] + 1
    for i in unroll(1, DIGEST_LEN):
        reduction_capacity[i] = initial_fiat_shamir_cap[i]

    count_block = Array(DIGEST_LEN)
    count_block[0] = n_bytecode_claims
    for k in unroll(1, DIGEST_LEN):
        count_block[k] = 0
    rc_buf = Array(n_bytecode_claims)
    rc_buf[0] = slice_hash_continue(reduction_capacity, count_block, 1)

    for i in range(0, n_bytecode_claims - 1):
        running_capacity: Mut = rc_buf[i]
        claim_ptr = bytecode_claims[i]
        for k in unroll(BYTECODE_CLAIM_SIZE, BYTECODE_CLAIM_SIZE_PADDED):
            assert claim_ptr[k] == 0
        running_capacity = slice_hash_continue(running_capacity, claim_ptr, BYTECODE_CLAIM_NUM_CHUNKS)
        rc_buf[i + 1] = running_capacity

    running_capacity: Mut = rc_buf[n_bytecode_claims - 1]
    last_claim = bytecode_claims[n_bytecode_claims - 1]
    for k in unroll(BYTECODE_CLAIM_SIZE, BYTECODE_CLAIM_SIZE_PADDED):
        assert last_claim[k] == 0
    running_capacity = slice_hash_continue(running_capacity, last_claim, BYTECODE_CLAIM_NUM_CHUNKS - 1)
    reduction_fs: Mut = fs_new(bytecode_sumcheck_proof, running_capacity)
    reduction_fs = fs_observe_chunks(reduction_fs, last_claim + (BYTECODE_CLAIM_NUM_CHUNKS - 1) * DIGEST_LEN, 1)
    reduction_fs, alpha = fs_sample_ef(reduction_fs)
    alpha_powers = powers(alpha, n_bytecode_claims)

    all_values = Array(n_bytecode_claims * DIM)
    for i in range(0, n_bytecode_claims):
        claim_ptr = bytecode_claims[i]
        copy_ef(claim_ptr + BYTECODE_POINT_N_VARS * DIM, all_values + i * DIM)

    claimed_sum = Array(DIM)
    dot_product_ee_dynamic(all_values, alpha_powers, claimed_sum, n_bytecode_claims)
    reduction_fs, challenges, final_eval = sumcheck_verify(reduction_fs, BYTECODE_POINT_N_VARS, claimed_sum, 2)

    eq_evals = Array(n_bytecode_claims * DIM)
    for i in range(0, n_bytecode_claims):
        claim_ptr = bytecode_claims[i]
        poly_eq_ee(claim_ptr, challenges, eq_evals + i * DIM, BYTECODE_POINT_N_VARS)
    w_r = Array(DIM)
    dot_product_ee_dynamic(eq_evals, alpha_powers, w_r, n_bytecode_claims)
    bytecode_value_at_r = div_extension_ret(final_eval, w_r)

    copy_many_ef(challenges, bytecode_claim_output, BYTECODE_POINT_N_VARS)
    copy_ef(bytecode_value_at_r, bytecode_claim_output + BYTECODE_POINT_N_VARS * DIM)
    return
