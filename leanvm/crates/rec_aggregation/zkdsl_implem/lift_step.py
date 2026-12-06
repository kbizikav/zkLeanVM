from recursion import *
from zk_piop import *
from pcd_info import *

# The lift of the last proof of a chain of steps (pcd_step.py), for the terminal node. As
# lift_execution.py, with two differences: what it passes on is the step's statement, and the
# claim the step carries of its program, from the proofs below it, is reduced with the one its
# own proof leaves. Whoever checks the lift's claim has then checked the whole chain's.
LEAF_INFO_DOMAIN = 1279677489  # "LFT1"
EXPECTED_CHILD_CAP = EXPECTED_CHILD_CAP_PLACEHOLDER


def main():
    pub_mem = 0
    build_preamble_memory()

    # as a step's: [domain][bytecode claim][capacity][statement]
    leaf_info = Array(STEP_INFO_SIZE)
    hint_witness("leaf_info", leaf_info)
    leaf_info[0] = LEAF_INFO_DOMAIN
    leaf_info[1] = 1
    set_to_6_zeros(leaf_info + 2)
    for k in unroll(BYTECODE_CLAIM_OFFSET + BYTECODE_CLAIM_SIZE, INITIAL_FIAT_SHAMIR_CAP_OFFSET):
        leaf_info[k] = 0
    child_cap = leaf_info + INITIAL_FIAT_SHAMIR_CAP_OFFSET
    for k in unroll(0, DIGEST_LEN):
        child_cap[k] = EXPECTED_CHILD_CAP[k]

    step_info = Array(STEP_INFO_SIZE)
    hint_witness("child_info", step_info)
    ensure_well_formed_step_info(step_info)
    copy_8(child_cap, step_info + INITIAL_FIAT_SHAMIR_CAP_OFFSET)
    step_public_input = Array(DIGEST_LEN)
    slice_hash(step_info, STEP_INFO_NUM_CHUNKS, step_public_input)

    claims = Array(2)
    claims[0] = step_info + BYTECODE_CLAIM_OFFSET
    claims[1] = zk_recursion(step_public_input, child_cap, ZK_N_PADS)
    reduce_bytecode_claims(claims, 2, leaf_info + BYTECODE_CLAIM_OFFSET, child_cap)
    copy_8(step_info + STATEMENT_OFFSET, leaf_info + STATEMENT_OFFSET)

    slice_hash(leaf_info, STEP_INFO_NUM_CHUNKS, pub_mem)
    return
