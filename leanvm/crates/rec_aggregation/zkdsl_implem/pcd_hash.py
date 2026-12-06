from hashing import *

# A stand-in for an application's rule (pcd_step.py): the statement of a step is the hash of
# its children's statements and of 8 values of its own.


def step_statement(n_children, child_statements, max_children: Const, statement):
    preimage = Array((max_children + 2) * DIGEST_LEN)
    preimage[0] = n_children
    for k in unroll(1, DIGEST_LEN):
        preimage[k] = 0
    for c in unroll(0, max_children):
        copy_8(child_statements + c * DIGEST_LEN, preimage + (1 + c) * DIGEST_LEN)
    hint_witness("local", preimage + (max_children + 1) * DIGEST_LEN)
    slice_hash(preimage, max_children + 2, statement)
    return
