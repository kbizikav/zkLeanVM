from hashing import *
from sha256 import *

# The rules of zERC20, as the application of pcd_step.py (host side: src/zerc20.rs). A step is
# of a transfer, of the history of the chain, or of an exit, which hands withdrawals to the
# contract (two kinds of step). One program for all, so that each kind reads the others.
#
# A transfer spends any number of notes and makes any number of notes. Its proof is the last of
# a chain of steps: each step spends some notes and states what the chain has spent so far,
#     ACC: H(TAG_ACC, root, nullifiers, sum)
# and the last one also makes the outputs and states the transfer,
#     TX:  H(TAG_TX, root, nullifiers, out_root, withdrawn)
# `root` is the root of the tree of everything that happened on chain, of depth TREE_DEPTH.
# Its leaf for an event is H(TAG_LEAF, tx_leaf, the root before the event), so the tree holds
# its own past roots. That the root is the chain's is for whoever receives the proof to check.
# `nullifiers` chains the nullifiers of the notes spent, compress(compress(0, n_0), n_1)...
# Amounts are 4 limbs of 16 bits in a chunk, least significant first.
#
# A note is H(TAG_NOTE, to, value, salt) with to = H(TAG_TO, secret, nullifier): knowing the
# secret spends it, under that nullifier. It is in the tree as a deposit,
#     tx_leaf = H(TAG_DEPOSIT, value, commitment),  commitment = H(TAG_COMMIT, to, salt)
# where the value is the chain's alone (what the contract took), so that no deposit is lost to
# a commitment that says another value; or as one of the outputs of a transfer,
#     tx_leaf = H(TAG_SPEND, nullifiers', out_root')
# where out_root' = H([TAG_OUT, depth], root of the notes' tree of that depth). The transfer
# then needs its proof, a child of this step that states TX for those values, under a root of
# this tree's past. A withdrawal is a transfer whose proof the chain checks, and which the chain
# records like any other: it may make notes too.
#
# The contract keeps no tree, and hashes with SHA-256 only (sha256.py is that hash here). It
# keeps the chain of what happened: from 32 zero bytes, each link is
#     chain' = SHA-256(chain | kind as 4 bytes | data)
#     LINK_DEPOSIT:   data = value as 8 bytes | commitment       (an event)
#     LINK_NULLIFIER: data = nullifier                           (a transfer's, but for its last)
#     LINK_SPEND:     data = the transfer's last nullifier | out_root  (an event)
# A commitment and an out_root are their 8 elements as 4 bytes each. A nullifier is any 32 bytes on
# chain (the contract makes it the hash of the key that signs the transfer); in a proof it is
# compress(its first 16 bytes, its last 16 bytes), 2 bytes an element.
# A step of the history follows links and states
#     HIST: H(TAG_HIST, chain, root, number of events, nullifiers)
# with the chain as 16 numbers of 2 bytes, and the chained nullifiers of a transfer whose last
# link is still to come (zero between events). So a root is the chain's if it is stated with a
# chain the contract had.
#
# An exit hands withdrawals to the contract: transfers that are events of the history, with
# what each withdraws. It states
#     EXIT: H(TAG_EXIT, chain, root, digest, item)
# A step of it reads the history or the exit so far, then a transfer under that root or one of
# its past, finds the transfer's event in the tree and leaves it as the item:
# [the event's index as 2 numbers of 2 bytes, withdrawn as 4, 1, 0]. A fold step then takes it in,
#     digest' = SHA-256(digest | index as 8 bytes | withdrawn as 8 bytes)
# from digest = chain, and leaves no item. The last fold states the digest itself, 30 bits of
# each of its 8 words to an element: the contract computes the same from a chain it had and
# what it pays, and checks the proof of that statement (through lift_step.py and the terminal
# node), which needs no hash of this field.

TAG_TO = 1
TAG_NOTE = 2
TAG_DEPOSIT = 3
TAG_SPEND = 4
TAG_LEAF = 5
TAG_OUT = 6
TAG_ACC = 7
TAG_TX = 8
TAG_HIST = 9
TAG_EXIT = 10
TAG_COMMIT = 11
LINK_DEPOSIT = 1
LINK_NULLIFIER = 2
LINK_SPEND = 3
TREE_DEPTH = 32
# The number of events is one field element: bits of it past these are zero.
COUNT_BITS = 30
LIMB = 65536
N_LIMBS = 4
# Sums of limbs must not wrap around the field, nor their carries reach 2^14: at most this many
# notes in a step and out of a transfer.
MAX_NOTES = 8192
MAX_OUT_DEPTH = 13
KIND_DEPOSIT = 0
KIND_SPEND = 1
STEP_TRANSFER = 0
STEP_HISTORY = 1
STEP_EXIT = 2
STEP_FOLD = 3


def step_statement(n_children, child_statements, max_children: Const, statement):
    step_buf = Array(1)
    hint_witness("zerc20_kind", step_buf)
    step = step_buf[0]
    if step == STEP_TRANSFER:
        transfer_step(n_children, child_statements, statement)
    elif step == STEP_HISTORY:
        history_step(n_children, child_statements, statement)
    elif step == STEP_EXIT:
        exit_step(n_children, child_statements, statement)
    else:
        assert step == STEP_FOLD
        fold_step(n_children, child_statements, statement)
    return


def transfer_step(n_children, child_statements, statement):
    # [has a previous step, notes spent here, is the last step]
    shape = Array(3)
    hint_witness("zerc20_step", shape)
    has_previous = shape[0]
    n_inputs = shape[1]
    is_last = shape[2]
    assert n_inputs <= MAX_NOTES
    root = Array(DIGEST_LEN)
    hint_witness("zerc20_root", root)

    # what the chain has spent: per note, the nullifiers so far, the sum so far, the children read
    nullifiers = Array((n_inputs + 1) * DIGEST_LEN)
    sums = Array((n_inputs + 1) * N_LIMBS)
    children_read = Array(n_inputs + 1)
    if has_previous == 1:
        assert n_children != 0
        previous = Array(4 * DIGEST_LEN)
        tag_chunk(previous, TAG_ACC)
        copy_8(root, previous + DIGEST_LEN)
        # its nullifiers and its sum: the child's statement is the check
        hint_witness("zerc20_previous", previous + 2 * DIGEST_LEN)
        slice_hash(previous, 4, child_statements)
        copy_8(previous + 2 * DIGEST_LEN, nullifiers)
        for k in unroll(0, N_LIMBS):
            sums[k] = previous[3 * DIGEST_LEN + k]
        children_read[0] = 1
    else:
        assert has_previous == 0
        set_to_8_zeros(nullifiers)
        for k in unroll(0, N_LIMBS):
            sums[k] = 0
        children_read[0] = 0

    for i in range(0, n_inputs):
        # the note, and the right to spend it
        owner = Array(3 * DIGEST_LEN)
        tag_chunk(owner, TAG_TO)
        hint_witness("zerc20_input_owner", owner + DIGEST_LEN)  # secret, nullifier
        note = Array(4 * DIGEST_LEN)
        tag_chunk(note, TAG_NOTE)
        slice_hash(owner, 3, note + DIGEST_LEN)
        hint_witness("zerc20_input_note", note + 2 * DIGEST_LEN)  # value, salt
        value = note + 2 * DIGEST_LEN
        check_amount(value)
        note_hash = Array(DIGEST_LEN)
        slice_hash(note, 4, note_hash)

        # where it comes from
        tx = Array(3 * DIGEST_LEN)
        kind_buf = Array(1)
        hint_witness("zerc20_input_kind", kind_buf)
        kind = kind_buf[0]
        read = children_read[i]
        if kind == KIND_DEPOSIT:
            tag_chunk(tx, TAG_DEPOSIT)
            copy_8(value, tx + DIGEST_LEN)
            commitment = Array(3 * DIGEST_LEN)
            tag_chunk(commitment, TAG_COMMIT)
            copy_8(note + DIGEST_LEN, commitment + DIGEST_LEN)
            copy_8(note + 3 * DIGEST_LEN, commitment + 2 * DIGEST_LEN)
            slice_hash(commitment, 3, tx + 2 * DIGEST_LEN)
            children_read[i + 1] = read
        else:
            assert kind == KIND_SPEND
            # the transfer that made it states: [TAG_TX][its root][its nullifiers][out_root][withdrawn]
            made_by = Array(5 * DIGEST_LEN)
            tag_chunk(made_by, TAG_TX)
            hint_witness("zerc20_made_by", made_by + DIGEST_LEN)  # its root, its nullifiers
            # whatever it withdrew: it made that much less
            hint_witness("zerc20_made_by_withdrawn", made_by + 4 * DIGEST_LEN)
            depth_buf = Array(1)
            hint_witness("zerc20_out_depth", depth_buf)
            depth = depth_buf[0]
            assert depth <= MAX_OUT_DEPTH
            outputs = Array(2 * DIGEST_LEN)
            outputs[0] = TAG_OUT
            outputs[1] = depth
            set_to_6_zeros(outputs + 2)
            notes_root = merkle_climb(note_hash, depth)
            copy_8(notes_root, outputs + DIGEST_LEN)
            slice_hash(outputs, 2, made_by + 3 * DIGEST_LEN)
            # its proof is the next child
            assert read < n_children
            slice_hash(made_by, 5, child_statements + read * DIGEST_LEN)
            children_read[i + 1] = read + 1
            # its root is of this tree's past (it is older than this one, which holds the transfer)
            check_past_root(made_by + DIGEST_LEN, root)
            tag_chunk(tx, TAG_SPEND)
            copy_8(made_by + 2 * DIGEST_LEN, tx + DIGEST_LEN)
            copy_8(made_by + 3 * DIGEST_LEN, tx + 2 * DIGEST_LEN)

        # it happened on chain
        event = Array(3 * DIGEST_LEN)
        tag_chunk(event, TAG_LEAF)
        slice_hash(tx, 3, event + DIGEST_LEN)
        hint_witness("zerc20_root_before", event + 2 * DIGEST_LEN)
        leaf = Array(DIGEST_LEN)
        slice_hash(event, 3, leaf)
        event_root = merkle_climb(leaf, TREE_DEPTH)
        copy_8(event_root, root)

        poseidon16_compress_half(
            nullifiers + i * DIGEST_LEN, owner + 2 * DIGEST_LEN, nullifiers + (i + 1) * DIGEST_LEN
        )
        for k in unroll(0, N_LIMBS):
            sums[(i + 1) * N_LIMBS + k] = sums[i * N_LIMBS + k] + value[k]

    # every child is the previous step or the proof of a transfer above
    assert children_read[n_inputs] == n_children
    spent = normalize(sums + n_inputs * N_LIMBS)
    all_nullifiers = nullifiers + n_inputs * DIGEST_LEN

    if is_last == 1:
        transfer = Array(5 * DIGEST_LEN)
        tag_chunk(transfer, TAG_TX)
        copy_8(root, transfer + DIGEST_LEN)
        copy_8(all_nullifiers, transfer + 2 * DIGEST_LEN)
        withdrawn = transfer + 4 * DIGEST_LEN
        hint_witness("zerc20_withdrawn", withdrawn)
        check_amount(withdrawn)

        n_outputs_buf = Array(1)
        hint_witness("zerc20_n_outputs", n_outputs_buf)
        n_outputs = n_outputs_buf[0]
        assert n_outputs <= MAX_NOTES
        made = Array((n_outputs + 1) * N_LIMBS)
        for k in unroll(0, N_LIMBS):
            made[k] = withdrawn[k]
        if n_outputs == 0:
            set_to_8_zeros(transfer + 3 * DIGEST_LEN)
        else:
            depth_buf = Array(1)
            hint_witness("zerc20_out_depth", depth_buf)
            depth = depth_buf[0]
            assert depth <= MAX_OUT_DEPTH
            width = two_exp(depth)
            assert n_outputs <= width
            # node j has the children 2j and 2j + 1; the notes are the nodes from `width` on
            nodes = Array(2 * width * DIGEST_LEN)
            for i in range(0, n_outputs):
                note = Array(4 * DIGEST_LEN)
                tag_chunk(note, TAG_NOTE)
                hint_witness("zerc20_output", note + DIGEST_LEN)  # to, value, salt
                check_amount(note + 2 * DIGEST_LEN)
                slice_hash(note, 4, nodes + (width + i) * DIGEST_LEN)
                for k in unroll(0, N_LIMBS):
                    made[(i + 1) * N_LIMBS + k] = made[i * N_LIMBS + k] + note[2 * DIGEST_LEN + k]
            for i in range(n_outputs, width):
                set_to_8_zeros(nodes + (width + i) * DIGEST_LEN)
            for k in range(1, width):
                j = width - k
                poseidon16_compress_half(
                    nodes + 2 * j * DIGEST_LEN, nodes + (2 * j + 1) * DIGEST_LEN, nodes + j * DIGEST_LEN
                )
            outputs = Array(2 * DIGEST_LEN)
            outputs[0] = TAG_OUT
            outputs[1] = depth
            set_to_6_zeros(outputs + 2)
            copy_8(nodes + DIGEST_LEN, outputs + DIGEST_LEN)
            slice_hash(outputs, 2, transfer + 3 * DIGEST_LEN)

        # what was spent is what was made and withdrawn
        total = normalize(made + n_outputs * N_LIMBS)
        for k in unroll(0, N_LIMBS):
            assert spent[k] == total[k]
        slice_hash(transfer, 5, statement)
    else:
        assert is_last == 0
        accumulated = Array(4 * DIGEST_LEN)
        tag_chunk(accumulated, TAG_ACC)
        copy_8(root, accumulated + DIGEST_LEN)
        copy_8(all_nullifiers, accumulated + 2 * DIGEST_LEN)
        copy_8(spent, accumulated + 3 * DIGEST_LEN)
        slice_hash(accumulated, 4, statement)
    return


def history_step(n_children, child_statements, statement):
    n_links_buf = Array(1)
    hint_witness("zerc20_n_links", n_links_buf)
    n_links = n_links_buf[0]
    # per link, what is before it: the chain (8 words), the root, the number of events, and the
    # chained nullifiers of a transfer whose last link is to come
    chains = Array((n_links + 1) * 8 * WORD)
    roots = Array((n_links + 1) * DIGEST_LEN)
    counts = Array(n_links + 1)
    pending = Array((n_links + 1) * DIGEST_LEN)
    if n_children == 0:
        # nothing happened yet: the chain is zero and the tree empty
        for i in unroll(0, 8):
            sha256_constant(0, 0, chains + i * WORD)
        empty = Array((TREE_DEPTH + 1) * DIGEST_LEN)
        set_to_8_zeros(empty)
        for level in unroll(0, TREE_DEPTH):
            poseidon16_compress_half(
                empty + level * DIGEST_LEN, empty + level * DIGEST_LEN, empty + (level + 1) * DIGEST_LEN
            )
        copy_8(empty + TREE_DEPTH * DIGEST_LEN, roots)
        counts[0] = 0
        set_to_8_zeros(pending)
    else:
        assert n_children == 1
        previous = Array(6 * DIGEST_LEN)
        tag_chunk(previous, TAG_HIST)
        # chain, root, [number of events, 0 x 7], nullifiers
        hint_witness("zerc20_history", previous + DIGEST_LEN)
        slice_hash(previous, 6, child_statements)
        words_of(previous + DIGEST_LEN, 8, chains)
        copy_8(previous + 3 * DIGEST_LEN, roots)
        counts[0] = previous[4 * DIGEST_LEN]
        copy_8(previous + 5 * DIGEST_LEN, pending)

    tables = sha256_tables()
    for i in range(0, n_links):
        history_link(tables, chains + i * 8 * WORD, roots + i * DIGEST_LEN, counts + i, pending + i * DIGEST_LEN)

    history = Array(6 * DIGEST_LEN)
    tag_chunk(history, TAG_HIST)
    halves_of(chains + n_links * 8 * WORD, 8, history + DIGEST_LEN)
    copy_8(roots + n_links * DIGEST_LEN, history + 3 * DIGEST_LEN)
    history[4 * DIGEST_LEN] = counts[n_links]
    for k in unroll(1, DIGEST_LEN):
        history[4 * DIGEST_LEN + k] = 0
    copy_8(pending + n_links * DIGEST_LEN, history + 5 * DIGEST_LEN)
    slice_hash(history, 6, statement)
    return


def history_link(tables, chain, root, count, pending):
    # Follows one link. Each of the four is what is before it, and gets what is after it next.
    kind_buf = Array(1)
    hint_witness("zerc20_link", kind_buf)
    kind = kind_buf[0]
    if kind == LINK_DEPOSIT:
        deposit = Array(10 * WORD)  # value (2 words), commitment (8)
        hinted_words(deposit, 10)
        sha256_link(tables, chain, LINK_DEPOSIT, deposit, 10, chain + 8 * WORD)
        # between events
        for k in unroll(0, DIGEST_LEN):
            assert pending[k] == 0
        set_to_8_zeros(pending + DIGEST_LEN)
        deposit_tx = Array(3 * DIGEST_LEN)
        tag_chunk(deposit_tx, TAG_DEPOSIT)
        for k in unroll(0, N_LIMBS):
            deposit_tx[DIGEST_LEN + k] = deposit[div_floor(N_LIMBS - 1 - k, 2) * WORD + 32 + (N_LIMBS - 1 - k) % 2]
        for k in unroll(N_LIMBS, DIGEST_LEN):
            deposit_tx[DIGEST_LEN + k] = 0
        elements_of(deposit + 2 * WORD, deposit_tx + 2 * DIGEST_LEN)
        history_event(deposit_tx, root, count)
    elif kind == LINK_NULLIFIER:
        nullifier = Array(8 * WORD)
        hinted_words(nullifier, 8)
        sha256_link(tables, chain, LINK_NULLIFIER, nullifier, 8, chain + 8 * WORD)
        absorb_nullifier(nullifier, pending, pending + DIGEST_LEN)
        copy_8(root, root + DIGEST_LEN)
        count[1] = count[0]
    else:
        assert kind == LINK_SPEND
        spend = Array(16 * WORD)  # the last nullifier, out_root
        hinted_words(spend, 16)
        sha256_link(tables, chain, LINK_SPEND, spend, 16, chain + 8 * WORD)
        spend_tx = Array(3 * DIGEST_LEN)
        tag_chunk(spend_tx, TAG_SPEND)
        absorb_nullifier(spend, pending, spend_tx + DIGEST_LEN)
        set_to_8_zeros(pending + DIGEST_LEN)
        elements_of(spend + 8 * WORD, spend_tx + 2 * DIGEST_LEN)
        history_event(spend_tx, root, count)
    return


def history_event(tx, root, count):
    # the event with this tx_leaf (3 chunks to hash) takes its place in the tree
    event = Array(3 * DIGEST_LEN)
    tag_chunk(event, TAG_LEAF)
    slice_hash(tx, 3, event + DIGEST_LEN)
    copy_8(root, event + 2 * DIGEST_LEN)
    leaf = Array(DIGEST_LEN)
    slice_hash(event, 3, leaf)
    appended = history_append(root, leaf, count[0])
    copy_8(appended, root + DIGEST_LEN)
    count[1] = count[0] + 1
    return


def absorb_nullifier(word_cells, so_far, chained):
    # `so_far`, then the nullifier that these 8 words are
    packed = Array(2 * DIGEST_LEN)
    halves_of(word_cells, 8, packed)
    nullifier = Array(DIGEST_LEN)
    poseidon16_compress_half(packed, packed + DIGEST_LEN, nullifier)
    poseidon16_compress_half(so_far, nullifier, chained)
    return


def hinted_words(word_cells, n: Const):
    # n words of the prover's, 2 bytes at a time
    halves = Array(2 * n)
    hint_witness("zerc20_bytes", halves)
    words_of(halves, n, word_cells)
    return


def words_of(halves, n: Const, word_cells):
    # the words that 2 * n numbers of 2 bytes are (they are checked to be that)
    for t in unroll(0, n):
        sha256_word(halves[2 * t], halves[2 * t + 1], word_cells + t * WORD)
        assert word_cells[t * WORD + 32] == halves[2 * t]
    return


def halves_of(word_cells, n: Const, halves):
    for t in unroll(0, n):
        halves[2 * t] = word_cells[t * WORD + 32]
        halves[2 * t + 1] = word_cells[t * WORD + 33]
    return


def elements_of(word_cells, elements):
    # 8 words as 8 elements, 4 bytes each
    for k in unroll(0, DIGEST_LEN):
        elements[k] = word_cells[k * WORD + 32] * LIMB + word_cells[k * WORD + 33]
    return


def sha256_link(tables, before, kind: Const, data, n_data: Const, after):
    # after = SHA-256(before | kind as 4 bytes | the n_data words at data), each 8 words:
    # 2 blocks, the second ending with the padding and the length in bits
    first = Array(64 * WORD)
    second = Array(64 * WORD)
    for c in unroll(0, 8 * WORD):
        first[c] = before[c]
    sha256_constant(0, kind, first + 8 * WORD)
    for c in unroll(0, 7 * WORD):
        first[9 * WORD + c] = data[c]
    for c in unroll(7 * WORD, n_data * WORD):
        second[c - 7 * WORD] = data[c]
    sha256_constant(32768, 0, second + (n_data - 7) * WORD)
    for t in unroll(n_data - 6, 15):
        sha256_constant(0, 0, second + t * WORD)
    sha256_constant(0, 32 * (9 + n_data), second + 15 * WORD)
    start = Array(8 * WORD)
    sha256_iv(start)
    middle = Array(8 * WORD)
    sha256_compress(tables, start, first, middle)
    sha256_compress(tables, middle, second, after)
    return


def history_append(root, leaf, index):
    # the root once `leaf` takes the place `index`, empty in the tree with `root`
    sides = Array(TREE_DEPTH)
    hint_witness("zerc20_path_sides", sides)
    siblings = Array(TREE_DEPTH * DIGEST_LEN)
    hint_witness("zerc20_path_siblings", siblings)
    place: Mut = 0
    for k in unroll(0, COUNT_BITS):
        place = place + sides[k] * 2**k
    assert place == index
    for k in unroll(COUNT_BITS, TREE_DEPTH):
        assert sides[k] == 0
    before = Array((TREE_DEPTH + 1) * DIGEST_LEN)
    after = Array((TREE_DEPTH + 1) * DIGEST_LEN)
    set_to_8_zeros(before)
    copy_8(leaf, after)
    for level in range(0, TREE_DEPTH):
        sibling = siblings + level * DIGEST_LEN
        node_before = before + level * DIGEST_LEN
        node_after = after + level * DIGEST_LEN
        if sides[level] == 0:
            poseidon16_compress_half(node_before, sibling, node_before + DIGEST_LEN)
            poseidon16_compress_half(node_after, sibling, node_after + DIGEST_LEN)
        else:
            assert sides[level] == 1
            poseidon16_compress_half(sibling, node_before, node_before + DIGEST_LEN)
            poseidon16_compress_half(sibling, node_after, node_after + DIGEST_LEN)
    copy_8(before + TREE_DEPTH * DIGEST_LEN, root)
    return after + TREE_DEPTH * DIGEST_LEN


def exit_step(n_children, child_statements, statement):
    # The first child is the history, or the exit so far with no item left: either states the
    # chain and the root. The digest starts as the chain.
    assert n_children == 2
    first_buf = Array(1)
    hint_witness("zerc20_exit_first", first_buf)
    before = Array(7 * DIGEST_LEN)
    hint_witness("zerc20_exit_before", before + DIGEST_LEN)  # chain, root
    digest: Imm
    if first_buf[0] == 1:
        tag_chunk(before, TAG_HIST)
        hint_witness("zerc20_exit_count", before + 4 * DIGEST_LEN)  # [number of events, 0 x 7]
        set_to_8_zeros(before + 5 * DIGEST_LEN)
        slice_hash(before, 6, child_statements)
        digest = before + DIGEST_LEN
    else:
        assert first_buf[0] == 0
        tag_chunk(before, TAG_EXIT)
        hint_witness("zerc20_exit_digest", before + 4 * DIGEST_LEN)
        set_to_8_zeros(before + 6 * DIGEST_LEN)
        slice_hash(before, 7, child_statements)
        digest = before + 4 * DIGEST_LEN
    root = before + 3 * DIGEST_LEN

    # the other child is a transfer
    transfer = Array(5 * DIGEST_LEN)
    tag_chunk(transfer, TAG_TX)
    hint_witness("zerc20_exit_transfer", transfer + DIGEST_LEN)  # root, nullifiers, out_root, withdrawn
    slice_hash(transfer, 5, child_statements + DIGEST_LEN)
    same_root_buf = Array(1)
    hint_witness("zerc20_exit_same_root", same_root_buf)
    if same_root_buf[0] == 1:
        copy_8(transfer + DIGEST_LEN, root)
    else:
        check_past_root(transfer + DIGEST_LEN, root)

    # it is an event of the history: where
    tx = Array(3 * DIGEST_LEN)
    tag_chunk(tx, TAG_SPEND)
    copy_8(transfer + 2 * DIGEST_LEN, tx + DIGEST_LEN)
    copy_8(transfer + 3 * DIGEST_LEN, tx + 2 * DIGEST_LEN)
    event = Array(3 * DIGEST_LEN)
    tag_chunk(event, TAG_LEAF)
    slice_hash(tx, 3, event + DIGEST_LEN)
    hint_witness("zerc20_root_before", event + 2 * DIGEST_LEN)
    leaf = Array(DIGEST_LEN)
    slice_hash(event, 3, leaf)
    sides = Array(TREE_DEPTH)
    hint_witness("zerc20_path_sides", sides)
    siblings = Array(TREE_DEPTH * DIGEST_LEN)
    hint_witness("zerc20_path_siblings", siblings)
    event_root = merkle_walk(leaf, TREE_DEPTH, sides, siblings)
    copy_8(event_root, root)
    for k in unroll(COUNT_BITS, TREE_DEPTH):
        assert sides[k] == 0

    exit = Array(7 * DIGEST_LEN)
    tag_chunk(exit, TAG_EXIT)
    copy_8(before + DIGEST_LEN, exit + DIGEST_LEN)
    copy_8(before + 2 * DIGEST_LEN, exit + 2 * DIGEST_LEN)
    copy_8(root, exit + 3 * DIGEST_LEN)
    copy_8(digest, exit + 4 * DIGEST_LEN)
    copy_8(digest + DIGEST_LEN, exit + 5 * DIGEST_LEN)
    item = exit + 6 * DIGEST_LEN
    index_high: Mut = 0
    for k in unroll(16, COUNT_BITS):
        index_high = index_high + sides[k] * 2 ** (k - 16)
    index_low: Mut = 0
    for k in unroll(0, 16):
        index_low = index_low + sides[k] * 2**k
    item[0] = index_high
    item[1] = index_low
    for k in unroll(0, N_LIMBS):
        item[2 + k] = transfer[4 * DIGEST_LEN + N_LIMBS - 1 - k]
    item[6] = 1
    item[7] = 0
    slice_hash(exit, 7, statement)
    return


def fold_step(n_children, child_statements, statement):
    # takes the item of an exit into its digest
    assert n_children == 1
    exit = Array(7 * DIGEST_LEN)
    tag_chunk(exit, TAG_EXIT)
    hint_witness("zerc20_fold", exit + DIGEST_LEN)  # chain, root, digest, item
    slice_hash(exit, 7, child_statements)
    item = exit + 6 * DIGEST_LEN
    assert item[6] == 1

    # one block: the digest, the index and the amount as 8 bytes each, the padding, the length
    w = Array(64 * WORD)
    words_of(exit + 4 * DIGEST_LEN, 8, w)
    sha256_constant(0, 0, w + 8 * WORD)
    words_of(item, 3, w + 9 * WORD)
    sha256_constant(32768, 0, w + 12 * WORD)
    sha256_constant(0, 0, w + 13 * WORD)
    sha256_constant(0, 0, w + 14 * WORD)
    sha256_constant(0, 32 * 12, w + 15 * WORD)
    tables = sha256_tables()
    start = Array(8 * WORD)
    sha256_iv(start)
    digest = Array(8 * WORD)
    sha256_compress(tables, start, w, digest)

    last_buf = Array(1)
    hint_witness("zerc20_fold_last", last_buf)
    if last_buf[0] == 1:
        # what the contract compares: 30 bits of each word
        for k in unroll(0, DIGEST_LEN):
            word = digest + k * WORD
            statement[k] = (word[32] - word[0] * 32768 - word[1] * 16384) * LIMB + word[33]
    else:
        assert last_buf[0] == 0
        folded = Array(7 * DIGEST_LEN)
        tag_chunk(folded, TAG_EXIT)
        for c in unroll(DIGEST_LEN, 4 * DIGEST_LEN):
            folded[c] = exit[c]
        halves_of(digest, 8, folded + 4 * DIGEST_LEN)
        set_to_8_zeros(folded + 6 * DIGEST_LEN)
        slice_hash(folded, 7, statement)
    return


def check_past_root(past_root, root):
    # `past_root` was the root before some event of the tree with `root`
    past = Array(3 * DIGEST_LEN)
    tag_chunk(past, TAG_LEAF)
    hint_witness("zerc20_past_event", past + DIGEST_LEN)  # the tx_leaf of that event
    copy_8(past_root, past + 2 * DIGEST_LEN)
    past_leaf = Array(DIGEST_LEN)
    slice_hash(past, 3, past_leaf)
    climbed = merkle_climb(past_leaf, TREE_DEPTH)
    copy_8(climbed, root)
    return


@inline
def tag_chunk(chunk, tag):
    chunk[0] = tag
    for k in unroll(1, DIGEST_LEN):
        chunk[k] = 0
    return


def check_amount(amount):
    # a chunk that is 4 limbs of 16 bits
    for k in unroll(0, N_LIMBS):
        assert amount[k] < LIMB
    for k in unroll(N_LIMBS, DIGEST_LEN):
        amount[k] = 0
    return


def normalize(limbs):
    # The amount, below 2^64, that 4 sums of at most MAX_NOTES + 1 limbs make. Each side of an
    # equation is below 2^30, so it holds over the integers.
    amount = Array(DIGEST_LEN)
    hint_witness("zerc20_amount", amount)
    check_amount(amount)
    carries = Array(N_LIMBS)
    hint_witness("zerc20_carries", carries)
    for k in unroll(0, N_LIMBS):
        assert carries[k] < 16384
    assert limbs[0] == amount[0] + carries[0] * LIMB
    for k in unroll(1, N_LIMBS):
        assert limbs[k] + carries[k - 1] == amount[k] + carries[k] * LIMB
    assert carries[N_LIMBS - 1] == 0
    return amount


def merkle_climb(leaf, depth):
    # the root of the tree of this depth that has `leaf` where the hinted path says
    sides = Array(depth)
    hint_witness("zerc20_path_sides", sides)
    siblings = Array(depth * DIGEST_LEN)
    hint_witness("zerc20_path_siblings", siblings)
    return merkle_walk(leaf, depth, sides, siblings)


def merkle_walk(leaf, depth, sides, siblings):
    # the root of the tree that has `leaf` at the place whose bits are `sides`
    nodes = Array((depth + 1) * DIGEST_LEN)
    copy_8(leaf, nodes)
    for level in range(0, depth):
        node = nodes + level * DIGEST_LEN
        sibling = siblings + level * DIGEST_LEN
        if sides[level] == 0:
            poseidon16_compress_half(node, sibling, node + DIGEST_LEN)
        else:
            assert sides[level] == 1
            poseidon16_compress_half(sibling, node, node + DIGEST_LEN)
    return nodes + depth * DIGEST_LEN
