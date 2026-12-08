from whir import *

# Verifier of the hiding WHIR opening (leanvm/crates/whir/src/zk.rs), for one child dimension.
# The relation carried through the proof is
#     <f, W> + sum_i <xi_i, u_i> = target
# with f the message of the current oracle, W a covector made of eq terms, xi_i the messages of
# the mask codes and u_i covectors known to the verifier.

ZK_WHIR = ZK_WHIR_PLACEHOLDER
ZK_WHIR_MODE = ZK_WHIR_MODE_PLACEHOLDER  # observed right after the capacity
ZK_N_ROUNDS = ZK_N_ROUNDS_PLACEHOLDER
ZK_FOLDS = ZK_FOLDS_PLACEHOLDER  # [_; N_ROUNDS + 1] variables bound by each sumcheck batch
ZK_VARS = ZK_VARS_PLACEHOLDER  # [_; N_ROUNDS + 1] variables of each oracle's message
ZK_FINAL_VARS = ZK_FINAL_VARS_PLACEHOLDER  # variables of the revealed message
ZK_FINAL_LEN = ZK_FINAL_LEN_PLACEHOLDER  # its coefficients, then the last oracle's blinding
ZK_HEIGHTS = ZK_HEIGHTS_PLACEHOLDER  # [_; N_ROUNDS + 1] log height of each oracle
# A leaf of any tree here is a row, then a salt of ZK_SALT elements or more, to a whole chunk:
# hashed, never read.
ZK_SALT = ZK_SALT_PLACEHOLDER
ZK_LEAF_CHUNKS = ZK_LEAF_CHUNKS_PLACEHOLDER  # [_; N_ROUNDS + 1] digests per leaf of each oracle
ZK_QUERIES = ZK_QUERIES_PLACEHOLDER  # [_; N_ROUNDS + 1] rows opened in each oracle = its blinding length
ZK_OODS = ZK_OODS_PLACEHOLDER  # [_; N_ROUNDS] out-of-domain answers of each code switch
ZK_QUERY_GRINDING = ZK_QUERY_GRINDING_PLACEHOLDER  # [_; N_ROUNDS + 1]
ZK_FOLD_GRINDING = ZK_FOLD_GRINDING_PLACEHOLDER  # [_; N_ROUNDS + 1]
ZK_MASK_QUERIES = ZK_MASK_QUERIES_PLACEHOLDER  # spot checks per mask code = its blinding length
# Mask codes, in commitment order: the masks of sumcheck batch 0, then for each code switch
# its own mask followed by the masks of the next batch. Tree 0 holds the first batch, tree
# r + 1 what code switch r commits; one more tree holds a blind per mask.
ZK_MASK_HEIGHT = ZK_MASK_HEIGHT_PLACEHOLDER  # log domain of every mask code
ZK_N_MASKS = ZK_N_MASKS_PLACEHOLDER
ZK_MASK_MAX_LEN = ZK_MASK_MAX_LEN_PLACEHOLDER  # coefficients of the longest mask code word
ZK_BATCH_OFFSETS = ZK_BATCH_OFFSETS_PLACEHOLDER  # [_; N_ROUNDS + 1] index of each batch's first mask
ZK_MASK_TREE_OFFSETS = ZK_MASK_TREE_OFFSETS_PLACEHOLDER  # [_; N_ROUNDS + 1] index of each tree's first mask
ZK_MASK_TREE_WIDTHS = ZK_MASK_TREE_WIDTHS_PLACEHOLDER  # [_; N_ROUNDS + 1]
ZK_SCALES = ZK_SCALES_PLACEHOLDER  # [_; N_ROUNDS + 1] 2^-(variables bound after batch b)
ZK_ELL = 3  # coefficients of a sumcheck mask: the round polynomials have degree 2
ZK_EVAL_BLOCK = 16  # coefficients that zk_eval_on_base sums at once


def zk_whir_open(prev_fs, root, claimed_sum, n_rounds: Const):
    # n_rounds is ZK_N_ROUNDS: a function without a constant parameter is compiled into every
    # program that imports this file, used or not.
    debug_assert(n_rounds == ZK_N_ROUNDS)
    # Returns what whir_open returns: the caller adds its own statement to the weights and
    # checks weights * final_value == end_sum.
    fs: Mut = prev_fs
    target: Mut = claimed_sum
    challenges = Array(ZK_VARS[0] * DIM)
    roots = Array(ZK_N_ROUNDS + 1)
    roots[0] = root
    mask_roots = Array(ZK_N_ROUNDS + 1)
    all_eps = Array(ZK_N_ROUNDS + 1)
    all_gammas = Array(ZK_N_ROUNDS + 1)
    all_ood_points = Array(ZK_N_ROUNDS)
    all_stir_points = Array(ZK_N_ROUNDS)
    all_nu_powers = Array(ZK_N_ROUNDS)

    for b in unroll(0, ZK_N_ROUNDS + 1):
        # Masked sumcheck: the prover proves eps * target + (sum of its committed masks).
        if b == 0:
            fs, first_mask_root = fs_receive_chunks(fs, 1)
            mask_roots[0] = first_mask_root
        fs, mask_sum = fs_receive_ef_inlined(fs, 1)
        fs, eps = fs_sample_ef(fs)
        all_eps[b] = eps
        claim = add_extension_ret(mul_extension_ret(eps, target), mask_sum)
        fs, gammas, target = sumcheck_verify_with_grinding(fs, ZK_FOLDS[b], claim, 2, ZK_FOLD_GRINDING[b])
        all_gammas[b] = gammas
        copy_many_ef(gammas, challenges + (ZK_VARS[0] - ZK_VARS[b]) * DIM, ZK_FOLDS[b])
        if b != ZK_N_ROUNDS:
            old_root = roots[b]
            fs, target, new_root, mask_root, ood_points, stir_points, nu_powers = zk_code_switch(
                fs, target, old_root, gammas, b
            )
            roots[b + 1] = new_root
            mask_roots[b + 1] = mask_root
            all_ood_points[b] = ood_points
            all_stir_points[b] = stir_points
            all_nu_powers[b] = nu_powers

    # Base case: every secret left is revealed as blind + gamma * secret.
    fs, base_roots = fs_receive_chunks(fs, 2)  # the fresh code, then the tree of blinds
    fs, blind_claim = fs_receive_ef_inlined(fs, 1)
    fs, gamma = fs_sample_ef(fs)
    fs, final_message = fs_receive_ef(fs, ZK_FINAL_LEN)
    batch_members = Array(ZK_N_ROUNDS + 1)
    switch_members = Array(ZK_N_ROUNDS)
    for b in unroll(0, ZK_N_ROUNDS + 1):
        members = Array(ZK_FOLDS[b])
        for j in unroll(0, ZK_FOLDS[b]):
            fs, member = fs_receive_ef(fs, ZK_ELL + ZK_MASK_QUERIES)
            members[j] = member
        batch_members[b] = members
        if b != ZK_N_ROUNDS:
            fs, switch_member = fs_receive_ef(fs, ZK_QUERIES[b] + ZK_OODS[b] + ZK_MASK_QUERIES)
            switch_members[b] = switch_member

    # eps_after[b]: product of the eps of the batches after b. Every term and mask that
    # entered the relation before a batch was scaled by that batch.
    eps_after = Array(ZK_N_ROUNDS + 1)
    eps_after[ZK_N_ROUNDS] = ONE_EF_PTR
    for i in unroll(0, ZK_N_ROUNDS):
        later = eps_after[ZK_N_ROUNDS - i]
        later_eps = all_eps[ZK_N_ROUNDS - i]
        eps_after[ZK_N_ROUNDS - 1 - i] = mul_extension_ret(later, later_eps)

    # sum_i <xi_i, u_i> on the revealed masks.
    mask_side: Mut = ZERO_VEC_PTR
    for b in unroll(0, ZK_N_ROUNDS + 1):
        group_sum: Mut = ZERO_VEC_PTR
        gammas = all_gammas[b]
        members = batch_members[b]
        for j in unroll(0, ZK_FOLDS[b]):
            # mask j of the batch is a polynomial in the variable its round bound
            member = members[j]
            gamma_j = gammas + j * DIM
            mask_value = univariate_polynomial_eval(member, gamma_j, ZK_ELL - 1)
            group_sum = add_extension_ret(group_sum, mask_value)
        if b != ZK_N_ROUNDS:
            switch_value = zk_switch_mask_value(
                switch_members[b], all_ood_points[b], all_stir_points[b], all_nu_powers[b], b
            )
            group_sum = add_extension_ret(group_sum, switch_value)
        scale = mul_base_extension_ret(ZK_SCALES[b], eps_after[b])
        mask_side = add_extension_ret(mask_side, mul_extension_ret(scale, group_sum))
    relation = add_extension_ret(blind_claim, mul_extension_ret(gamma, target))
    message_claim = sub_extension_ret(relation, mask_side)

    # The revealed message and blinding are what the last oracle and the fresh code commit to.
    fs = fs_grinding(fs, ZK_QUERY_GRINDING[ZK_N_ROUNDS])
    sampled, fs = fs_sample_queries(fs, ZK_QUERIES[ZK_N_ROUNDS])
    rows = Array(ZK_QUERIES[ZK_N_ROUNDS])
    points = Array(ZK_QUERIES[ZK_N_ROUNDS])
    fresh_rows = Array(ZK_QUERIES[ZK_N_ROUNDS])
    points_again = Array(ZK_QUERIES[ZK_N_ROUNDS])
    decompose_and_verify_merkle_batch_const(
        ZK_QUERIES[ZK_N_ROUNDS], sampled, roots[ZK_N_ROUNDS], ZK_HEIGHTS[ZK_N_ROUNDS],
        ZK_LEAF_CHUNKS[ZK_N_ROUNDS], points, rows
    )
    decompose_and_verify_merkle_batch_const(
        ZK_QUERIES[ZK_N_ROUNDS], sampled, base_roots, ZK_HEIGHTS[ZK_N_ROUNDS], div_ceil(DIM + ZK_SALT, DIGEST_LEN),
        points_again, fresh_rows
    )
    folds = zk_fold_rows(rows, all_gammas[ZK_N_ROUNDS], ZK_N_ROUNDS)
    for i in range(0, ZK_QUERIES[ZK_N_ROUNDS]):
        code = Array(DIM)
        zk_eval_on_base(final_message, points[i], 1, code, ZK_FINAL_LEN)
        copy_ef(add_extension_ret(fresh_rows[i], mul_extension_ret(gamma, folds + i * DIM)), code)

    # The revealed masks are what the mask codes and their blinds commit to.
    fs = zk_mask_spot_checks(
        fs, mask_roots, base_roots + DIGEST_LEN, batch_members, switch_members, gamma, ZK_N_ROUNDS
    )

    # <revealed message, W> reduced to one evaluation of each.
    fs, final_challenges, end_sum = sumcheck_verify(fs, ZK_FINAL_VARS, message_claim, 2)
    copy_many_ef(final_challenges, challenges + (ZK_VARS[0] - ZK_FINAL_VARS) * DIM, ZK_FINAL_VARS)
    final_value = eval_multilinear_coeffs_rev(final_message, final_challenges, ZK_FINAL_VARS)

    # The terms the code switches added to W, at the challenges drawn after each.
    weights: Mut = ZERO_VEC_PTR
    for r in unroll(0, ZK_N_ROUNDS):
        point = challenges + (ZK_VARS[0] - ZK_VARS[r + 1]) * DIM
        ood_points = all_ood_points[r]
        nu_powers = all_nu_powers[r]
        ood_weights = Array(ZK_OODS[r] * DIM)
        for j in unroll(0, ZK_OODS[r]):
            expanded = expand_from_univariate_ext_const(ood_points + j * DIM, ZK_VARS[r + 1])
            poly_eq_ee(expanded, point, ood_weights + j * DIM, ZK_VARS[r + 1])
        ood_sum = Array(DIM)
        dot_product_ee(ood_weights, nu_powers, ood_sum, ZK_OODS[r])
        query_sum = zk_query_weights(all_stir_points[r], nu_powers + ZK_OODS[r] * DIM, point, r)
        round_sum = add_extension_ret(ood_sum, query_sum)
        weights = add_extension_ret(weights, mul_extension_ret(eps_after[r], round_sum))

    # The caller's statement entered before every batch: divide its scale out instead.
    eps_all = mul_extension_ret(eps_after[0], all_eps[0])
    scaled_weights = div_extension_ret(weights, eps_all)
    scaled_end_sum = div_extension_ret(end_sum, eps_all)
    return fs, challenges, scaled_weights, final_value, scaled_end_sum


def zk_parse_commitment(fs, n_chunks: Const):
    new_fs, root = fs_receive_chunks(fs, n_chunks)
    return new_fs, 0, root, ZERO_VEC_PTR, ZERO_VEC_PTR


def zk_code_switch(prev_fs, target, old_root, gammas, r: Const):
    # The folded message moves to a new oracle. Out-of-domain answers and opened rows of the
    # old oracle become new terms of the relation.
    fs: Mut = prev_fs
    fs, new_roots = fs_receive_chunks(fs, 2)  # the next oracle, then this switch's tree of masks
    fs, ood_points = fs_sample_many_ef(fs, ZK_OODS[r])
    fs, ood_evals = fs_receive_ef_inlined(fs, ZK_OODS[r])
    fs = fs_grinding(fs, ZK_QUERY_GRINDING[r])
    sampled, fs = fs_sample_queries(fs, ZK_QUERIES[r])
    rows = Array(ZK_QUERIES[r])
    stir_points = Array(ZK_QUERIES[r])
    decompose_and_verify_merkle_batch_const(
        ZK_QUERIES[r], sampled, old_root, ZK_HEIGHTS[r], ZK_LEAF_CHUNKS[r], stir_points, rows
    )
    folds = zk_fold_rows(rows, gammas, r)
    fs = fs_duplex(fs)
    fs, nu = fs_sample_ef(fs)
    # Coefficient one belongs to the carried claim.
    all_powers = powers_const(nu, ZK_QUERIES[r] + ZK_OODS[r] + 1)
    nu_powers = all_powers + DIM
    ood_sum = Array(DIM)
    dot_product_ee(ood_evals, nu_powers, ood_sum, ZK_OODS[r])
    query_sum = Array(DIM)
    dot_product_ee(folds, nu_powers + ZK_OODS[r] * DIM, query_sum, ZK_QUERIES[r])
    new_target = add_extension_ret(target, add_extension_ret(ood_sum, query_sum))
    return fs, new_target, new_roots, new_roots + DIGEST_LEN, ood_points, stir_points, nu_powers


def zk_fold_rows(rows, gammas, r: Const):
    folds = Array(ZK_QUERIES[r] * DIM)
    poly_eq = compute_eq_mle_extension(gammas, ZK_FOLDS[r])
    for i in range(0, ZK_QUERIES[r]):
        if r == 0:
            dot_product_be(rows[i], poly_eq, folds + i * DIM, 2 ** ZK_FOLDS[r])
        else:
            dot_product_ee(rows[i], poly_eq, folds + i * DIM, 2 ** ZK_FOLDS[r])
    return folds


def zk_eval_on_base(coeffs, alpha, start, dst, n: Const):
    # dst = start * sum_{e < n} coeffs[e] * alpha^e, for base field alpha and start.
    # By blocks of ZK_EVAL_BLOCK coefficients, which takes the powers of alpha below the size
    # of a block only: block b is summed against them, and the sums of the blocks against
    # start * alpha^(b * ZK_EVAL_BLOCK).
    powers = Array(n - saturating_sub(n, ZK_EVAL_BLOCK))
    powers[0] = 1
    for e in unroll(0, n - saturating_sub(n, ZK_EVAL_BLOCK) - 1):
        powers[e + 1] = powers[e] * alpha
    scales = Array(div_ceil(n, ZK_EVAL_BLOCK))
    scales[0] = start
    if ZK_EVAL_BLOCK < n:
        block = powers[ZK_EVAL_BLOCK - 1] * alpha
        for b in unroll(0, div_ceil(n, ZK_EVAL_BLOCK) - 1):
            scales[b + 1] = scales[b] * block
    sums = Array(div_ceil(n, ZK_EVAL_BLOCK) * DIM)
    for b in unroll(0, div_floor(n, ZK_EVAL_BLOCK)):
        dot_product_be(powers, coeffs + b * ZK_EVAL_BLOCK * DIM, sums + b * DIM, ZK_EVAL_BLOCK)
    if n % ZK_EVAL_BLOCK != 0:
        dot_product_be(
            powers,
            coeffs + (n - n % ZK_EVAL_BLOCK) * DIM,
            sums + div_floor(n, ZK_EVAL_BLOCK) * DIM,
            n % ZK_EVAL_BLOCK,
        )
    dot_product_be(scales, sums, dst, div_ceil(n, ZK_EVAL_BLOCK))
    return


def zk_switch_mask_value(member, ood_points, stir_points, nu_powers, r: Const):
    # <mask, covector> of code switch r: sum_i nu^(1+i) * a_i^M * mask(a_i), M the length of
    # the new message. Out-of-domain points reach the oracle's blinding and the pads; opened
    # rows the blinding only.
    ood_values = Array(ZK_OODS[r] * DIM)
    for i in unroll(0, ZK_OODS[r]):
        point = ood_points + i * DIM
        squares = expand_from_univariate_ext_const(point, ZK_VARS[r + 1] + 1)
        value = univariate_polynomial_eval(member, point, ZK_QUERIES[r] + ZK_OODS[r] - 1)
        mul_extension(squares + ZK_VARS[r + 1] * DIM, value, ood_values + i * DIM)
    ood_sum = Array(DIM)
    dot_product_ee(ood_values, nu_powers, ood_sum, ZK_OODS[r])
    query_values = Array(ZK_QUERIES[r] * DIM)
    for i in range(0, ZK_QUERIES[r]):
        squares = expand_from_univariate_base_const(stir_points[i], ZK_VARS[r + 1] + 1)
        zk_eval_on_base(member, stir_points[i], squares[ZK_VARS[r + 1]], query_values + i * DIM, ZK_QUERIES[r])
    query_sum = Array(DIM)
    dot_product_ee(query_values, nu_powers + ZK_OODS[r] * DIM, query_sum, ZK_QUERIES[r])
    return add_extension_ret(ood_sum, query_sum)


def zk_query_weights(stir_points, nu_powers, point, r: Const):
    weights = Array(ZK_QUERIES[r] * DIM)
    for i in range(0, ZK_QUERIES[r]):
        expanded = expand_from_univariate_base_const(stir_points[i], ZK_VARS[r + 1])
        poly_eq_be(expanded, point, weights + i * DIM, ZK_VARS[r + 1])
    res = Array(DIM)
    dot_product_ee(weights, nu_powers, res, ZK_QUERIES[r])
    return res


def zk_add_scaled(acc, vec, scale, n: Const):
    res = Array(n * DIM)
    for e in unroll(0, n):
        add_ee(acc + e * DIM, mul_extension_ret(vec + e * DIM, scale), res + e * DIM)
    return res


def zk_mask_spot_checks(prev_fs, mask_roots, blind_root, batch_members, switch_members, gamma, n_rounds: Const):
    # Every revealed member is blind + gamma * mask, as code words. One random combination of
    # the members is checked on ZK_MASK_QUERIES positions, the same in every tree. A member is
    # the coefficient list of its code word.
    fs: Mut = fs_duplex(prev_fs)
    fs, beta = fs_sample_ef(fs)
    beta_powers = powers_const(beta, ZK_N_MASKS)
    fs = fs_duplex(fs)
    sampled, fs = fs_sample_queries(fs, ZK_MASK_QUERIES)
    carried = Array(n_rounds + 1)
    for g in unroll(0, n_rounds + 1):
        rows = Array(ZK_MASK_QUERIES)
        points = Array(ZK_MASK_QUERIES)
        decompose_and_verify_merkle_batch_const(
            ZK_MASK_QUERIES, sampled, mask_roots[g], ZK_MASK_HEIGHT,
            div_ceil(ZK_MASK_TREE_WIDTHS[g] * DIM + ZK_SALT, DIGEST_LEN), points, rows
        )
        carried[g] = rows
    blind_rows = Array(ZK_MASK_QUERIES)
    positions = Array(ZK_MASK_QUERIES)
    decompose_and_verify_merkle_batch_const(
        ZK_MASK_QUERIES, sampled, blind_root, ZK_MASK_HEIGHT, div_ceil(ZK_N_MASKS * DIM + ZK_SALT, DIGEST_LEN),
        positions, blind_rows
    )

    # The sumcheck masks have one length: combine them once. Mask 0 has coefficient one.
    first_members = batch_members[0]
    short: Mut = first_members[0]
    for b in unroll(0, n_rounds + 1):
        members = batch_members[b]
        for j in unroll(0, ZK_FOLDS[b]):
            if b + j != 0:
                short = zk_add_scaled(
                    short, members[j], beta_powers + (ZK_BATCH_OFFSETS[b] + j) * DIM, ZK_ELL + ZK_MASK_QUERIES
                )

    for i in range(0, ZK_MASK_QUERIES):
        position_powers = Array(ZK_MASK_MAX_LEN)
        position_powers[0] = 1
        for e in unroll(0, ZK_MASK_MAX_LEN - 1):
            position_powers[e + 1] = position_powers[e] * positions[i]
        value: Mut = Array(DIM)
        dot_product_be(position_powers, short, value, ZK_ELL + ZK_MASK_QUERIES)
        for r in unroll(0, n_rounds):
            switch_value = Array(DIM)
            dot_product_be(
                position_powers, switch_members[r], switch_value, ZK_QUERIES[r] + ZK_OODS[r] + ZK_MASK_QUERIES
            )
            scaled = mul_extension_ret(switch_value, beta_powers + (ZK_BATCH_OFFSETS[r + 1] - 1) * DIM)
            value = add_extension_ret(value, scaled)
        masks_sum: Mut = ZERO_VEC_PTR
        for g in unroll(0, n_rounds + 1):
            rows = carried[g]
            part = Array(DIM)
            dot_product_ee(rows[i], beta_powers + ZK_MASK_TREE_OFFSETS[g] * DIM, part, ZK_MASK_TREE_WIDTHS[g])
            masks_sum = add_extension_ret(masks_sum, part)
        blinds_sum = Array(DIM)
        dot_product_ee(blind_rows[i], beta_powers, blinds_sum, ZK_N_MASKS)
        copy_ef(add_extension_ret(blinds_sum, mul_extension_ret(gamma, masks_sum)), value)
    return fs
