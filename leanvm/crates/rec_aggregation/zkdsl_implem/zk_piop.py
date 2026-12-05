from recursion import *

# Verifier of a masked execution proof (`zk_piop`: leanvm/crates/sub_protocols/src/zk_pads.rs and
# the masked branch of lean_prover's verify_execution), for one child shape.
#
# The prover hides what it sends behind pads, random values it committed to with its witness. The
# native verifier computes with forms, `constant - <pads, coefficients>`. Here a form is two
# extension elements, named x_c and x_n: its constant, and its coefficients applied to the
# *weights* of the pads, what each pad contributes to the opened covector at the opening's point.
# For the statement values s_i and the relations r_j (forms that must vanish), the opening proves
#     sum_i alpha^i s_i - alpha^N sum_j eta^j r_j
# on both parts at once: the constants are its claimed sum, the weights enter its covector.
# The weights depend on the opening's point, which is drawn last: they come as a hint and are
# checked once the point is known.

ZK_PIOP_MODE = ZK_PIOP_MODE_PLACEHOLDER  # observed after ZK_WHIR_MODE
ZK_PAD_VARS = 3  # a pad is the multilinear extension of 2^3 cells
ZK_PAD_LOG_SLOTS = ZK_PAD_LOG_SLOTS_PLACEHOLDER  # the last 2^this * 2^ZK_PAD_VARS cells of the stacked polynomial hold the pads
# Pads are spent in order: by the GKR, by the values LogUp sends, by the AIR sumcheck.
ZK_PAD_SEALS = ZK_PAD_SEALS_PLACEHOLDER  # the first pad of a LogUp value
ZK_PAD_AIR = ZK_PAD_AIR_PLACEHOLDER  # the first pad of the AIR sumcheck
ZK_N_PADS = ZK_N_PADS_PLACEHOLDER
ZK_PAD_ROW_VARS = 5  # the weights are checked in rows of 2^5
ZK_PAD_ROWS = next_multiple_of(ZK_N_PADS, 2**ZK_PAD_ROW_VARS) / 2**ZK_PAD_ROW_VARS
# Relations, in order: per GKR layer its sumcheck's sum and its last check, the top layer, the
# two claims LogUp reduces to, the AIR sumcheck's sum and its last check.
ZK_N_RELATIONS = ZK_N_RELATIONS_PLACEHOLDER
ZK_AIR_EVALS = ZK_AIR_EVALS_PLACEHOLDER  # column evaluations the AIR sumcheck ends on, all tables
ZK_AIR_EVAL_OFFSETS = ZK_AIR_EVAL_OFFSETS_PLACEHOLDER  # [_; N_TABLES] index of each table's first


def zk_recursion(inner_public_memory, initial_fiat_shamir_cap, n_pads: Const):
    # recursion(), for a masked proof of the child shape this program is compiled for.
    # n_pads is ZK_N_PADS: a function without a constant parameter is compiled into every
    # program that imports this file, used or not.
    debug_assert(n_pads == ZK_N_PADS)
    debug_assert(FIXED_CHILD_SHAPE == 1)
    debug_assert(ZK_WHIR == 1)
    proof_transcript_size_buf = Array(1)
    hint_witness("proof_transcript_size", proof_transcript_size_buf)
    proof_transcript = Array(proof_transcript_size_buf[0])
    hint_witness("proof_transcript", proof_transcript)
    fs: Mut = fs_new(proof_transcript, initial_fiat_shamir_cap)
    zk_whir_mode = Array(DIGEST_LEN)
    zk_piop_mode = Array(DIGEST_LEN)
    for i in unroll(0, DIGEST_LEN):
        zk_whir_mode[i] = ZK_WHIR_MODE[i]
        zk_piop_mode[i] = ZK_PIOP_MODE[i]
    fs = fs_observe_chunks(fs, zk_whir_mode, 1)
    fs = fs_observe_chunks(fs, zk_piop_mode, 1)

    fs = fs_observe(fs, inner_public_memory, PUB_INPUT_SIZE)  # observe public input (the data digest)

    # table dims
    debug_assert(N_TABLES + 1 < DIGEST_LEN)
    fs, dims = fs_receive_chunks(fs, 1)
    for i in unroll(N_TABLES + 2, 8):
        assert dims[i] == 0
    assert dims[0] == FIXED_WHIR_LOG_INV_RATE
    assert dims[1] == FIXED_LOG_MEMORY
    for i in unroll(0, N_TABLES):
        assert dims[i + 2] == FIXED_TABLE_LOG_HEIGHTS[i]
    log_memory = FIXED_LOG_MEMORY
    log_max_table_height = FIXED_LOG_MAX_TABLE_HEIGHT
    log_n_cycles = FIXED_LOG_N_CYCLES
    log_bytecode_padded = FIXED_LOG_BYTECODE_PADDED
    stacked_n_vars = FIXED_STACKED_N_VARS
    n_vars_logup_gkr = FIXED_LOGUP_GKR_N_VARS

    # The hiding commitment: a root.
    fs, whir_base_root = fs_receive_chunks(fs, 1)

    # Pad j is the multilinear extension, at pad_zeta, of 8 committed cells.
    fs, pad_zeta = fs_sample_many_ef(fs, ZK_PAD_VARS)
    fs = fs_duplex(fs)
    pads = Array(ZK_PAD_ROWS * 2**ZK_PAD_ROW_VARS * DIM)
    hint_witness("zk_pad_weights", pads)
    relations_c = Array(ZK_N_RELATIONS * DIM)
    relations_n = Array(ZK_N_RELATIONS * DIM)

    fs, logup_gamma = fs_sample_ef(fs)

    fs = fs_duplex(fs)
    fs, logup_beta = fs_sample_many_ef(fs, log2_ceil(MAX_BUS_WIDTH))

    logup_beta_eq_poly = compute_eq_mle_extension(logup_beta, log2_ceil(MAX_BUS_WIDTH))

    # LOGUP

    fs, point_gkr, numerators_c, numerators_n, denominators_c, denominators_n = zk_gkr_quotient(
        fs, pads, relations_c, relations_n, FIXED_LOGUP_GKR_N_VARS
    )

    memory_and_acc_prefix = multilinear_location_prefix(0, n_vars_logup_gkr - log_memory, point_gkr)

    # Each value LogUp sends comes with a pad added: its form is (the value sent, the pad's weight).
    seal: Mut = ZK_PAD_SEALS
    fs, value_acc = fs_receive_ef_inlined(fs, 1)
    value_acc_n = pads + seal * DIM
    seal += 1
    fs, value_memory = fs_receive_ef_inlined(fs, 1)
    value_memory_n = pads + seal * DIM
    seal += 1

    retrieved_numerators_c: Mut = opposite_extension_ret(mul_extension_ret(memory_and_acc_prefix, value_acc))
    retrieved_numerators_n: Mut = opposite_extension_ret(mul_extension_ret(memory_and_acc_prefix, value_acc_n))

    value_index = mle_of_01234567_etc(point_gkr + (n_vars_logup_gkr - log_memory) * DIM, log_memory)
    fingerprint_memory = fingerprint_2(LOGUP_MEMORY_DOMAINSEP, value_index, value_memory, logup_beta_eq_poly)
    retrieved_denominators_c: Mut = mul_extension_ret(
        memory_and_acc_prefix, sub_extension_ret(logup_gamma, fingerprint_memory)
    )
    # the fingerprint weighs the memory value by logup_beta_eq_poly[1]
    retrieved_denominators_n: Mut = opposite_extension_ret(
        mul_extension_ret(memory_and_acc_prefix, mul_extension_ret(value_memory_n, logup_beta_eq_poly + DIM))
    )

    bytecode_section_offset = two_exp(log_memory)

    bytecode_and_acc_point = point_gkr + (n_vars_logup_gkr - LOG_GUEST_BYTECODE_LEN) * DIM
    bytecode_multilinear_location_prefix = multilinear_location_prefix(
        bytecode_section_offset / 2**LOG_GUEST_BYTECODE_LEN, n_vars_logup_gkr - LOG_GUEST_BYTECODE_LEN, point_gkr
    )
    bytecode_padded_multilinear_location_prefix = multilinear_location_prefix(
        bytecode_section_offset / two_exp(log_bytecode_padded), n_vars_logup_gkr - log_bytecode_padded, point_gkr
    )
    # Build padded claim data: [point | value | zero padding]
    bytecode_claim = Array(BYTECODE_CLAIM_SIZE_PADDED)
    copy_many_ef(bytecode_and_acc_point, bytecode_claim, LOG_GUEST_BYTECODE_LEN)
    copy_many_ef(
        logup_beta + (log2_ceil(MAX_BUS_WIDTH) - log2_ceil(N_INSTRUCTION_COLUMNS)) * DIM,
        bytecode_claim + LOG_GUEST_BYTECODE_LEN * DIM,
        log2_ceil(N_INSTRUCTION_COLUMNS),
    )
    hint_witness("bytecode_value_hint", bytecode_claim + BYTECODE_POINT_N_VARS * DIM)
    for k in unroll(BYTECODE_CLAIM_SIZE, BYTECODE_CLAIM_SIZE_PADDED):
        bytecode_claim[k] = 0
    bytecode_value = bytecode_claim + BYTECODE_POINT_N_VARS * DIM
    bytecode_value_corrected: Mut = bytecode_value
    for i in unroll(0, log2_ceil(MAX_BUS_WIDTH) - log2_ceil(N_INSTRUCTION_COLUMNS)):
        bytecode_value_corrected = mul_extension_ret(
            bytecode_value_corrected, one_minus_self_extension_ret(logup_beta + i * DIM)
        )

    fs, value_bytecode_acc = fs_receive_ef_inlined(fs, 1)
    value_bytecode_acc_n = pads + seal * DIM
    seal += 1
    retrieved_numerators_c = sub_extension_ret(
        retrieved_numerators_c, mul_extension_ret(bytecode_multilinear_location_prefix, value_bytecode_acc)
    )
    retrieved_numerators_n = sub_extension_ret(
        retrieved_numerators_n, mul_extension_ret(bytecode_multilinear_location_prefix, value_bytecode_acc_n)
    )

    bytecode_index_value = mle_of_01234567_etc(bytecode_and_acc_point, LOG_GUEST_BYTECODE_LEN)
    retrieved_denominators_c = add_extension_ret(
        retrieved_denominators_c,
        mul_extension_ret(
            bytecode_multilinear_location_prefix,
            sub_extension_ret(
                logup_gamma,
                add_extension_ret(
                    bytecode_value_corrected,
                    add_extension_ret(
                        mul_extension_ret(bytecode_index_value, logup_beta_eq_poly + N_INSTRUCTION_COLUMNS * DIM),
                        mul_base_extension_ret(
                            LOGUP_BYTECODE_DOMAINSEP, logup_beta_eq_poly + (2 ** log2_ceil(MAX_BUS_WIDTH) - 1) * DIM
                        ),
                    ),
                ),
            ),
        ),
    )
    retrieved_denominators_c = add_extension_ret(
        retrieved_denominators_c,
        mul_extension_ret(
            bytecode_padded_multilinear_location_prefix,
            mle_of_zeros_then_ones_pow2(
                point_gkr + (n_vars_logup_gkr - log_bytecode_padded) * DIM,
                LOG_GUEST_BYTECODE_LEN,
                log_bytecode_padded,
            ),
        ),
    )

    # Per-table data (indexed by table_index): pointers to the values sent and to their pads' weights.
    bus_numerators_c = Array(N_TABLES)
    bus_numerators_n = Array(N_TABLES)
    bus_denominators_c = Array(N_TABLES)
    bus_denominators_n = Array(N_TABLES)
    pcs_inner_points = Array(N_TABLES)
    pcs_vals_logup = Array(N_TABLES * MAX_NUM_COLS_AIR)
    pcs_pads_logup = Array(N_TABLES * MAX_NUM_COLS_AIR)

    for table_index in unroll(0, N_TABLES):
        log_n_rows = FIXED_TABLE_LOG_HEIGHTS[table_index]
        n_rows = FIXED_TABLE_HEIGHTS[table_index]
        offset: Mut = FIXED_GKR_TABLE_BASE_OFFSETS[table_index]

        inner_point = point_gkr + (n_vars_logup_gkr - log_n_rows) * DIM
        pcs_inner_points[table_index] = inner_point

        # Bus (data flow between tables — Multiplicity::Column)
        prefix = multilinear_location_prefix(offset / n_rows, n_vars_logup_gkr - log_n_rows, point_gkr)

        fs, eval_on_selector = fs_receive_ef_inlined(fs, 1)
        eval_on_selector_n = pads + seal * DIM
        seal += 1
        retrieved_numerators_c = add_extension_ret(retrieved_numerators_c, mul_extension_ret(prefix, eval_on_selector))
        retrieved_numerators_n = add_extension_ret(
            retrieved_numerators_n, mul_extension_ret(prefix, eval_on_selector_n)
        )

        fs, eval_on_data = fs_receive_ef_inlined(fs, 1)
        eval_on_data_n = pads + seal * DIM
        seal += 1
        retrieved_denominators_c = add_extension_ret(retrieved_denominators_c, mul_extension_ret(prefix, eval_on_data))
        retrieved_denominators_n = add_extension_ret(
            retrieved_denominators_n, mul_extension_ret(prefix, eval_on_data_n)
        )

        bus_numerators_c[table_index] = eval_on_selector
        bus_numerators_n[table_index] = eval_on_selector_n
        bus_denominators_c[table_index] = eval_on_data
        bus_denominators_n[table_index] = eval_on_data_n

        offset += n_rows

        # Multiplicity::One buses (bytecode lookup + memory lookups).
        for one_bus_idx in unroll(0, len(ONE_BUSES_DOMSEPS[table_index])):
            domsep = ONE_BUSES_DOMSEPS[table_index][one_bus_idx]
            n_new = len(ONE_BUSES_NEW_COLS[table_index][one_bus_idx])
            n_data = len(ONE_BUSES_DATA_COLS[table_index][one_bus_idx])

            for i in unroll(0, n_new):
                new_col = ONE_BUSES_NEW_COLS[table_index][one_bus_idx][i]
                fs, new_eval = fs_receive_ef_inlined(fs, 1)
                pcs_vals_logup[table_index * MAX_NUM_COLS_AIR + new_col] = new_eval
                pcs_pads_logup[table_index * MAX_NUM_COLS_AIR + new_col] = pads + seal * DIM
                seal += 1

            data_evals = Array(n_data * DIM)
            data_pads = Array(n_data * DIM)
            for i in unroll(0, n_data):
                data_col = ONE_BUSES_DATA_COLS[table_index][one_bus_idx][i]
                data_ofs = ONE_BUSES_DATA_OFFSETS[table_index][one_bus_idx][i]
                src = pcs_vals_logup[table_index * MAX_NUM_COLS_AIR + data_col]
                if data_ofs == 0:
                    copy_ef(src, data_evals + i * DIM)
                if data_ofs != 0:
                    copy_ef(add_base_extension_ret(data_ofs, src), data_evals + i * DIM)
                copy_ef(pcs_pads_logup[table_index * MAX_NUM_COLS_AIR + data_col], data_pads + i * DIM)

            pref = multilinear_location_prefix(offset / n_rows, n_vars_logup_gkr - log_n_rows, point_gkr)
            retrieved_numerators_c = add_extension_ret(retrieved_numerators_c, pref)
            fingerp = fingerprint_n(domsep, data_evals, n_data, logup_beta_eq_poly)
            retrieved_denominators_c = add_extension_ret(
                retrieved_denominators_c,
                mul_extension_ret(pref, sub_extension_ret(logup_gamma, fingerp)),
            )
            retrieved_denominators_n = sub_extension_ret(
                retrieved_denominators_n,
                mul_extension_ret(pref, dot_product_ee_ret(data_pads, logup_beta_eq_poly, n_data)),
            )
            offset += n_rows

    # Final logup adjustment (padding)
    retrieved_denominators_c = add_extension_ret(
        retrieved_denominators_c,
        mle_of_zeros_then_ones(point_gkr, FIXED_GKR_ACTIVE_LEN, n_vars_logup_gkr),
    )

    # The two claims the GKR ended on are what the values sent make them.
    sub_extension(retrieved_numerators_c, numerators_c, relations_c + (ZK_N_RELATIONS - 4) * DIM)
    sub_extension(retrieved_numerators_n, numerators_n, relations_n + (ZK_N_RELATIONS - 4) * DIM)
    sub_extension(retrieved_denominators_c, denominators_c, relations_c + (ZK_N_RELATIONS - 3) * DIM)
    sub_extension(retrieved_denominators_n, denominators_n, relations_n + (ZK_N_RELATIONS - 3) * DIM)

    memory_and_acc_point = point_gkr + (n_vars_logup_gkr - log_memory) * DIM

    # END OF LOGUP

    # VERIFY BUS AND AIR — back-loaded batched sumcheck

    fs, air_alpha = fs_sample_ef(fs)
    air_alpha_powers = powers_const(air_alpha, TOTAL_NUM_AIR_CONSTRAINTS)

    initial_sum_c: Mut = ZERO_VEC_PTR
    initial_sum_n: Mut = ZERO_VEC_PTR
    for table_index in unroll(0, N_TABLES):
        alpha_offset = AIR_ALPHA_OFFSETS[table_index]
        signed_numerator_c: Mut = bus_numerators_c[table_index]
        signed_numerator_n: Mut = bus_numerators_n[table_index]
        if table_index != EXECUTION_TABLE_INDEX:
            signed_numerator_c = opposite_extension_ret(signed_numerator_c)
            signed_numerator_n = opposite_extension_ret(signed_numerator_n)
        bus_final_c: Mut = mul_extension_ret(air_alpha_powers + alpha_offset * DIM, signed_numerator_c)
        bus_final_c = add_extension_ret(
            bus_final_c,
            mul_extension_ret(
                air_alpha_powers + (alpha_offset + 1) * DIM,
                sub_extension_ret(logup_gamma, bus_denominators_c[table_index]),
            ),
        )
        initial_sum_c = add_extension_ret(initial_sum_c, bus_final_c)
        bus_final_n: Mut = mul_extension_ret(air_alpha_powers + alpha_offset * DIM, signed_numerator_n)
        bus_final_n = sub_extension_ret(
            bus_final_n,
            mul_extension_ret(air_alpha_powers + (alpha_offset + 1) * DIM, bus_denominators_n[table_index]),
        )
        initial_sum_n = add_extension_ret(initial_sum_n, bus_final_n)

    n_max = log_max_table_height
    # Batched AIR sumcheck:
    all_challenges = Array(n_max * DIM)
    fs, air_summand_c, air_summand_n = zk_sumcheck(
        fs,
        n_max,
        initial_sum_c,
        initial_sum_n,
        2 ** (FIXED_LOG_MAX_TABLE_HEIGHT - 1),
        pads + ZK_PAD_AIR * DIM,
        all_challenges,
        relations_c + (ZK_N_RELATIONS - 2) * DIM,
        relations_n + (ZK_N_RELATIONS - 2) * DIM,
        MAX_AIR_FULL_DEGREE,
    )

    # The column evaluations v it ends on, on a line: the prover commits to a direction m (pads)
    # and to the coefficients of t -> (the summand at v + t m) (sent, each plus a pad), then
    # sends v + t m.
    air_line = ZK_PAD_AIR + FIXED_LOG_MAX_TABLE_HEIGHT * (MAX_AIR_FULL_DEGREE + 1)
    fs, air_line_coeffs = fs_receive_ef_inlined(fs, MAX_AIR_FULL_DEGREE - 1)
    fs, air_t = fs_sample_ef(fs)
    fs, air_evals = fs_receive_ef_inlined(fs, ZK_AIR_EVALS)

    check_sum: Mut = ZERO_VEC_PTR
    for table_index in unroll(0, N_TABLES):
        log_n_rows = FIXED_TABLE_LOG_HEIGHTS[table_index]
        alpha_offset = AIR_ALPHA_OFFSETS[table_index]
        inner_evals = air_evals + ZK_AIR_EVAL_OFFSETS[table_index] * DIM

        air_constraints_eval = evaluate_air_constraints(
            table_index, inner_evals, air_alpha_powers + alpha_offset * DIM, logup_beta_eq_poly
        )

        bus_point = pcs_inner_points[table_index]
        eq_val = poly_eq_extension_dynamic_ret(bus_point, all_challenges, log_n_rows)

        k_t = product_first_n(all_challenges + log_n_rows * DIM, n_max - log_n_rows)

        contribution = mul_extension_ret(k_t, mul_extension_ret(eq_val, air_constraints_eval))
        check_sum = add_extension_ret(check_sum, contribution)

    # The summand at v is its value on the line at t, less the coefficients' share.
    air_t_powers = powers_const(air_t, MAX_AIR_FULL_DEGREE)
    air_image_c = sub_extension_ret(
        check_sum, dot_product_ee_ret(air_line_coeffs, air_t_powers + DIM, MAX_AIR_FULL_DEGREE - 1)
    )
    minus_air_image_n = dot_product_ee_ret(
        pads + (air_line + ZK_AIR_EVALS) * DIM, air_t_powers + DIM, MAX_AIR_FULL_DEGREE - 1
    )
    sub_extension(air_summand_c, air_image_c, relations_c + (ZK_N_RELATIONS - 1) * DIM)
    add_ee(air_summand_n, minus_air_image_n, relations_n + (ZK_N_RELATIONS - 1) * DIM)

    fs, public_memory_random_point = fs_sample_many_ef(fs, INNER_PUBLIC_MEMORY_LOG_SIZE)
    poly_eq_public_mem = compute_eq_mle_extension(public_memory_random_point, INNER_PUBLIC_MEMORY_LOG_SIZE)
    public_memory_eval = Array(DIM)
    dot_product_be(inner_public_memory, poly_eq_public_mem, public_memory_eval, 2**INNER_PUBLIC_MEMORY_LOG_SIZE)

    # One claim for all the relations.
    fs = fs_duplex(fs)
    fs, eta = fs_sample_ef(fs)
    eta_powers = powers_const(eta, ZK_N_RELATIONS)
    relation_c = dot_product_ee_ret(relations_c, eta_powers, ZK_N_RELATIONS)
    relation_n = dot_product_ee_ret(relations_n, eta_powers, ZK_N_RELATIONS)

    # WHIR BASE
    fs = fs_duplex(fs)
    fs, combination_randomness_gen = fs_sample_ef(fs)
    # one power more than the statement has values: the last batches the relations
    combination_randomness_powers = powers_const(
        combination_randomness_gen, 2 ** log2_ceil(TOTAL_WHIR_STATEMENTS + 1)
    )
    whir_sum: Mut = ZERO_VEC_PTR
    whir_pads: Mut = ZERO_VEC_PTR
    curr_randomness: Mut = combination_randomness_powers

    whir_sum = add_extension_ret(mul_extension_ret(value_memory, curr_randomness), whir_sum)
    whir_pads = add_extension_ret(mul_extension_ret(value_memory_n, curr_randomness), whir_pads)
    curr_randomness += DIM
    whir_sum = add_extension_ret(mul_extension_ret(value_acc, curr_randomness), whir_sum)
    whir_pads = add_extension_ret(mul_extension_ret(value_acc_n, curr_randomness), whir_pads)
    curr_randomness += DIM
    whir_sum = add_extension_ret(mul_extension_ret(public_memory_eval, curr_randomness), whir_sum)
    curr_randomness += DIM
    whir_sum = add_extension_ret(mul_extension_ret(value_bytecode_acc, curr_randomness), whir_sum)
    whir_pads = add_extension_ret(mul_extension_ret(value_bytecode_acc_n, curr_randomness), whir_pads)
    curr_randomness += DIM

    for table_index in unroll(0, N_TABLES):
        if table_index == EXECUTION_TABLE_INDEX:
            whir_sum = add_extension_ret(mul_extension_ret(embed_in_ef(STARTING_PC), curr_randomness), whir_sum)
            curr_randomness += DIM
            whir_sum = add_extension_ret(mul_extension_ret(embed_in_ef(ENDING_PC), curr_randomness), whir_sum)
            curr_randomness += DIM

        # LOGUP
        for k in unroll(0, len(ONE_BUSES_ALL_COLS[table_index])):
            col = ONE_BUSES_ALL_COLS[table_index][k]
            whir_sum = add_extension_ret(
                mul_extension_ret(pcs_vals_logup[table_index * MAX_NUM_COLS_AIR + col], curr_randomness),
                whir_sum,
            )
            whir_pads = add_extension_ret(
                mul_extension_ret(pcs_pads_logup[table_index * MAX_NUM_COLS_AIR + col], curr_randomness),
                whir_pads,
            )
            curr_randomness += DIM

        # AIR: the shifted columns, then the columns. Each value is the evaluation on the line,
        # v + t m, and stands for v: its pad is m, scaled by t.
        n_flat_columns = N_AIR_COLUMNS[table_index]
        n_shift_columns = N_AIR_SHIFT_COLUMNS[table_index]
        table_evals = air_evals + ZK_AIR_EVAL_OFFSETS[table_index] * DIM
        table_pads = pads + (air_line + ZK_AIR_EVAL_OFFSETS[table_index]) * DIM
        air_pads: Mut = ZERO_VEC_PTR
        if n_shift_columns != 0:
            whir_sum = add_extension_ret(
                whir_sum, dot_product_ee_ret(table_evals + n_flat_columns * DIM, curr_randomness, n_shift_columns)
            )
            air_pads = dot_product_ee_ret(table_pads + n_flat_columns * DIM, curr_randomness, n_shift_columns)
            curr_randomness += n_shift_columns * DIM
        whir_sum = add_extension_ret(whir_sum, dot_product_ee_ret(table_evals, curr_randomness, n_flat_columns))
        air_pads = add_extension_ret(air_pads, dot_product_ee_ret(table_pads, curr_randomness, n_flat_columns))
        curr_randomness += n_flat_columns * DIM
        whir_pads = add_extension_ret(whir_pads, mul_extension_ret(air_t, air_pads))

    # curr_randomness is now the power past the statement's
    whir_sum = sub_extension_ret(whir_sum, mul_extension_ret(curr_randomness, relation_c))
    whir_pads = sub_extension_ret(whir_pads, mul_extension_ret(curr_randomness, relation_n))

    folding_randomness_global: Imm
    opening_weights: Imm
    final_value: Imm
    end_sum: Imm
    fs, folding_randomness_global, opening_weights, final_value, end_sum = zk_whir_open(
        fs, whir_base_root, whir_sum, ZK_N_ROUNDS
    )
    zk_check_pad_weights(pads, pad_zeta, folding_randomness_global, n_pads)
    eval_weights: Mut = add_extension_ret(opening_weights, whir_pads)

    curr_randomness = combination_randomness_powers

    eq_memory_and_acc_point = poly_eq_extension_dynamic_ret(
        folding_randomness_global + (stacked_n_vars - log_memory) * DIM,
        memory_and_acc_point,
        log_memory,
    )
    prefix_memory = multilinear_location_prefix(0, stacked_n_vars - log_memory, folding_randomness_global)
    eval_weights = add_extension_ret(
        eval_weights,
        mul_extension_ret(mul_extension_ret(curr_randomness, prefix_memory), eq_memory_and_acc_point),
    )
    curr_randomness += DIM

    prefix_acc_memory = multilinear_location_prefix(1, stacked_n_vars - log_memory, folding_randomness_global)
    eval_weights = add_extension_ret(
        eval_weights,
        mul_extension_ret(mul_extension_ret(curr_randomness, prefix_acc_memory), eq_memory_and_acc_point),
    )
    curr_randomness += DIM

    eq_pub_mem = Array(DIM)
    poly_eq_ee(
        folding_randomness_global + (stacked_n_vars - INNER_PUBLIC_MEMORY_LOG_SIZE) * DIM,
        public_memory_random_point,
        eq_pub_mem,
        INNER_PUBLIC_MEMORY_LOG_SIZE,
    )
    prefix_pub_mem = multilinear_location_prefix(
        0, stacked_n_vars - INNER_PUBLIC_MEMORY_LOG_SIZE, folding_randomness_global
    )
    eval_weights = add_extension_ret(
        eval_weights,
        mul_extension_ret(mul_extension_ret(curr_randomness, prefix_pub_mem), eq_pub_mem),
    )
    curr_randomness += DIM

    bytecode_acc_layout_offset = two_exp(log_memory) * 2  # memory + acc_memory

    eq_bytecode_acc = Array(DIM)
    poly_eq_ee(
        folding_randomness_global + (stacked_n_vars - LOG_GUEST_BYTECODE_LEN) * DIM,
        bytecode_and_acc_point,
        eq_bytecode_acc,
        LOG_GUEST_BYTECODE_LEN,
    )
    prefix_bytecode_acc = multilinear_location_prefix(
        bytecode_acc_layout_offset / 2**LOG_GUEST_BYTECODE_LEN,
        stacked_n_vars - LOG_GUEST_BYTECODE_LEN,
        folding_randomness_global,
    )
    eval_weights = add_extension_ret(
        eval_weights,
        mul_extension_ret(mul_extension_ret(curr_randomness, prefix_bytecode_acc), eq_bytecode_acc),
    )
    curr_randomness += DIM

    for table_index in unroll(0, N_TABLES):
        log_n_rows = FIXED_TABLE_LOG_HEIGHTS[table_index]
        n_rows = FIXED_TABLE_HEIGHTS[table_index]
        table_offset = FIXED_STACKED_TABLE_BASE_OFFSETS[table_index]
        total_num_cols = NUM_COLS_AIR[table_index]

        if table_index == EXECUTION_TABLE_INDEX:
            prefix_pc_start = multilinear_location_prefix(
                table_offset + EXEC_COL_PC * two_exp(log_n_cycles),
                stacked_n_vars,
                folding_randomness_global,
            )
            eval_weights = add_extension_ret(eval_weights, mul_extension_ret(curr_randomness, prefix_pc_start))
            curr_randomness += DIM

            prefix_pc_end = multilinear_location_prefix(
                table_offset + (EXEC_COL_PC + 1) * two_exp(log_n_cycles) - 1,
                stacked_n_vars,
                folding_randomness_global,
            )
            eval_weights = add_extension_ret(eval_weights, mul_extension_ret(curr_randomness, prefix_pc_end))
            curr_randomness += DIM

        column_prefixes = compute_column_prefixes(
            table_offset / n_rows,
            stacked_n_vars - log_n_rows,
            folding_randomness_global,
            total_num_cols,
        )
        inner_folding = folding_randomness_global + (stacked_n_vars - log_n_rows) * DIM
        n_shift_columns = N_AIR_SHIFT_COLUMNS[table_index]

        # LOGUP
        eq_factor_logup = poly_eq_extension_dynamic_ret(pcs_inner_points[table_index], inner_folding, log_n_rows)
        logup_acc: Mut = ZERO_VEC_PTR
        for k in unroll(0, len(ONE_BUSES_ALL_COLS[table_index])):
            col = ONE_BUSES_ALL_COLS[table_index][k]
            prefix = column_prefixes + col * DIM
            logup_acc = add_extension_ret(logup_acc, mul_extension_ret(curr_randomness, prefix))
            curr_randomness += DIM
        eval_weights = add_extension_ret(eval_weights, mul_extension_ret(logup_acc, eq_factor_logup))

        # AIR
        if n_shift_columns != 0:
            next_factor = next_mle(all_challenges, inner_folding, log_n_rows)
            shift_sum = dot_product_ee_ret(curr_randomness, column_prefixes, n_shift_columns)
            eval_weights = add_extension_ret(eval_weights, mul_extension_ret(shift_sum, next_factor))
            curr_randomness += n_shift_columns * DIM
        eq_factor_air = poly_eq_extension_dynamic_ret(all_challenges, inner_folding, log_n_rows)
        air_sum = dot_product_ee_ret(curr_randomness, column_prefixes, N_AIR_COLUMNS[table_index])
        eval_weights = add_extension_ret(eval_weights, mul_extension_ret(air_sum, eq_factor_air))
        curr_randomness += N_AIR_COLUMNS[table_index] * DIM

    copy_ef(mul_extension_ret(eval_weights, final_value), end_sum)

    return bytecode_claim


def zk_gkr_quotient(prev_fs, pads, relations_c, relations_n, n_vars: Const):
    # verify_gkr_quotient on forms: returns the transcript, the point and the forms of the two
    # claims there. Pads, in order: the top layer's line (its direction, then its coefficients),
    # then per layer its sumcheck's masks and its line.
    debug_assert(LOGUP_GKR_N_VARS_TO_SEND_COEFFS < n_vars)
    fs: Mut = prev_fs

    # The top layer v, numerators then denominators, on a line: the numerator of the sum of its
    # fractions, a polynomial of degree LOGUP_GKR_N_COEFFS_SENT in v, is zero.
    fs, top_coeffs = fs_receive_ef_inlined(fs, LOGUP_GKR_N_COEFFS_SENT)
    fs, top_t = fs_sample_ef(fs)
    fs, top = fs_receive_ef_inlined(fs, 2 * LOGUP_GKR_N_COEFFS_SENT)

    nums: Mut = top
    dens: Mut = top + LOGUP_GKR_N_COEFFS_SENT * DIM
    for s in unroll(0, LOGUP_GKR_N_VARS_TO_SEND_COEFFS):
        half = 2 ** (LOGUP_GKR_N_VARS_TO_SEND_COEFFS - 1 - s)
        next_nums = Array(half * DIM)
        next_dens = Array(half * DIM)
        for i in unroll(0, half):
            left_cross = mul_extension_ret(nums + 2 * i * DIM, dens + (2 * i + 1) * DIM)
            right_cross = mul_extension_ret(nums + (2 * i + 1) * DIM, dens + 2 * i * DIM)
            add_ee(left_cross, right_cross, next_nums + i * DIM)
            mul_extension(dens + 2 * i * DIM, dens + (2 * i + 1) * DIM, next_dens + i * DIM)
        nums = next_nums
        dens = next_dens

    top_t_powers = powers_const(top_t, LOGUP_GKR_N_COEFFS_SENT + 1)
    top_relation = 2 * (n_vars - LOGUP_GKR_N_VARS_TO_SEND_COEFFS)
    sub_extension(
        nums,
        dot_product_ee_ret(top_coeffs, top_t_powers + DIM, LOGUP_GKR_N_COEFFS_SENT),
        relations_c + top_relation * DIM,
    )
    sub_extension(
        ZERO_VEC_PTR,
        dot_product_ee_ret(
            pads + 2 * LOGUP_GKR_N_COEFFS_SENT * DIM, top_t_powers + DIM, LOGUP_GKR_N_COEFFS_SENT
        ),
        relations_n + top_relation * DIM,
    )

    fs, top_point = fs_sample_many_ef(fs, LOGUP_GKR_N_VARS_TO_SEND_COEFFS)
    top_point_eq = compute_eq_mle_extension(top_point, LOGUP_GKR_N_VARS_TO_SEND_COEFFS)
    point: Mut = top_point
    num_c: Mut = dot_product_ee_ret(top, top_point_eq, LOGUP_GKR_N_COEFFS_SENT)
    den_c: Mut = dot_product_ee_ret(top + LOGUP_GKR_N_COEFFS_SENT * DIM, top_point_eq, LOGUP_GKR_N_COEFFS_SENT)
    num_n: Mut = mul_extension_ret(top_t, dot_product_ee_ret(pads, top_point_eq, LOGUP_GKR_N_COEFFS_SENT))
    den_n: Mut = mul_extension_ret(
        top_t, dot_product_ee_ret(pads + LOGUP_GKR_N_COEFFS_SENT * DIM, top_point_eq, LOGUP_GKR_N_COEFFS_SENT)
    )

    for n in unroll(LOGUP_GKR_N_VARS_TO_SEND_COEFFS, n_vars):
        # this layer's pads: 4 per round of its sumcheck, the 4 of its line's direction, its 2 coefficients
        first = (
            3 * LOGUP_GKR_N_COEFFS_SENT
            + 2 * (n * (n - 1) - LOGUP_GKR_N_VARS_TO_SEND_COEFFS * (LOGUP_GKR_N_VARS_TO_SEND_COEFFS - 1))
            + 6 * (n - LOGUP_GKR_N_VARS_TO_SEND_COEFFS)
        )
        line = first + 4 * n
        relation = 2 * (n - LOGUP_GKR_N_VARS_TO_SEND_COEFFS)

        fs = fs_duplex(fs)
        fs, alpha = fs_sample_ef(fs)
        claim_c = add_extension_ret(num_c, mul_extension_ret(alpha, den_c))
        claim_n = add_extension_ret(num_n, mul_extension_ret(alpha, den_n))
        next_point = Array((n + 1) * DIM)
        fs, summand_c, summand_n = zk_sumcheck(
            fs,
            n,
            claim_c,
            claim_n,
            2 ** (n - 1),
            pads + first * DIM,
            next_point,
            relations_c + relation * DIM,
            relations_n + relation * DIM,
            3,
        )

        # The four values under the sumcheck's point, on a line.
        fs, line_coeffs = fs_receive_ef_inlined(fs, 2)
        fs, line_t = fs_sample_ef(fs)
        fs, inner_evals = fs_receive_ef_inlined(fs, 4)
        fs, beta = fs_sample_ef(fs)
        sum_num, sum_den = sum_2_ef_fractions(inner_evals, inner_evals + 2 * DIM, inner_evals + DIM, inner_evals + 3 * DIM)
        constraint_on_line = add_extension_ret(sum_num, mul_extension_ret(sum_den, alpha))
        line_t_powers = powers_const(line_t, 3)
        constraint_c = sub_extension_ret(constraint_on_line, dot_product_ee_ret(line_coeffs, line_t_powers + DIM, 2))
        minus_constraint_n = dot_product_ee_ret(pads + (line + 4) * DIM, line_t_powers + DIM, 2)

        # summand = eq(point, sumcheck's point) * constraint
        eq_factor = Array(DIM)
        poly_eq_ee(point, next_point, eq_factor, n)
        sub_extension(summand_c, mul_extension_ret(eq_factor, constraint_c), relations_c + (relation + 1) * DIM)
        add_ee(summand_n, mul_extension_ret(eq_factor, minus_constraint_n), relations_n + (relation + 1) * DIM)

        beta_eq = compute_eq_mle_extension(beta, 1)
        num_c = dot_product_ee_ret(inner_evals, beta_eq, 2)
        den_c = dot_product_ee_ret(inner_evals + 2 * DIM, beta_eq, 2)
        num_n = mul_extension_ret(line_t, dot_product_ee_ret(pads + line * DIM, beta_eq, 2))
        den_n = mul_extension_ret(line_t, dot_product_ee_ret(pads + (line + 2) * DIM, beta_eq, 2))
        copy_ef(beta, next_point + n * DIM)
        point = next_point

    return fs, point, num_c, num_n, den_c, den_n


def zk_sumcheck(prev_fs, n_steps, claim_c, claim_n, half_cube, masks, challenges, relation_c, relation_n, degree: Const):
    # A sumcheck on eps * (the plain summand) + sum_j p_j(x_j), the p_j polynomials with pad
    # coefficients: `masks` are those pads' weights, degree + 1 per round, and half_cube is
    # 2^(n_steps - 1). Writes the relation `eps * claim + (the sum of the p_j) = (the sum sent)`
    # and the challenges, reversed; returns the transcript and the form of the plain summand at
    # the challenges.
    duplexed = fs_duplex(prev_fs)
    sampled, eps = fs_sample_ef(duplexed)
    received, masked_sum = fs_receive_ef_inlined(sampled, 1)
    # per round: the transcript, the sum to prove, sum_j p_j(0) + p_j(1), sum_j p_j(challenge j)
    carry = Array((n_steps + 1) * 4)
    carry[0] = received
    carry[1] = masked_sum
    carry[2] = ZERO_VEC_PTR
    carry[3] = ZERO_VEC_PTR
    for sc_round in range(0, n_steps):
        base = sc_round * 4
        fs: Mut = carry[base]
        claimed_sum = carry[base + 1]
        fs, poly = fs_receive_ef_inlined(fs, degree + 1)
        polynomial_sum_at_0_and_1(poly, degree, claimed_sum)
        fs, rand = fs_sample_ef(fs)
        copy_ef(rand, challenges + (n_steps - 1 - sc_round) * DIM)
        mask = masks + sc_round * (degree + 1) * DIM
        mask_sum = Array(DIM)
        polynomial_sum_at_0_and_1(mask, degree, mask_sum)
        carry[base + 4] = fs
        carry[base + 5] = univariate_polynomial_eval(poly, rand, degree)
        carry[base + 6] = add_extension_ret(carry[base + 2], mask_sum)
        carry[base + 7] = add_extension_ret(carry[base + 3], univariate_polynomial_eval(mask, rand, degree))

    last = n_steps * 4
    sub_extension(mul_extension_ret(eps, claim_c), masked_sum, relation_c)
    sub_extension(mul_extension_ret(eps, claim_n), mul_base_extension_ret(half_cube, carry[last + 2]), relation_n)
    # (the masked summand - the p_j at the challenges) / eps; the inverse rejects eps = 0
    inverse_eps = Array(DIM)
    dot_product_ee(eps, inverse_eps, ONE_EF_PTR)
    summand_c = mul_extension_ret(carry[last + 1], inverse_eps)
    summand_n = mul_extension_ret(carry[last + 3], inverse_eps)
    return carry[last], summand_c, summand_n


def zk_check_pad_weights(pads, zeta, point, n_pads: Const):
    # The hinted weights are what the pads weigh at the opening's point: pad j is the term
    # eq(zeta, .) on the slice of the hypercube with index (first pad's) + j, and the pad region
    # is the last of the stacked polynomial, so its index starts with ones.
    debug_assert(n_pads == ZK_N_PADS)
    debug_assert(ZK_PAD_ROW_VARS <= ZK_PAD_LOG_SLOTS)
    ones = FIXED_STACKED_N_VARS - ZK_PAD_VARS - ZK_PAD_LOG_SLOTS
    debug_assert(0 < ones)
    row_vars = ZK_PAD_LOG_SLOTS - ZK_PAD_ROW_VARS
    on_zeta = Array(DIM)
    poly_eq_ee(point + (FIXED_STACKED_N_VARS - ZK_PAD_VARS) * DIM, zeta, on_zeta, ZK_PAD_VARS)
    scale = mul_extension_ret(on_zeta, product_first_n_const(point, ones))
    row_eq = compute_eq_mle_extension(point + ones * DIM, row_vars)
    column_eq = compute_eq_mle_extension(point + (ones + row_vars) * DIM, ZK_PAD_ROW_VARS)
    for row in range(0, ZK_PAD_ROWS):
        row_scale = mul_extension_ret(row_eq + row * DIM, scale)
        for i in unroll(0, 2**ZK_PAD_ROW_VARS):
            mul_extension(column_eq + i * DIM, row_scale, pads + (row * 2**ZK_PAD_ROW_VARS + i) * DIM)
    return
