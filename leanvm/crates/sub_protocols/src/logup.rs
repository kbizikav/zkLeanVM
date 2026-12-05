use crate::{
    Affine, ENDIANNESS_PIVOT_GKR, LinearValue, ZkProver, ZkVerifier, prove_gkr_quotient, prove_gkr_quotient_zk,
    verify_gkr_quotient, verify_gkr_quotient_zk,
};
use backend::ansi::Colorize;
use backend::*;
use lean_vm::*;
use parallel::par_fill;
use std::collections::BTreeMap;
use tracing::instrument;

#[derive(Debug, PartialEq, Hash, Clone)]
pub struct GenericLogupStatements<V = EF> {
    pub memory_and_acc_point: MultilinearPoint<EF>,
    pub value_memory: V,
    pub value_memory_acc: V,
    pub bytecode_and_acc_point: MultilinearPoint<EF>,
    pub value_bytecode_acc: V,
    pub bus_numerators_values: BTreeMap<Table, V>,
    pub bus_denominators_values: BTreeMap<Table, V>,
    pub gkr_point: Vec<EF>,
    pub columns_values: BTreeMap<Table, BTreeMap<ColIndex, V>>,
    // Used in recursion
    pub total_gkr_n_vars: usize,
    pub bytecode_evaluation: Option<Evaluation<EF>>,
}

impl<V> GenericLogupStatements<V> {
    pub fn map<W>(&self, f: impl Fn(&V) -> W) -> GenericLogupStatements<W> {
        let on_tables = |values: &BTreeMap<Table, V>| values.iter().map(|(table, value)| (*table, f(value))).collect();
        GenericLogupStatements {
            memory_and_acc_point: self.memory_and_acc_point.clone(),
            value_memory: f(&self.value_memory),
            value_memory_acc: f(&self.value_memory_acc),
            bytecode_and_acc_point: self.bytecode_and_acc_point.clone(),
            value_bytecode_acc: f(&self.value_bytecode_acc),
            bus_numerators_values: on_tables(&self.bus_numerators_values),
            bus_denominators_values: on_tables(&self.bus_denominators_values),
            gkr_point: self.gkr_point.clone(),
            columns_values: (self.columns_values.iter())
                .map(|(table, columns)| (*table, columns.iter().map(|(column, value)| (*column, f(value))).collect()))
                .collect(),
            total_gkr_n_vars: self.total_gkr_n_vars,
            bytecode_evaluation: self.bytecode_evaluation.clone(),
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[instrument(skip_all)]
pub fn prove_generic_logup(
    prover_state: &mut impl FSProver<EF>,
    c: EF,
    alphas: &[EF],
    alphas_eq_poly: &[EF],
    memory: &[F],
    memory_acc: &[F],
    bytecode_multilinear: &[F],
    bytecode_acc: &[F],
    traces: &BTreeMap<Table, TableTrace>,
) -> GenericLogupStatements {
    let gkr = |fs: &mut _, nums: &[PFPacking<EF>], dens: ArenaVec<EFPacking<EF>>, pivot: usize| {
        let (sum, point) = prove_gkr_quotient::<EF>(fs, nums, dens, pivot);
        assert_eq!(sum, EF::ZERO); // sanity check
        point
    };
    let send = |fs: &mut _, values: &[EF]| FSProver::add_extension_scalars(fs, values);
    #[rustfmt::skip]
    let statements = prove_logup(prover_state, gkr, send, c, alphas, alphas_eq_poly, memory, memory_acc, bytecode_multilinear, bytecode_acc, traces);
    statements
}

/// [`prove_generic_logup`] in zero knowledge: what it would send is hidden, and the statements
/// are forms over the pads.
#[allow(clippy::too_many_arguments)]
pub fn prove_generic_logup_zk<P: FSProver<EF>>(
    zk: &mut ZkProver<'_, EF, P>,
    c: EF,
    alphas: &[EF],
    alphas_eq_poly: &[EF],
    memory: &[F],
    memory_acc: &[F],
    bytecode_multilinear: &[F],
    bytecode_acc: &[F],
    traces: &BTreeMap<Table, TableTrace>,
) -> GenericLogupStatements<Affine<EF>> {
    type State<'a, 'b, P> = (&'a mut ZkProver<'b, EF, P>, Option<[Affine<EF>; 3]>, Vec<Affine<EF>>);
    let gkr = |state: &mut State<'_, '_, P>, nums: &[PFPacking<EF>], dens: ArenaVec<EFPacking<EF>>, pivot: usize| {
        let (top, point, num, den) = prove_gkr_quotient_zk(&mut *state.0, nums, dens, pivot);
        state.1 = Some([top, num, den]);
        point
    };
    let send = |state: &mut State<'_, '_, P>, values: &[EF]| {
        let sealed: Vec<_> = values.iter().map(|&value| state.0.seal(value)).collect();
        state.2.extend(sealed);
    };
    let mut state: State<'_, '_, P> = (zk, None, vec![]);
    #[rustfmt::skip]
    let plain = prove_logup(&mut state, gkr, send, c, alphas, alphas_eq_poly, memory, memory_acc, bytecode_multilinear, bytecode_acc, traces);
    let (zk, gkr_claims, sealed) = state;
    let [top, num, den] = gkr_claims.unwrap();
    zk.assert_zero(top);
    let mut sealed = sealed.into_iter();
    let (statements, numerators, denominators) = logup_claims(
        |n| Ok(sealed.by_ref().take(n).collect()),
        c,
        alphas,
        alphas_eq_poly,
        log2_strict_usize(memory.len()),
        bytecode_multilinear,
        &traces.iter().map(|(table, trace)| (*table, trace.log_n_rows)).collect(),
        MultilinearPoint(plain.gkr_point),
    )
    .unwrap();
    zk.assert_zero(Affine::combine([(EF::ONE, &numerators), (EF::NEG_ONE, &num)]));
    zk.assert_zero(Affine::combine([(EF::ONE, &denominators), (EF::NEG_ONE, &den)]));
    statements
}

/// The LogUp prover, given how to run the GKR and how to send the evaluations.
#[allow(clippy::too_many_arguments)]
fn prove_logup<S>(
    prover_state: &mut S,
    gkr: impl FnOnce(&mut S, &[PFPacking<EF>], ArenaVec<EFPacking<EF>>, usize) -> MultilinearPoint<EF>,
    mut send: impl FnMut(&mut S, &[EF]),
    c: EF,
    alphas: &[EF],
    alphas_eq_poly: &[EF],
    memory: &[F],
    memory_acc: &[F],
    bytecode_multilinear: &[F],
    bytecode_acc: &[F],
    traces: &BTreeMap<Table, TableTrace>,
) -> GenericLogupStatements {
    assert!(memory.len().is_power_of_two());
    assert_eq!(memory.len(), memory_acc.len());
    assert!(memory.len() >= traces.values().map(|t| 1 << t.log_n_rows).max().unwrap());

    let log_bytecode = log2_strict_usize(bytecode_multilinear.len() / N_INSTRUCTION_COLUMNS.next_power_of_two());
    let tables_log_heights = traces.iter().map(|(table, trace)| (*table, trace.log_n_rows)).collect();
    let tables_log_heights_sorted = sort_tables_by_height(&tables_log_heights);

    let total_active_len = compute_total_active_len(
        log2_strict_usize(memory.len()),
        log_bytecode,
        &tables_log_heights_sorted,
    );
    let total_gkr_n_vars = log2_ceil_usize(total_active_len);
    let mut numerators: ArenaVec<F> = unsafe { ArenaVec::<F>::uninitialized(total_active_len) };
    let width = packing_width::<EF>();
    let mut denominators: ArenaVec<EFPacking<EF>> =
        unsafe { ArenaVec::<EFPacking<EF>>::uninitialized(total_active_len / width) };
    let c_packed = EFPacking::<EF>::from(c);
    let alphas_packed: Vec<EFPacking<EF>> = alphas_eq_poly.iter().map(|a| EFPacking::<EF>::from(*a)).collect();
    let memory_domainsep_packed = PFPacking::<EF>::from(F::from_usize(LOGUP_MEMORY_DOMAINSEP));
    let bytecode_domainsep_packed = PFPacking::<EF>::from(F::from_usize(LOGUP_BYTECODE_DOMAINSEP));

    let min_section_log = log_bytecode.min(tables_log_heights_sorted.last().unwrap().1);
    if min_section_log < ENDIANNESS_PIVOT_GKR {
        tracing::info!("TODO: suboptimal GKR pivot (could be improved).");
    }
    let pivot = ENDIANNESS_PIVOT_GKR.min(min_section_log);
    let chunk_size = 1usize << pivot;
    let chunk_shift = usize::BITS as usize - pivot;
    let chunk_mask = chunk_size - 1;
    let max_table_height = 1 << tables_log_heights_sorted[0].1;

    let src_idx = |p: usize, w: usize| -> usize {
        let x = p * width + w;
        (x & !chunk_mask) | ((x & chunk_mask).reverse_bits() >> chunk_shift)
    };

    let fill_num_from = |dst: &mut [F], src: &[F], neg: bool| {
        parallel::par_chunks_mut(dst, chunk_size, |c, dst_chunk| {
            let src_chunk = &src[c * chunk_size..][..chunk_size];
            for (i, slot) in dst_chunk.iter_mut().enumerate() {
                let v = src_chunk[i.reverse_bits() >> chunk_shift];
                *slot = if neg { -v } else { v };
            }
        });
    };

    let mut offset = 0;

    // Memory section.
    assert_eq!(memory.len(), memory_acc.len());
    fill_num_from(&mut numerators[offset..][..memory.len()], memory_acc, true);
    par_fill(&mut denominators[offset / width..][..memory.len() / width], |p| {
        c_packed
            - finger_print_packed::<EF>(
                memory_domainsep_packed,
                &[
                    PFPacking::<EF>::from_fn(|w| F::from_usize(src_idx(p, w))),
                    PFPacking::<EF>::from_fn(|w| memory[src_idx(p, w)]),
                ],
                &alphas_packed,
            )
    });
    offset += memory.len();

    // Bytecode section.
    assert_eq!(1 << log_bytecode, bytecode_acc.len());
    fill_num_from(&mut numerators[offset..][..bytecode_acc.len()], bytecode_acc, true);
    let bytecode_stride = N_INSTRUCTION_COLUMNS.next_power_of_two();
    par_fill(
        &mut denominators[offset / width..][..(1 << log_bytecode) / width],
        |p| {
            let mut data = [PFPacking::<EF>::ZERO; N_INSTRUCTION_COLUMNS + 1];
            for k in 0..N_INSTRUCTION_COLUMNS {
                data[k] = PFPacking::<EF>::from_fn(|w| bytecode_multilinear[src_idx(p, w) * bytecode_stride + k]);
            }
            data[N_INSTRUCTION_COLUMNS] = PFPacking::<EF>::from_fn(|w| F::from_usize(src_idx(p, w)));
            c_packed - finger_print_packed::<EF>(bytecode_domainsep_packed, &data, &alphas_packed)
        },
    );
    if 1 << log_bytecode < max_table_height {
        // padding
        par_fill(
            &mut numerators[offset + (1 << log_bytecode)..offset + max_table_height],
            |_| F::ZERO,
        );
        par_fill(
            &mut denominators[(offset + (1 << log_bytecode)) / width..(offset + max_table_height) / width],
            |_| EFPacking::<EF>::ONE,
        );
    }
    offset += max_table_height.max(1 << log_bytecode);

    for (table, _) in &tables_log_heights_sorted {
        let trace = &traces[table];
        let log_n_rows = trace.log_n_rows;
        let buses = table.bus_interactions();
        let mem_groups = memory_lookup_groups(&buses);

        let mut next_group = 0;
        let mut bus_idx = 0;
        while bus_idx < buses.len() {
            if next_group < mem_groups.len() && mem_groups[next_group].start_bus == bus_idx {
                let group = &mem_groups[next_group];
                let group_len = group.value_cols.len();
                let col_index = &trace.columns[group.idx_col];
                let packed_chunk_size = (1 << log_n_rows) / width;

                par_fill(&mut numerators[offset..][..group_len << log_n_rows], |_| F::ONE);

                parallel::par_chunks_mut(
                    &mut denominators[offset / width..][..group_len * packed_chunk_size],
                    packed_chunk_size,
                    |i, denom_chunk| {
                        let i_field = F::from_usize(i);
                        let col_value = &trace.columns[group.value_cols[i]];
                        for (p, slot) in denom_chunk.iter_mut().enumerate() {
                            *slot = c_packed
                                - finger_print_packed::<EF>(
                                    memory_domainsep_packed,
                                    &[
                                        PFPacking::<EF>::from_fn(|w| col_index[src_idx(p, w)] + i_field),
                                        PFPacking::<EF>::from_fn(|w| col_value[src_idx(p, w)]),
                                    ],
                                    &alphas_packed,
                                );
                        }
                    },
                );
                offset += group_len << log_n_rows;
                bus_idx += group_len;
                next_group += 1;
                continue;
            }

            let bus = &buses[bus_idx];
            let slice = &mut numerators[offset..][..1 << log_n_rows];
            match bus.multiplicity {
                BusMultiplicity::One => {
                    let val = bus.direction.to_field_flag();
                    par_fill(slice, |_| val);
                }
                BusMultiplicity::Column(col) => {
                    fill_num_from(slice, &trace.columns[col], matches!(bus.direction, BusDirection::Pull));
                }
            }
            let denom_slot = &mut denominators[offset / width..][..(1 << log_n_rows) / width];

            let n_data = bus.data.len();
            let mut data_cols: [&[F]; MAX_BUS_WIDTH] = [&[]; MAX_BUS_WIDTH];
            for (k, entry) in bus.data.iter().enumerate() {
                match *entry {
                    BusData::Column(c) => {
                        data_cols[k] = &trace.columns[c];
                    }
                    _ => {
                        panic!("Non-Column BusData::data entries are not supported on the fast path");
                    }
                }
            }
            let ds_col: Option<&[F]> = match bus.domainsep {
                BusData::Column(c) => Some(&trace.columns[c]),
                _ => None,
            };
            let ds_constant_packed: PFPacking<EF> = match bus.domainsep {
                BusData::Constant(v) => PFPacking::<EF>::from(F::from_usize(v)),
                _ => PFPacking::<EF>::ZERO,
            };

            par_fill(denom_slot, |p| {
                let mut data_buf = [PFPacking::<EF>::ZERO; MAX_BUS_WIDTH];
                for k in 0..n_data {
                    let col = data_cols[k];
                    data_buf[k] = PFPacking::<EF>::from_fn(|w| col[src_idx(p, w)]);
                }
                let ds = match ds_col {
                    Some(col) => PFPacking::<EF>::from_fn(|w| col[src_idx(p, w)]),
                    None => ds_constant_packed,
                };
                c_packed - finger_print_packed::<EF>(ds, &data_buf[..n_data], &alphas_packed)
            });
            offset += 1 << log_n_rows;
            bus_idx += 1;
        }
    }

    assert_eq!(offset, total_active_len);
    tracing::info!(
        "{}",
        format!(
            "Logup data: {} = 2^{} * (1 + {:.2})",
            offset,
            total_gkr_n_vars - 1,
            (offset as f64) / (1 << (total_gkr_n_vars - 1)) as f64 - 1.0
        )
        .blue()
    );

    let claim_point_gkr = gkr(prover_state, PFPacking::<EF>::pack_slice(&numerators), denominators, pivot);

    // Memory: ...
    let memory_and_acc_point = MultilinearPoint(from_end(&claim_point_gkr, log2_strict_usize(memory.len())).to_vec());
    let value_memory_acc = eval_base_packed::<EF, true>(memory_acc, &memory_and_acc_point.0);
    send(prover_state, &[value_memory_acc]);

    let value_memory = eval_base_packed::<EF, true>(memory, &memory_and_acc_point.0);
    send(prover_state, &[value_memory]);

    let bytecode_and_acc_point = MultilinearPoint(from_end(&claim_point_gkr, log_bytecode).to_vec());
    let value_bytecode_acc = eval_base_packed::<EF, true>(bytecode_acc, &bytecode_and_acc_point.0);
    send(prover_state, &[value_bytecode_acc]);

    let mut bytecode_point = bytecode_and_acc_point.0.clone();
    bytecode_point.extend(from_end(alphas, log2_ceil_usize(N_INSTRUCTION_COLUMNS)));
    let bytecode_point = MultilinearPoint(bytecode_point);
    let bytecode_value = bytecode_multilinear.evaluate_sequential(&bytecode_point);

    let mut bus_numerators_values = BTreeMap::new();
    let mut bus_denominators_values = BTreeMap::new();
    let mut columns_values = BTreeMap::new();
    for table in ALL_TABLES {
        let trace = &traces[&table];
        let log_n_rows = trace.log_n_rows;

        let inner_point = MultilinearPoint(from_end(&claim_point_gkr, log_n_rows).to_vec());
        let mut table_values = BTreeMap::<ColIndex, EF>::new();

        let resolve_ef = |entry: BusData| -> EF {
            match entry {
                BusData::Column(col) => eval_base_packed::<EF, true>(&trace.columns[col], &inner_point.0),
                BusData::ColumnPlusConstant(col, ofs) => {
                    eval_base_packed::<EF, true>(&trace.columns[col], &inner_point.0) + F::from_usize(ofs)
                }
                BusData::Constant(val) => EF::from_usize(val),
            }
        };

        for bus in table.bus_interactions() {
            match bus.multiplicity {
                BusMultiplicity::Column(mult_col) => {
                    let eval_on_multiplicity = eval_base_packed::<EF, true>(&trace.columns[mult_col], &inner_point.0)
                        * bus.direction.to_field_flag();
                    send(prover_state, &[eval_on_multiplicity]);
                    let data_evals: Vec<EF> = bus.data.iter().map(|e| resolve_ef(*e)).collect();
                    let eval_on_data = c - finger_print(resolve_ef(bus.domainsep), &data_evals, alphas_eq_poly);
                    send(prover_state, &[eval_on_data]);
                    bus_numerators_values.insert(table, eval_on_multiplicity);
                    bus_denominators_values.insert(table, eval_on_data);
                }
                BusMultiplicity::One => {
                    // Skip columns already in table_values: memory-lookup groups share
                    // an idx column across buses, so it's written once per group rather
                    // than once per bus. This also keeps simple-lookup writes (e.g. the
                    // bytecode bus) batched into a single RATE-aligned transcript block.
                    let col_evals: Vec<EF> = bus
                        .data
                        .iter()
                        .filter_map(|entry| {
                            entry.column().and_then(|col| {
                                if let std::collections::btree_map::Entry::Vacant(e) = table_values.entry(col) {
                                    let v = eval_base_packed::<EF, true>(&trace.columns[col], &inner_point.0);
                                    e.insert(v);
                                    Some(v)
                                } else {
                                    None
                                }
                            })
                        })
                        .collect();
                    send(prover_state, &col_evals);
                }
            }
        }

        columns_values.insert(table, table_values);
    }

    GenericLogupStatements {
        memory_and_acc_point,
        value_memory,
        value_memory_acc,
        bytecode_and_acc_point,
        value_bytecode_acc,
        bus_numerators_values,
        bus_denominators_values,
        gkr_point: claim_point_gkr.0,
        columns_values,
        total_gkr_n_vars,
        bytecode_evaluation: Some(Evaluation::new(bytecode_point, bytecode_value)),
    }
}

fn logup_n_vars(log_memory: usize, bytecode_multilinear: &[F], table_log_n_rows: &BTreeMap<Table, VarCount>) -> usize {
    let log_bytecode = log2_strict_usize(bytecode_multilinear.len() / N_INSTRUCTION_COLUMNS.next_power_of_two());
    compute_total_logup_log_size(log_memory, log_bytecode, &sort_tables_by_height(table_log_n_rows))
}

#[allow(clippy::too_many_arguments)]
pub fn verify_generic_logup(
    verifier_state: &mut impl FSVerifier<EF>,
    c: EF,
    alphas: &[EF],
    alphas_eq_poly: &[EF],
    log_memory: usize,
    bytecode_multilinear: &[F],
    table_log_n_rows: &BTreeMap<Table, VarCount>,
) -> ProofResult<GenericLogupStatements> {
    let total_gkr_n_vars = logup_n_vars(log_memory, bytecode_multilinear, table_log_n_rows);
    let (sum, point_gkr, numerators_value, denominators_value) = verify_gkr_quotient(verifier_state, total_gkr_n_vars)?;

    if sum != EF::ZERO {
        return Err(ProofError::InvalidProof);
    }
    let (statements, retrieved_numerators_value, retrieved_denominators_value) = logup_claims(
        |n| verifier_state.next_extension_scalars_vec(n),
        c,
        alphas,
        alphas_eq_poly,
        log_memory,
        bytecode_multilinear,
        table_log_n_rows,
        point_gkr,
    )?;
    if retrieved_numerators_value != numerators_value {
        return Err(ProofError::InvalidProof);
    }
    if retrieved_denominators_value != denominators_value {
        return Err(ProofError::InvalidProof);
    }
    Ok(statements)
}

/// [`verify_generic_logup`] in zero knowledge: the checks become forms that must vanish.
#[allow(clippy::too_many_arguments)]
pub fn verify_generic_logup_zk<V: FSVerifier<EF>>(
    zk: &mut ZkVerifier<'_, EF, V>,
    c: EF,
    alphas: &[EF],
    alphas_eq_poly: &[EF],
    log_memory: usize,
    bytecode_multilinear: &[F],
    table_log_n_rows: &BTreeMap<Table, VarCount>,
) -> ProofResult<GenericLogupStatements<Affine<EF>>> {
    let total_gkr_n_vars = logup_n_vars(log_memory, bytecode_multilinear, table_log_n_rows);
    let (top, point_gkr, num, den) = verify_gkr_quotient_zk(zk, total_gkr_n_vars)?;
    zk.assert_zero(top);
    let (statements, numerators, denominators) = logup_claims(
        |n| (0..n).map(|_| zk.seal()).collect(),
        c,
        alphas,
        alphas_eq_poly,
        log_memory,
        bytecode_multilinear,
        table_log_n_rows,
        point_gkr,
    )?;
    zk.assert_zero(Affine::combine([(EF::ONE, &numerators), (EF::NEG_ONE, &num)]));
    zk.assert_zero(Affine::combine([(EF::ONE, &denominators), (EF::NEG_ONE, &den)]));
    Ok(statements)
}

/// What the evaluations the prover sends (`next(n)` reads `n` of them) say the two GKR claims
/// at `point_gkr` are. Linear in the evaluations, so it runs on values and on forms alike.
#[allow(clippy::too_many_arguments)]
fn logup_claims<V: LinearValue<EF>>(
    mut next: impl FnMut(usize) -> ProofResult<Vec<V>>,
    c: EF,
    alphas: &[EF],
    alphas_eq_poly: &[EF],
    log_memory: usize,
    bytecode_multilinear: &[F],
    table_log_n_rows: &BTreeMap<Table, VarCount>,
    point_gkr: MultilinearPoint<EF>,
) -> ProofResult<(GenericLogupStatements<V>, V, V)> {
    let tables_heights_sorted = sort_tables_by_height(table_log_n_rows);
    let log_bytecode = log2_strict_usize(bytecode_multilinear.len() / N_INSTRUCTION_COLUMNS.next_power_of_two());
    let total_gkr_n_vars = compute_total_logup_log_size(log_memory, log_bytecode, &tables_heights_sorted);
    let one = V::constant(EF::ONE);

    let mut retrieved_numerators_value = V::constant(EF::ZERO);
    let mut retrieved_denominators_value = V::constant(EF::ZERO);
    // acc += pref * (c - finger_print(domainsep, data)), each datum a constant plus a value
    let add_denominator = |acc: &mut V, pref: EF, domainsep: EF, data: &[(EF, Option<V>)]| {
        let constants: Vec<EF> = data.iter().map(|datum| datum.0).collect();
        acc.add_scaled(pref * (c - finger_print(domainsep, &constants, alphas_eq_poly)), &one);
        for (alpha, (_, value)) in alphas_eq_poly.iter().zip(data) {
            if let Some(value) = value {
                acc.add_scaled(-pref * *alpha, value);
            }
        }
    };

    let pref_at = |offset: usize, log_height: usize| {
        let n_missing = total_gkr_n_vars - log_height;
        let bits = to_big_endian_in_field::<EF>(offset >> log_height, n_missing);
        MultilinearPoint(bits).eq_poly_outside(&MultilinearPoint(point_gkr[..n_missing].to_vec()))
    };

    // Memory: ...
    let memory_and_acc_point = MultilinearPoint(from_end(&point_gkr, log_memory).to_vec());
    let pref = pref_at(0, log_memory);

    let value_memory_acc = next(1)?.pop().unwrap();
    retrieved_numerators_value.add_scaled(-pref, &value_memory_acc);

    let value_memory = next(1)?.pop().unwrap();
    let value_index = mle_of_01234567_etc(&memory_and_acc_point);
    add_denominator(
        &mut retrieved_denominators_value,
        pref,
        EF::from_usize(LOGUP_MEMORY_DOMAINSEP),
        &[(value_index, None), (EF::ZERO, Some(value_memory.clone()))],
    );
    let mut offset = 1 << log_memory;

    // Bytecode
    let log_bytecode_padded = log_bytecode.max(tables_heights_sorted[0].1);
    let bytecode_and_acc_point = MultilinearPoint(from_end(&point_gkr, log_bytecode).to_vec());
    let pref = pref_at(offset, log_bytecode);
    let pref_padded = pref_at(offset, log_bytecode_padded);

    let value_bytecode_acc = next(1)?.pop().unwrap();
    retrieved_numerators_value.add_scaled(-pref, &value_bytecode_acc);

    let bytecode_index_value = mle_of_01234567_etc(&bytecode_and_acc_point);

    let mut bytecode_point = bytecode_and_acc_point.0.clone();
    bytecode_point.extend(from_end(alphas, log2_ceil_usize(N_INSTRUCTION_COLUMNS)));
    let bytecode_point = MultilinearPoint(bytecode_point);
    let bytecode_value = bytecode_multilinear.evaluate_sequential(&bytecode_point);
    let bytecode_value_corrected = bytecode_value
        * alphas[..alphas.len() - log2_ceil_usize(N_INSTRUCTION_COLUMNS)]
            .iter()
            .map(|x| EF::ONE - *x)
            .product::<EF>();
    let bytecode_denominator = pref
        * (c - (bytecode_value_corrected
            + bytecode_index_value * alphas_eq_poly[N_INSTRUCTION_COLUMNS]
            + *alphas_eq_poly.last().unwrap() * F::from_usize(LOGUP_BYTECODE_DOMAINSEP)));
    // Padding for bytecode
    let bytecode_padding =
        pref_padded * mle_of_zeros_then_ones(1 << log_bytecode, from_end(&point_gkr, log_bytecode_padded));
    retrieved_denominators_value.add_scaled(bytecode_denominator + bytecode_padding, &one);
    offset += 1 << log_bytecode_padded;

    let mut layout_offsets: BTreeMap<Table, usize> = BTreeMap::new();
    let mut layout_offset = offset;
    for &(table, log_n_rows) in &tables_heights_sorted {
        layout_offsets.insert(table, layout_offset);
        layout_offset += offset_for_table(&table, log_n_rows);
    }
    let final_offset = layout_offset;

    // Canonical proof order: walk tables in ALL_TABLES order; each table's GKR row offset
    // is looked up from `layout_offsets` (derived from the size-sorted commitment layout).
    let mut bus_numerators_values = BTreeMap::new();
    let mut bus_denominators_values = BTreeMap::new();
    let mut columns_values = BTreeMap::new();
    for table in ALL_TABLES {
        let log_n_rows = table_log_n_rows[&table];
        let mut offset_within_table = layout_offsets[&table];
        let mut table_values = BTreeMap::<ColIndex, V>::new();

        for bus in table.bus_interactions() {
            let pref = pref_at(offset_within_table, log_n_rows);
            match bus.multiplicity {
                BusMultiplicity::Column(_) => {
                    let eval_on_multiplicity = next(1)?.pop().unwrap();
                    let eval_on_data = next(1)?.pop().unwrap();
                    retrieved_numerators_value.add_scaled(pref, &eval_on_multiplicity);
                    retrieved_denominators_value.add_scaled(pref, &eval_on_data);
                    bus_numerators_values.insert(table, eval_on_multiplicity);
                    bus_denominators_values.insert(table, eval_on_data);
                }
                BusMultiplicity::One => {
                    let n_col_entries = bus
                        .data
                        .iter()
                        .filter(|e| e.column().is_some_and(|col| !table_values.contains_key(&col)))
                        .count();
                    let col_evals = next(n_col_entries)?;
                    let mut eval_iter = col_evals.into_iter();
                    let data_evals: Vec<(EF, Option<V>)> = bus
                        .data
                        .iter()
                        .map(|entry| match *entry {
                            BusData::Constant(val) => (EF::from_usize(val), None),
                            BusData::Column(col) | BusData::ColumnPlusConstant(col, _) => {
                                let v = table_values.entry(col).or_insert_with(|| eval_iter.next().unwrap()).clone();
                                match *entry {
                                    BusData::ColumnPlusConstant(_, ofs) => (EF::from_usize(ofs), Some(v)),
                                    _ => (EF::ZERO, Some(v)),
                                }
                            }
                        })
                        .collect();
                    let BusData::Constant(domainsep) = bus.domainsep else {
                        unreachable!("multiplicity-One bus domsep must be a constant");
                    };
                    retrieved_numerators_value.add_scaled(pref * bus.direction.to_field_flag(), &one);
                    add_denominator(&mut retrieved_denominators_value, pref, EF::from_usize(domainsep), &data_evals);
                }
            }
            offset_within_table += 1 << log_n_rows;
        }

        columns_values.insert(table, table_values);
    }

    retrieved_denominators_value.add_scaled(mle_of_zeros_then_ones(final_offset, &point_gkr), &one);

    let statements = GenericLogupStatements {
        memory_and_acc_point,
        value_memory,
        value_memory_acc,
        bytecode_and_acc_point,
        value_bytecode_acc,
        bus_numerators_values,
        bus_denominators_values,
        gkr_point: point_gkr.0,
        columns_values,
        total_gkr_n_vars,
        bytecode_evaluation: Some(Evaluation::new(bytecode_point, bytecode_value)),
    };
    Ok((statements, retrieved_numerators_value, retrieved_denominators_value))
}

fn offset_for_table(table: &Table, log_n_rows: usize) -> usize {
    table.bus_interactions().len() << log_n_rows
}

pub fn compute_total_logup_log_size(
    log_memory: usize,
    log_bytecode: usize,
    tables_heights_sorted: &[(Table, VarCount)],
) -> VarCount {
    log2_ceil_usize(compute_total_active_len(
        log_memory,
        log_bytecode,
        tables_heights_sorted,
    ))
}
fn compute_total_active_len(
    log_memory: usize,
    log_bytecode: usize,
    tables_heights_sorted: &[(Table, VarCount)],
) -> usize {
    let max_table_height = 1 << tables_heights_sorted[0].1;
    (1 << log_memory)
        + (1 << log_bytecode).max(max_table_height)
        + tables_heights_sorted
            .iter()
            .map(|(table, log_n_rows)| offset_for_table(table, *log_n_rows))
            .sum::<usize>()
}
