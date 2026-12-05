use std::collections::BTreeMap;

use crate::*;
use backend::{Proof, RawProof, VerifierState};
use lean_vm::*;
use sub_protocols::*;

#[derive(Debug, Clone)]
pub struct ProofVerificationDetails {
    pub bytecode_evaluation: Evaluation<EF>,
    pub sorted_table_perm: Vec<usize>,
    /// Of a masked proof: what each pad weighs at the opening's point (`PadClaim::weights_at`),
    /// as many as the recursive verifier checks.
    pub zk_pad_weights: Vec<EF>,
}

/// `bytecode` is trusted to be well-formed here (valid hash, valid instructions, etc)
pub fn verify_execution(
    bytecode: &Bytecode,
    public_input: &[F; PUBLIC_INPUT_LEN],
    proof: Proof<F>,
) -> Result<(ProofVerificationDetails, RawProof<F>), ProofError> {
    verify_execution_inner(
        bytecode,
        public_input,
        proof,
        None,
        ProofHashProfile::Poseidon1,
        None,
        None,
        false,
    )
}

/// Verify against an application-selected profile, never one selected by the proof.
pub fn verify_execution_with_profile(
    bytecode: &Bytecode,
    public_input: &[F; PUBLIC_INPUT_LEN],
    proof: Proof<F>,
    profile: &WhirExecutionProfile,
) -> Result<(ProofVerificationDetails, RawProof<F>), ProofError> {
    verify_execution_with_profile_and_hash(bytecode, public_input, proof, profile, ProofHashProfile::Poseidon1)
}

/// The caller supplies the expected terminal hash profile; it is never selected by the proof.
pub fn verify_execution_with_profile_and_hash(
    bytecode: &Bytecode,
    public_input: &[F; PUBLIC_INPUT_LEN],
    proof: Proof<F>,
    profile: &WhirExecutionProfile,
    hash_profile: ProofHashProfile,
) -> Result<(ProofVerificationDetails, RawProof<F>), ProofError> {
    verify_execution_with_profile_hash_and_public_memory(bytecode, public_input, proof, profile, hash_profile, None)
}

/// The expected program interface supplies the public region; the proof cannot select it.
pub fn verify_execution_with_profile_hash_and_public_memory(
    bytecode: &Bytecode,
    public_input: &[F; PUBLIC_INPUT_LEN],
    proof: Proof<F>,
    profile: &WhirExecutionProfile,
    hash_profile: ProofHashProfile,
    public_memory_region: Option<&PublicMemoryRegion>,
) -> Result<(ProofVerificationDetails, RawProof<F>), ProofError> {
    profile
        .validate_for_hash(hash_profile)
        .map_err(|_| ProofError::InvalidProof)?;
    verify_execution_inner(
        bytecode,
        public_input,
        proof,
        Some(profile),
        hash_profile,
        public_memory_region,
        None,
        false,
    )
}

/// Verify the terminal execution and its trusted fixed-program commitment
/// through one two-commitment WHIR continuation.
#[allow(clippy::too_many_arguments)]
pub fn verify_execution_with_two_commitment_whir(
    bytecode: &Bytecode,
    public_input: &[F; PUBLIC_INPUT_LEN],
    proof: Proof<F>,
    profile: &WhirExecutionProfile,
    hash_profile: ProofHashProfile,
    public_memory_region: Option<&PublicMemoryRegion>,
    two_commitment_input: TwoCommitmentWhirVerifierInput,
) -> Result<(ProofVerificationDetails, RawProof<F>), ProofError> {
    verify_execution_with_fixed_programs(
        bytecode,
        public_input,
        proof,
        profile,
        hash_profile,
        public_memory_region,
        two_commitment_input,
        false,
    )
}

/// Verify the experimental grouped LogUp terminal mode against a trusted fixed root.
#[allow(clippy::too_many_arguments)]
pub fn verify_execution_with_grouped_logup(
    bytecode: &Bytecode,
    public_input: &[F; PUBLIC_INPUT_LEN],
    proof: Proof<F>,
    profile: &WhirExecutionProfile,
    hash_profile: ProofHashProfile,
    public_memory_region: Option<&PublicMemoryRegion>,
    two_commitment_input: TwoCommitmentWhirVerifierInput,
) -> Result<(ProofVerificationDetails, RawProof<F>), ProofError> {
    verify_execution_with_fixed_programs(
        bytecode,
        public_input,
        proof,
        profile,
        hash_profile,
        public_memory_region,
        two_commitment_input,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
fn verify_execution_with_fixed_programs(
    bytecode: &Bytecode,
    public_input: &[F; PUBLIC_INPUT_LEN],
    proof: Proof<F>,
    profile: &WhirExecutionProfile,
    hash_profile: ProofHashProfile,
    public_memory_region: Option<&PublicMemoryRegion>,
    two_commitment_input: TwoCommitmentWhirVerifierInput,
    grouped_logup: bool,
) -> Result<(ProofVerificationDetails, RawProof<F>), ProofError> {
    if grouped_logup && hash_profile != ProofHashProfile::Keccak240 {
        return Err(ProofError::InvalidProof);
    }
    profile
        .validate_for_hash(hash_profile)
        .map_err(|_| ProofError::InvalidProof)?;
    two_commitment_input.validate().map_err(|_| ProofError::InvalidProof)?;
    let public_memory_region = public_memory_region.ok_or(ProofError::InvalidProof)?;
    crate::profile::validate_two_commitment_public_memory_binding(
        &public_memory_region.values,
        &two_commitment_input.secondary_statements,
        &two_commitment_input.secondary_statement_public_memory_bindings,
    )
    .map_err(|_| ProofError::InvalidProof)?;
    verify_execution_inner(
        bytecode,
        public_input,
        proof,
        Some(profile),
        hash_profile,
        Some(public_memory_region),
        Some(two_commitment_input),
        grouped_logup,
    )
}

fn verify_execution_inner(
    bytecode: &Bytecode,
    public_input: &[F; PUBLIC_INPUT_LEN],
    proof: Proof<F>,
    profile: Option<&WhirExecutionProfile>,
    hash_profile: ProofHashProfile,
    public_memory_region: Option<&PublicMemoryRegion>,
    two_commitment_input: Option<TwoCommitmentWhirVerifierInput>,
    grouped_logup: bool,
) -> Result<(ProofVerificationDetails, RawProof<F>), ProofError> {
    let zk_whir = profile.is_some_and(|profile| profile.zk_whir);
    let zk_piop = profile.is_some_and(|profile| profile.zk_piop);
    if zk_whir && (two_commitment_input.is_some() || grouped_logup || hash_profile != ProofHashProfile::Poseidon1) {
        return Err(ProofError::InvalidProof);
    }
    if let Some(region) = public_memory_region {
        region.validate().map_err(|_| ProofError::InvalidProof)?;
    }
    if bytecode.log_size() > MAX_BYTECODE_LOG_SIZE {
        return Err(ProofError::TooBigBytecode {
            current_log_size: bytecode.log_size(),
            max_log_size: MAX_BYTECODE_LOG_SIZE,
        });
    }
    let cap = match (&two_commitment_input, profile) {
        (Some(input), Some(profile)) => crate::profile::two_commitment_fiat_shamir_domain_sep(
            profile,
            bytecode,
            input.secondary_num_variables,
            input.secondary_actual_data_len,
            &input.secondary_statements,
            &input.secondary_statement_public_memory_bindings,
            &input.execution_bytecode_point_prefix,
            input.two_commitment_batching_pow_bits,
        ),
        (Some(_), None) => return Err(ProofError::InvalidProof),
        (None, profile) => profile.map_or_else(
            || fiat_shamir_domain_sep(bytecode),
            |profile| profile.fiat_shamir_domain_sep(bytecode),
        ),
    };
    let mut verifier_state =
        VerifierState::<EF, _>::new_with_hash_profile(proof, get_poseidon16().clone(), cap, hash_profile)?;
    if grouped_logup {
        verifier_state.observe_scalars(&crate::grouped_logup_mode_observation());
    }
    if zk_whir {
        verifier_state.observe_scalars(&crate::zk_whir_mode_observation());
    }
    if zk_piop {
        verifier_state.observe_scalars(&crate::zk_piop_mode_observation());
    }
    verifier_state.observe_scalars(public_input);
    if let Some(region) = public_memory_region {
        verifier_state.observe_scalars(&region.transcript_header());
        verifier_state.observe_scalars(&region.values);
    }
    if let Some(input) = &two_commitment_input {
        verifier_state.observe_scalars(&two_commitment_statement_observation(&input.secondary_statements));
    }
    let dims = verifier_state
        .next_base_scalars_vec(2 + N_TABLES)?
        .into_iter()
        .map(|x| x.to_usize())
        .collect::<Vec<_>>();
    let log_inv_rate = dims[0];
    let log_memory = dims[1];
    let table_n_vars: BTreeMap<Table, VarCount> = (0..N_TABLES).map(|i| (ALL_TABLES[i], dims[i + 2])).collect();
    if let Some(profile) = profile {
        if profile.log_inv_rate != log_inv_rate {
            return Err(ProofError::InvalidProof);
        }
    } else {
        check_rate(log_inv_rate)?;
    }
    let whir_config = profile.map_or_else(|| default_whir_config(log_inv_rate), WhirExecutionProfile::whir_config);
    for (table, &log_n_rows) in &table_n_vars {
        if log_n_rows < MIN_LOG_N_ROWS_PER_TABLE {
            return Err(ProofError::InvalidProof);
        }
        let log_limit = max_log_n_rows_per_table(table);
        if log_n_rows > log_limit {
            return Err(TooBigTableError {
                table_name: table.name(),
                log_n_rows,
                log_limit,
            }
            .into());
        }
    }
    // check memory is bigger than any other table
    if log_memory < (*table_n_vars.values().max().unwrap()).max(bytecode.log_size()) {
        return Err(ProofError::InvalidProof);
    }

    if !(MIN_LOG_MEMORY_SIZE..=MAX_LOG_MEMORY_SIZE).contains(&log_memory) {
        return Err(ProofError::InvalidProof);
    }
    if let Some(region) = public_memory_region {
        region
            .validate_for_memory_len(1usize << log_memory)
            .map_err(|_| ProofError::InvalidProof)?;
    }

    if bytecode.log_size() < MIN_BYTECODE_LOG_SIZE {
        return Err(ProofError::InvalidProof);
    }

    let pad_cells = if zk_piop {
        zk_pad_cells(log_memory, bytecode.log_size(), &table_n_vars)
    } else {
        0
    };
    if let Some(profile) = profile {
        let max_height = table_n_vars.values().copied().max().unwrap().max(bytecode.log_size());
        let entries = 2 * (1 << log_memory)
            + (1 << max_height)
            + table_n_vars
                .iter()
                .map(|(table, height)| table.n_columns() * (1 << height))
                .sum::<usize>();
        profile
            .validate_for_n_vars(log2_ceil_usize(entries + pad_cells))
            .map_err(|_| ProofError::InvalidProof)?;
    }
    let (parsed_commitment, secondary_commitment) = if zk_whir {
        // The hiding commitment is a root alone.
        let parsed_commitment = stacked_pcs_parse_commitment_without_ood(
            &whir_config,
            &mut verifier_state,
            log_memory,
            bytecode.log_size(),
            &table_n_vars,
        )?;
        (parsed_commitment, None)
    } else if let Some(input) = &two_commitment_input {
        let parsed_commitment = stacked_pcs_parse_commitment_without_ood(
            &whir_config,
            &mut verifier_state,
            log_memory,
            bytecode.log_size(),
            &table_n_vars,
        )?;
        if parsed_commitment.num_variables != input.secondary_num_variables {
            return Err(ProofError::InvalidProof);
        }
        let secondary_commitment = WhirConfig::new(&whir_config, input.secondary_num_variables)
            .parse_commitment_without_ood::<F>(&mut verifier_state)?;
        if secondary_commitment.root != input.expected_secondary_root {
            return Err(ProofError::InvalidProof);
        }
        (parsed_commitment, Some(secondary_commitment))
    } else {
        (
            stacked_pcs_parse_commitment(
                &whir_config,
                &mut verifier_state,
                log_memory,
                bytecode.log_size(),
                &table_n_vars,
            )?,
            None,
        )
    };

    // Pads: the last cells of the committed polynomial, which then may need a variable more.
    let mut parsed_commitment = parsed_commitment;
    let mut pad_zeta = vec![];
    if zk_piop {
        let entries = (2 << log_memory)
            + (1 << bytecode.log_size().max(*table_n_vars.values().max().unwrap()))
            + table_n_vars.iter().map(|(table, height)| table.n_columns() << height).sum::<usize>();
        parsed_commitment.num_variables = log2_ceil_usize(entries + pad_cells);
        pad_zeta = verifier_state.sample_vec(ZK_PAD_VARS);
        verifier_state.duplex();
    }

    let logup_c = verifier_state.sample();
    verifier_state.duplex();
    let logup_alphas = verifier_state.sample_vec(LOG_MAX_BUS_WIDTH);
    let logup_alphas_eq_poly = eval_eq_sequential(&logup_alphas);

    if grouped_logup {
        let whir = WhirConfig::new(&whir_config, parsed_commitment.num_variables);
        let details = crate::grouped_execution::verify_grouped_tail(
            &mut verifier_state,
            &whir,
            parsed_commitment,
            secondary_commitment.ok_or(ProofError::InvalidProof)?,
            two_commitment_input.ok_or(ProofError::InvalidProof)?,
            bytecode,
            public_input,
            public_memory_region,
            log_memory,
            &table_n_vars,
            logup_c,
            &logup_alphas,
        )?;
        verifier_state.check_fully_consumed()?;
        return Ok((details, verifier_state.into_raw_proof()));
    }

    // From here to the opening the transcript may be masked: what LogUp and the AIR sumcheck send.
    let mut zkv = ZkVerifier::new(&mut verifier_state);
    let bytecode_multilinear = bytecode.instructions_multilinear();
    #[rustfmt::skip]
    let logup_forms = if zk_piop {
        Some(verify_generic_logup_zk(&mut zkv, logup_c, &logup_alphas, &logup_alphas_eq_poly, log_memory, bytecode_multilinear, &table_n_vars)?)
    } else {
        None
    };
    #[rustfmt::skip]
    let logup_statements = match &logup_forms {
        // the values sent, each its evaluation plus a pad
        Some(forms) => forms.map(|form| form.constant),
        None => verify_generic_logup(&mut *zkv.fs, logup_c, &logup_alphas, &logup_alphas_eq_poly, log_memory, bytecode_multilinear, &table_n_vars)?,
    };
    let gkr_point = &logup_statements.gkr_point;
    let mut committed_statements: CommittedStatements = Default::default();
    for table in ALL_TABLES {
        let log_n = table_n_vars[&table];
        committed_statements.insert(
            table,
            vec![(
                MultilinearPoint(from_end(gkr_point, log_n).to_vec()),
                logup_statements.columns_values[&table].clone(),
                BTreeMap::new(),
            )],
        );
    }

    let air_alpha = zkv.fs.sample();
    let air_alpha_powers: Vec<EF> = air_alpha.powers().collect_n(total_air_constraints());
    let max_full_degree = ALL_TABLES.iter().map(|t| t.degree_air() + 1).max().unwrap();
    let n_max = *table_n_vars.values().max().unwrap();
    #[rustfmt::skip]
    let final_value = |col_evals: &[EF], point: &[EF]| air_final_value(col_evals, &table_n_vars, gkr_point, point, &logup_alphas_eq_poly, &air_alpha_powers);

    let sumcheck_air_point: Vec<EF>;
    let col_evals: Vec<EF>;
    let mut air_forms = None;
    if let Some(logup_forms) = &logup_forms {
        let claim = air_initial_sum(logup_forms, logup_c, &air_alpha_powers);
        let summand;
        (sumcheck_air_point, summand) = zkv.sumcheck(n_max, max_full_degree, &claim)?;
        let n_cols = ALL_TABLES.iter().map(|t| t.n_columns() + t.n_shift_columns()).sum();
        let (forms, image) = zkv.line(n_cols, max_full_degree - 1, |evals| final_value(evals, &sumcheck_air_point))?;
        zkv.assert_zero(Affine::combine([(EF::ONE, &summand), (EF::NEG_ONE, &image)]));
        col_evals = forms.iter().map(|form| form.constant).collect();
        air_forms = Some(forms);
    } else {
        let initial_sum = air_initial_sum(&logup_statements, logup_c, &air_alpha_powers);
        let last = sumcheck_verify(&mut *zkv.fs, n_max, max_full_degree, initial_sum, None)?;
        let mut sent = vec![];
        for table in ALL_TABLES {
            sent.extend(zkv.fs.next_extension_scalars_vec(table.n_columns() + table.n_shift_columns())?);
        }
        if final_value(&sent, &last.point.0) != last.value {
            return Err(ProofError::InvalidProof);
        }
        (sumcheck_air_point, col_evals) = (last.point.0, sent);
    }

    let mut col_offset = 0;
    for table in ALL_TABLES {
        let col_evals = &col_evals[col_offset..][..table.n_columns() + table.n_shift_columns()];
        col_offset += col_evals.len();
        let natural_ordering_point = natural_ordering_point_for_session(&sumcheck_air_point, table_n_vars[&table]);
        macro_rules! split {
            ($t:expr) => {{ columns_evals_flat_and_shift($t, col_evals, &natural_ordering_point) }};
        }
        let claim = delegate_to_inner!(&table => split);
        committed_statements.get_mut(&table).unwrap().push(claim);
    }

    let public_memory_random_point = MultilinearPoint(zkv.fs.sample_vec(log2_strict_usize(public_input.len())));
    let public_memory_eval = public_input.evaluate(&public_memory_random_point);

    let mut previous_statements = vec![
        SparseStatement::new(
            parsed_commitment.num_variables,
            logup_statements.memory_and_acc_point,
            vec![
                SparseValue::new(0, logup_statements.value_memory),
                SparseValue::new(1, logup_statements.value_memory_acc),
            ],
        ),
        SparseStatement::new(
            parsed_commitment.num_variables,
            public_memory_random_point,
            vec![SparseValue::new(0, public_memory_eval)],
        ),
        SparseStatement::new(
            parsed_commitment.num_variables,
            logup_statements.bytecode_and_acc_point,
            vec![SparseValue::new(
                (2 << log_memory) >> bytecode.log_size(),
                logup_statements.value_bytecode_acc,
            )],
        ),
    ];

    if let Some(region) = public_memory_region {
        let point = MultilinearPoint(zkv.fs.sample_vec(region.num_variables()));
        let value = region.values.evaluate(&point);
        previous_statements.push(SparseStatement::new(
            parsed_commitment.num_variables,
            point,
            vec![SparseValue::new(region.selector(), value)],
        ));
    }

    let global = |previous, committed: &CommittedStatements| {
        stacked_pcs_global_statements(
            parsed_commitment.num_variables,
            log_memory,
            bytecode.log_size(),
            bytecode.ending_pc(),
            previous,
            &table_n_vars,
            committed,
        )
    };
    let pad_claim = if let (Some(logup_forms), Some(air_forms)) = (&logup_forms, &air_forms) {
        let previous = previous_statements.clone();
        #[rustfmt::skip]
        let corrections = zk_statement_corrections(logup_forms, air_forms, &sumcheck_air_point, &table_n_vars, previous, global);
        let (covector, target) = zkv.finish();
        debug_assert_eq!(covector.len(), zk_pad_layout(log_memory, bytecode.log_size(), &table_n_vars)[2]);
        let first_cell = (1 << parsed_commitment.num_variables) - pad_cells;
        Some(PadClaim { first_cell, zeta: pad_zeta, covector, target, corrections })
    } else {
        None
    };
    let global_statements_base = global(previous_statements, &committed_statements);

    // sanity check (not necessary for soundness)
    let num_whir_statements = global_statements_base.iter().map(|s| s.values.len()).sum::<usize>();
    assert_eq!(
        num_whir_statements,
        total_whir_statements() + usize::from(public_memory_region.is_some())
    );

    let whir = WhirConfig::new(&whir_config, parsed_commitment.num_variables);
    let mut zk_pad_weights = vec![];
    if zk_whir {
        let n_vars = parsed_commitment.num_variables;
        let point = zk_whir_config(&whir_config, n_vars)
            .map_err(|_| ProofError::InvalidProof)?
            .verify(&mut verifier_state, &parsed_commitment.root, global_statements_base, pad_claim.as_ref())?;
        if let Some(pads) = &pad_claim {
            zk_pad_weights = pads.weights_at(&point, pads.covector.len().next_multiple_of(ZK_PAD_WEIGHTS_ROW));
        }
    } else if let (Some(mut input), Some(secondary_commitment)) = (two_commitment_input, secondary_commitment) {
        let bytecode_evaluation = logup_statements
            .bytecode_evaluation
            .as_ref()
            .ok_or(ProofError::InvalidProof)?;
        let mut point = std::mem::take(&mut input.execution_bytecode_point_prefix);
        point.extend_from_slice(&bytecode_evaluation.point.0);
        if point.len() != parsed_commitment.num_variables {
            return Err(ProofError::InvalidProof);
        }
        input.secondary_statements.push(SparseStatement::dense(
            MultilinearPoint(point),
            bytecode_evaluation.value,
        ));
        whir.verify_two_commitments::<F>(
            &mut verifier_state,
            input.two_commitment_batching_pow_bits,
            &parsed_commitment,
            global_statements_base,
            &secondary_commitment,
            input.secondary_statements,
        )?;
    } else {
        whir.verify(&mut verifier_state, &parsed_commitment, global_statements_base)?;
    }

    let sorted_table_perm: Vec<usize> = sort_tables_by_height(&table_n_vars)
        .into_iter()
        .map(|(t, _)| t.index())
        .collect();
    verifier_state.check_fully_consumed()?;
    Ok((
        ProofVerificationDetails {
            bytecode_evaluation: logup_statements.bytecode_evaluation.unwrap(),
            sorted_table_perm,
            zk_pad_weights,
        },
        verifier_state.into_raw_proof(),
    ))
}

pub(crate) fn back_loaded_table_contribution<EF: KoalaBearExtension>(
    bus_point: &[EF],
    sumcheck_air_point: &[EF],
    natural_ordering_point: &[EF],
    constraint_eval: EF,
) -> EF {
    let n_t = bus_point.len();
    let n_max = sumcheck_air_point.len();
    let suffix_start = n_max - n_t;
    assert_eq!(natural_ordering_point.len(), n_t);
    let eq_val =
        MultilinearPoint(bus_point.to_vec()).eq_poly_outside(&MultilinearPoint(natural_ordering_point.to_vec()));
    let k_t: EF = sumcheck_air_point[..suffix_start].iter().copied().product();
    k_t * eq_val * constraint_eval
}
