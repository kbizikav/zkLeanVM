#![cfg_attr(not(test), allow(unused_crate_dependencies))]

use std::fmt::Display;

mod grouped_execution;
mod profile;
pub use grouped_execution::{GROUPED_BATCHING_POW_BITS, grouped_logup_mode_observation};
pub mod prove_execution;
mod public_memory;
pub use profile::{
    TWO_COMMITMENT_WHIR_BATCHING_POW_BITS, TWO_COMMITMENT_WHIR_MODE_TAG, TWO_COMMITMENT_WHIR_STATEMENT_TAG,
    TwoCommitmentWhirPreprocessedCommitment, TwoCommitmentWhirProverInput, TwoCommitmentWhirStatementBinding,
    TwoCommitmentWhirVerifierInput, WhirExecutionProfile, two_commitment_fiat_shamir_domain_sep,
    two_commitment_fiat_shamir_static_descriptor, two_commitment_statement_observation,
};
pub use public_memory::PublicMemoryRegion;
mod trace_gen;
pub mod verify_execution;

use backend::*;
use lean_vm::*;
use std::collections::BTreeMap;
use sub_protocols::*;
#[cfg(test)]
mod test_zkvm;

pub use trace_gen::{ExecutionTrace, get_execution_trace};

// Right now, hash digests = 8 koala-bear (p = 2^31 - 2^24 + 1, i.e. ≈ 31 bits per field element)
pub const SECURITY_BITS: usize = 121;

pub const GRINDING_BITS: usize = 16;
pub const MAX_NUM_VARIABLES_TO_SEND_COEFFS: usize = 8;
pub const WHIR_INITIAL_FOLDING_FACTOR: usize = 9;
pub const WHIR_SUBSEQUENT_FOLDING_FACTOR: usize = 5;
pub const RS_DOMAIN_INITIAL_REDUCTION_FACTOR: usize = 5;

pub const SNARK_DOMAIN_SEP: [F; 8] = F::new_array([
    130704175, 1303721200, 493664240, 1035493700, 2063844858, 1410214009, 1938905908, 1696767928,
]);

pub fn fiat_shamir_domain_sep(bytecode: &Bytecode) -> [F; 8] {
    poseidon16_compress_pair(bytecode.hash(), &SNARK_DOMAIN_SEP)
}

/// Hiding WHIR opening (`whir::ZkWhirConfig`): coefficients of a sumcheck mask, and the rate
/// of the mask codes.
pub const ZK_WHIR_ELL: usize = 3;
pub const ZK_WHIR_MASK_LOG_INV_RATE: usize = 6;

/// Version, mask length and mask rate are part of the mode.
pub fn zk_whir_mode_observation() -> [F; 8] {
    [0x5a4b_5731, ZK_WHIR_ELL, ZK_WHIR_MASK_LOG_INV_RATE, 0, 0, 0, 0, 0].map(F::from_usize)
}

/// A pad is the multilinear extension of `2^ZK_PAD_VARS` cells: more cells than the extension
/// field has dimensions, so that a pad is uniform in it.
pub const ZK_PAD_VARS: usize = 3;

/// The recursive verifier checks the pad weights it is given in rows of this many.
pub const ZK_PAD_WEIGHTS_ROW: usize = 32;

pub fn zk_piop_mode_observation() -> [F; 8] {
    [0x5a4b_5032, ZK_PAD_VARS, 0, 0, 0, 0, 0, 0].map(F::from_usize)
}

/// The pads a masked proof spends at these sizes, in order: the index of the first LogUp
/// value's pad, of the AIR sumcheck's first, and their number.
pub fn zk_pad_layout(log_memory: usize, log_bytecode: usize, table_n_vars: &BTreeMap<Table, VarCount>) -> [usize; 3] {
    let gkr_vars = compute_total_logup_log_size(log_memory, log_bytecode, &sort_tables_by_height(table_n_vars));
    // the top layer on a line, then per layer: a mask of degree 3 per round, a line of 4 and its 2 coefficients
    let gkr = (3 << N_VARS_TO_SEND_GKR_COEFFS) + (N_VARS_TO_SEND_GKR_COEFFS..gkr_vars).map(|n| 4 * n + 6).sum::<usize>();
    // two memory values and a bytecode one, then per bus its two values or the columns it is first to read
    let sealed = |table: &Table| {
        let mut seen = std::collections::BTreeSet::new();
        let values = |bus: BusInteraction| match bus.multiplicity {
            BusMultiplicity::Column(_) => 2,
            BusMultiplicity::One => bus.data.iter().filter(|e| e.column().is_some_and(|col| seen.insert(col))).count(),
        };
        table.bus_interactions().into_iter().map(values).sum::<usize>()
    };
    let air = gkr + 3 + ALL_TABLES.iter().map(sealed).sum::<usize>();
    let degree = ALL_TABLES.iter().map(|t| t.degree_air() + 1).max().unwrap();
    let columns = ALL_TABLES.iter().map(|t| t.n_columns() + t.n_shift_columns()).sum::<usize>();
    // a mask per round, then the column evaluations on a line
    [gkr, air, air + table_n_vars.values().max().unwrap() * (degree + 1) + columns + degree - 1]
}

/// Size of the pad region, the last cells of the stacked polynomial.
pub fn zk_pad_cells(log_memory: usize, log_bytecode: usize, table_n_vars: &BTreeMap<Table, VarCount>) -> usize {
    (zk_pad_layout(log_memory, log_bytecode, table_n_vars)[2] << ZK_PAD_VARS).next_power_of_two()
}

/// The commitment dimension and the number of cells reserved for masking.
pub fn stacked_dimensions(
    log_memory: usize,
    log_bytecode: usize,
    heights: &BTreeMap<Table, VarCount>,
    masked: bool,
) -> (usize, usize) {
    let pads = if masked {
        zk_pad_cells(log_memory, log_bytecode, heights)
    } else {
        0
    };
    (compute_stacked_n_vars(log_memory, log_bytecode, heights, pads), pads)
}

/// The sum the AIR sumcheck proves: the bus claims LogUp leaves, batched.
pub(crate) fn air_initial_sum<V: LinearValue<EF>>(
    logup: &GenericLogupStatements<V>,
    logup_c: EF,
    air_alpha_powers: &[EF],
) -> V {
    let mut sum = V::constant(EF::ZERO);
    let mut alpha_offset = 0;
    for table in ALL_TABLES {
        let sign = match table.bus_interactions()[0].direction {
            BusDirection::Pull => EF::NEG_ONE,
            BusDirection::Push => EF::ONE,
        };
        sum.add_scaled(air_alpha_powers[alpha_offset] * sign, &logup.bus_numerators_values[&table]);
        sum.add_scaled(air_alpha_powers[alpha_offset + 1] * logup_c, &V::constant(EF::ONE));
        sum.add_scaled(-air_alpha_powers[alpha_offset + 1], &logup.bus_denominators_values[&table]);
        alpha_offset += table.n_constraints();
    }
    sum
}

/// The AIR sumcheck's summand at its last point, from the column evaluations of every table
/// (in table order, each its columns then its shifted columns).
pub(crate) fn air_final_value(
    col_evals: &[EF],
    table_n_vars: &BTreeMap<Table, VarCount>,
    gkr_point: &[EF],
    air_point: &[EF],
    logup_alphas_eq_poly: &[EF],
    air_alpha_powers: &[EF],
) -> EF {
    let mut value = EF::ZERO;
    let (mut alpha_offset, mut col_offset) = (0, 0);
    for table in ALL_TABLES {
        let evals = col_evals[col_offset..][..table.n_columns() + table.n_shift_columns()].to_vec();
        let alphas = air_alpha_powers[alpha_offset..][..table.n_constraints()].to_vec();
        let extra_data = ExtraDataForBuses::new(logup_alphas_eq_poly, alphas);
        macro_rules! eval_constraint {
            ($t:expr) => {{ <_ as SumcheckComputation<EF>>::eval_extension($t, &evals, &extra_data) }};
        }
        let constraint_eval = delegate_to_inner!(&table => eval_constraint);
        let log_n = table_n_vars[&table];
        value += verify_execution::back_loaded_table_contribution(
            from_end(gkr_point, log_n),
            air_point,
            &natural_ordering_point_for_session(air_point, log_n),
            constraint_eval,
        );
        alpha_offset += table.n_constraints();
        col_offset += evals.len();
    }
    value
}

/// A masked proof's statement has public values; each stands for an evaluation plus a multiple
/// of one pad. To learn which pad, per value of the global statement, the statement is built
/// (`global`) a second time, from tags in place of the values.
pub(crate) fn zk_statement_corrections(
    logup: &GenericLogupStatements<Affine<EF>>,
    air_forms: &[Affine<EF>],
    air_point: &[EF],
    table_n_vars: &BTreeMap<Table, VarCount>,
    mut previous: Vec<SparseStatement<EF>>,
    global: impl FnOnce(Vec<SparseStatement<EF>>, &CommittedStatements) -> Vec<SparseStatement<EF>>,
) -> Vec<Option<(usize, EF)>> {
    // A tag is not in the base field, which the constants a statement adds are.
    let mut tagged: Vec<(usize, EF)> = vec![];
    let mut tag = |form: &Affine<EF>| {
        let &[(pad, coeff)] = &form.pads[..] else {
            unreachable!("a statement value hides behind one pad")
        };
        tagged.push((pad, -coeff));
        EF::from_basis_coefficients_fn(|i| F::from_usize(if i == 1 { tagged.len() } else { 0 }))
    };
    previous.iter_mut().flat_map(|statement| &mut statement.values).for_each(|value| value.value = EF::ZERO);
    previous[0].values[0].value = tag(&logup.value_memory);
    previous[0].values[1].value = tag(&logup.value_memory_acc);
    previous[2].values[0].value = tag(&logup.value_bytecode_acc);

    let mut committed: CommittedStatements = Default::default();
    let mut col_offset = 0;
    for table in ALL_TABLES {
        let log_n = table_n_vars[&table];
        let lookups = logup.columns_values[&table].iter().map(|(column, form)| (*column, tag(form))).collect();
        let n_cols = table.n_columns() + table.n_shift_columns();
        let tags: Vec<EF> = air_forms[col_offset..][..n_cols].iter().map(&mut tag).collect();
        col_offset += n_cols;
        let point = natural_ordering_point_for_session(air_point, log_n);
        macro_rules! split {
            ($t:expr) => {{ columns_evals_flat_and_shift($t, &tags, &point) }};
        }
        let air = delegate_to_inner!(&table => split);
        committed.insert(table, vec![(MultilinearPoint(vec![]), lookups, BTreeMap::new()), air]);
    }
    let statements = global(previous, &committed);
    let values = statements.iter().flat_map(|statement| &statement.values);
    values
        .map(|value| {
            let tag = BasedVectorSpace::<F>::as_basis_coefficients_slice(&value.value)[1].to_usize();
            (tag > 0).then(|| tagged[tag - 1])
        })
        .collect()
}

/// The hiding opening of a stacked polynomial with `n_vars` variables.
pub fn zk_whir_config(builder: &WhirConfigBuilder, n_vars: usize) -> Result<ZkWhirConfig<EF>, &'static str> {
    ZkWhirConfig::new(builder, n_vars, ZK_WHIR_ELL, ZK_WHIR_MASK_LOG_INV_RATE)
}

pub fn default_whir_config(starting_log_inv_rate: usize) -> WhirConfigBuilder {
    assert!(0 < starting_log_inv_rate);
    assert!(starting_log_inv_rate <= MAX_WHIR_LOG_INV_RATE);
    WhirConfigBuilder {
        folding_factor: FoldingFactor::new(WHIR_INITIAL_FOLDING_FACTOR, WHIR_SUBSEQUENT_FOLDING_FACTOR),
        soundness_type: if cfg!(feature = "prox-gaps-conjecture") {
            SecurityAssumption::CapacityBound // TODO update formula with State of the Art Conjecture
        } else {
            SecurityAssumption::JohnsonBound
        },
        pow_bits: GRINDING_BITS,
        max_num_variables_to_send_coeffs: MAX_NUM_VARIABLES_TO_SEND_COEFFS,
        rs_domain_initial_reduction_factor: RS_DOMAIN_INITIAL_REDUCTION_FACTOR,
        security_level: SECURITY_BITS,
        starting_log_inv_rate,
    }
}

pub(crate) fn check_rate(log_inv_rate: usize) -> Result<(), ProofError> {
    if (MIN_WHIR_LOG_INV_RATE..=MAX_WHIR_LOG_INV_RATE).contains(&log_inv_rate) {
        Ok(())
    } else {
        Err(ProofError::InvalidRate)
    }
}

#[derive(Debug, Clone)]
pub enum ProverError {
    TooBigTable(TooBigTableError),
    Runner(RunnerError),
    InvalidRate,
    InvalidGroupedLogup(&'static str),
    InvalidWhirProfile(&'static str),
    InvalidPublicMemory(&'static str),
    InvalidTwoCommitmentWhir(&'static str),
}

impl From<TooBigTableError> for ProverError {
    fn from(err: TooBigTableError) -> Self {
        Self::TooBigTable(err)
    }
}

impl From<RunnerError> for ProverError {
    fn from(err: RunnerError) -> Self {
        Self::Runner(err)
    }
}

impl Display for ProverError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TooBigTable(e) => write!(f, "{}", e),
            Self::Runner(e) => write!(f, "{}", e),
            Self::InvalidWhirProfile(reason) => {
                write!(f, "Invalid WHIR execution profile: {reason}")
            }
            Self::InvalidPublicMemory(reason) => {
                write!(f, "Invalid public memory region: {reason}")
            }
            Self::InvalidTwoCommitmentWhir(reason) => {
                write!(f, "Invalid two-commitment WHIR input: {reason}")
            }
            Self::InvalidGroupedLogup(reason) => write!(f, "Invalid grouped LogUp input: {reason}"),
            Self::InvalidRate => write!(
                f,
                "LeanVM supports rate 1/2, 1/4, 1/8 and 1/16 (log_inv_rate in {{1, 2, 3, 4}})"
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use backend::{PrimeCharacteristicRing, default_koalabear_poseidon1_16, hash_slice_rtl, poseidon16_compress_pair};
    use lean_vm::F;
    use xmss_aggregation::{get_aggregation_bytecode, init_aggregation_bytecode};

    #[test]
    fn compute_snark_domain_sep() {
        init_aggregation_bytecode();
        let recursion_bytecode_hash = get_aggregation_bytecode().hash();
        let name_fe = "leanVM-0.6.0"
            .as_bytes()
            .iter()
            .map(|b| F::from_u8(*b))
            .collect::<Vec<_>>();
        let mut prefix_free_name_fe = vec![F::ZERO; 8];
        let len = name_fe.len();
        prefix_free_name_fe.extend(name_fe);
        while prefix_free_name_fe.len() % 8 != 7 {
            prefix_free_name_fe.push(F::ZERO);
        }
        prefix_free_name_fe.push(F::from_u64(len as u64));
        let comp = default_koalabear_poseidon1_16();
        let name_hash = hash_slice_rtl::<_, _, _, 8, 8>(&comp, &prefix_free_name_fe);

        // We incorporate the recursion program hash, containing all the verifier logic, into fiat shamir domain separator
        // (likely not necessary but why not, is there a cleaner approach?)
        let domain_sep = poseidon16_compress_pair(&name_hash, recursion_bytecode_hash);

        println!("Computed SNARK_DOMAIN_SEP: {:?}", domain_sep); // We dont assert equality here to avoid the pain of having to update the hardcoded SNARK_DOMAIN_SEP every time we change the recursion program
    }
}
