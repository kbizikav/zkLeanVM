// Hiding WHIR: an honest proof verifies, and nothing else does.
// ZK_WHIR_NUM_VARIABLES=22 cargo test --release -p whir --test zk_whir -- --nocapture

use std::time::Instant;

use fiat_shamir::{ProverState, VerifierState};
use field::{Field, PrimeCharacteristicRing, TwoAdicField};
use koala_bear::{KoalaBear, QuinticExtensionFieldKB, default_koalabear_poseidon1_16};
use poly::*;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use whir::*;

type F = KoalaBear;
type EF = QuinticExtensionFieldKB;

fn builder(log_inv_rate: usize) -> WhirConfigBuilder {
    // The application layer's profile (prover/profiles/upstream_100.json, "direct").
    WhirConfigBuilder {
        security_level: 100,
        max_num_variables_to_send_coeffs: 5,
        pow_bits: 12, // the profile grinds 22 bits; fewer here to keep the test quick
        folding_factor: FoldingFactor::new(6, 4),
        soundness_type: SecurityAssumption::JohnsonBound,
        starting_log_inv_rate: log_inv_rate,
        rs_domain_initial_reduction_factor: 2,
    }
}

/// A statement of every kind the prover's callers use: dense, with selectors, a single value,
/// and the next-row weight.
fn statement(polynomial: &[F], num_variables: usize, rng: &mut StdRng) -> Vec<SparseStatement<EF>> {
    let mut statement = Vec::new();
    for selector_vars in [0, 1, 3, num_variables / 2, num_variables] {
        let point = MultilinearPoint((selector_vars..num_variables).map(|_| rng.random::<EF>()).collect());
        let mut selectors: Vec<usize> = (0..3).map(|_| rng.random_range(0..1usize << selector_vars)).collect();
        selectors.dedup();
        let values = selectors
            .iter()
            .map(|&selector| SparseValue::new(selector, polynomial.evaluate_sparse(selector, &point)))
            .collect();
        statement.push(SparseStatement::new(num_variables, point, values));
    }
    // next-row weight on the second half of the hypercube
    let point: Vec<EF> = (1..num_variables).map(|_| rng.random()).collect();
    let weights = matrix_next_mle_folded(&point);
    let half = &polynomial[polynomial.len() / 2..];
    let value: EF = half.iter().zip(weights.iter()).map(|(&p, &w)| w * p).sum();
    statement.push(SparseStatement::new_next(
        num_variables,
        MultilinearPoint(point),
        vec![SparseValue::new(1, value)],
    ));
    statement
}

fn run(num_variables: usize, log_inv_rate: usize) {
    let poseidon16 = default_koalabear_poseidon1_16();
    let config = ZkWhirConfig::<EF>::new(&builder(log_inv_rate), num_variables, 3, 3).unwrap();
    let mut rng = StdRng::seed_from_u64(num_variables as u64);
    let polynomial: Vec<F> = (0..1 << num_variables).map(|_| rng.random()).collect();
    let statement = statement(&polynomial, num_variables, &mut rng);
    precompute_dft_twiddles::<F>(1 << F::TWO_ADICITY);

    // Pads: the last 64 cells, 8 by 8 at `zeta`. A claim on them with a covector of its own,
    // and the first statement's first value shifted by a multiple of pad 5.
    let zeta: Vec<EF> = (0..3).map(|_| rng.random()).collect();
    let first_cell = polynomial.len() - 64;
    let pad_values: Vec<EF> =
        polynomial[first_cell..].chunks(8).map(|cells| cells.evaluate(&MultilinearPoint(zeta.clone()))).collect();
    let covector: Vec<EF> = (0..8).map(|_| rng.random()).collect();
    let shift: EF = rng.random();
    let mut statement = statement;
    statement[0].values[0].value += shift * pad_values[5];
    let mut corrections = vec![None; statement.iter().map(|s| s.values.len()).sum()];
    corrections[0] = Some((5, shift));
    let pads = PadClaim {
        first_cell,
        zeta,
        target: covector.iter().zip(&pad_values).map(|(&c, &pad)| c * pad).sum(),
        covector,
        corrections,
    };

    let mut prover_state = ProverState::new(poseidon16.clone(), Default::default());
    let time = Instant::now();
    let witness = config.commit(&mut prover_state, &polynomial, &mut rng);
    let commit = time.elapsed();
    let time = Instant::now();
    config.prove(&mut prover_state, statement.clone(), Some(&pads), witness, &polynomial, &mut rng);
    let open = time.elapsed();
    let proof = prover_state.into_proof();
    println!(
        "{num_variables} variables, rate 1/{}: commit {} ms, open {} ms, proof {:.1} KiB, queries {:?} then {}, {} per mask",
        1 << log_inv_rate,
        commit.as_millis(),
        open.as_millis(),
        proof.proof_size_fe() as f64 * F::bits() as f64 / 8.0 / 1024.0,
        config.whir.round_parameters.iter().map(|r| r.num_queries).collect::<Vec<_>>(),
        config.whir.final_queries,
        config.mask_queries,
    );

    let verify = |statement: Vec<SparseStatement<EF>>, wrong_root: bool| {
        let mut verifier_state = VerifierState::<EF, _>::new(proof.clone(), poseidon16.clone(), Default::default())?;
        let mut root = config.parse_commitment(&mut verifier_state)?;
        if wrong_root {
            root[0] += F::ONE;
        }
        config.verify(&mut verifier_state, &root, statement, Some(&pads))
    };
    for wrong in [
        PadClaim { target: pads.target + EF::ONE, ..pads.clone() },
        PadClaim { corrections: vec![None; pads.corrections.len()], ..pads.clone() },
    ] {
        let mut verifier_state = VerifierState::<EF, _>::new(proof.clone(), poseidon16.clone(), Default::default()).unwrap();
        let root = config.parse_commitment(&mut verifier_state).unwrap();
        assert!(config.verify(&mut verifier_state, &root, statement.clone(), Some(&wrong)).is_err(), "another pad claim");
    }
    verify(statement.clone(), false).unwrap();
    assert!(verify(statement.clone(), true).is_err(), "another commitment");
    for i in 0..statement.len() {
        let mut wrong = statement.clone();
        wrong[i].values[0].value += EF::ONE;
        assert!(verify(wrong, false).is_err(), "statement {i}: another value");
        let mut wrong = statement.clone();
        if let Some(coordinate) = wrong[i].point.0.first_mut() {
            *coordinate += EF::ONE;
            assert!(verify(wrong, false).is_err(), "statement {i}: another point");
        }
    }
    let mut wrong = statement.clone();
    wrong.pop();
    assert!(verify(wrong, false).is_err(), "a shorter statement");
}

#[test]
fn zk_whir_round_trip() {
    if let Some(num_variables) = std::env::var("ZK_WHIR_NUM_VARIABLES").ok().and_then(|s| s.parse().ok()) {
        return run(num_variables, 1);
    }
    // The blinding coefficients need room beside the message: small polynomials at a low rate.
    // In every case the last columns are shorter than their blinding coefficients.
    for (num_variables, log_inv_rate) in [(14, 3), (16, 2), (18, 1)] {
        run(num_variables, log_inv_rate);
    }
    assert!(ZkWhirConfig::<EF>::new(&builder(1), 12, 3, 3).is_err(), "too small for its blinding");
}
