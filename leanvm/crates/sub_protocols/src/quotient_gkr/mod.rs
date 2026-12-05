use backend::*;
use tracing::instrument;

use crate::{
    Affine, N_VARS_TO_SEND_GKR_COEFFS, ZkProver, ZkVerifier,
    quotient_gkr::{
        layers::LayerStorage,
        sumcheck_utils::{
            even_odd_split, quotient_sumcheck_prove_packed_br_base_in_place, quotient_sumcheck_prove_reduced_initial,
            run_phase1_sumcheck, run_phase2_sumcheck,
        },
    },
};

mod layers;
mod sumcheck_utils;

// GKR for Σ nᵢ/dᵢ
// Folding = 'right to left' (LSB first)  (x_0 = MSB, x_{L-1} = LSB)
// Phase 1 keeps data chunk-bit-reversed at chunk_log  and
// packed — a natural-LSB fold becomes a fold at the chunk-MSB, which stays
// above SIMD-lane while chunk_log > w (w = log(SIMD lane)). Once chunk_log
// drops to w we unpack and continue naturally.
//
// In this file, "br" means "bit reverse"

pub const ENDIANNESS_PIVOT_GKR: usize = 12;

/// How the prover sends what the verifier reads: in the clear, or masked.
trait GkrChannel<EF: KoalaBearExtension> {
    type Fs: FSProver<EF>;
    /// A claimed evaluation of a layer.
    type Claim;
    /// What is known of the sum of the quotients.
    type Sum;

    /// Sends the top layer; returns a random point of it and the claims there.
    fn top(&mut self, nums: &[EF], dens: &[EF]) -> (Self::Sum, MultilinearPoint<EF>, Self::Claim, Self::Claim);

    /// One layer: `run` is its sumcheck, given the batching challenge and the sum to prove,
    /// and returns the challenges and the four evaluations of the layer below.
    fn layer(
        &mut self,
        point: &MultilinearPoint<EF>,
        num: &Self::Claim,
        den: &Self::Claim,
        run: impl FnOnce(&mut Self::Fs, EF, EF) -> (Vec<EF>, [EF; 4]),
    ) -> (MultilinearPoint<EF>, Self::Claim, Self::Claim);
}

struct Clear<'a, P>(&'a mut P);

impl<EF: KoalaBearExtension, P: FSProver<EF>> GkrChannel<EF> for Clear<'_, P> {
    type Fs = P;
    type Claim = EF;
    type Sum = EF;

    fn top(&mut self, nums: &[EF], dens: &[EF]) -> (EF, MultilinearPoint<EF>, EF, EF) {
        self.0.add_extension_scalars(nums);
        self.0.add_extension_scalars(dens);
        let quotient = compute_quotient(nums, dens).expect("prover produced a zero denominator"); // completeness error, happens with proba arround 1/2^12
        let point = MultilinearPoint(self.0.sample_vec(N_VARS_TO_SEND_GKR_COEFFS));
        let claims = (nums.evaluate(&point), dens.evaluate(&point));
        (quotient, point, claims.0, claims.1)
    }

    fn layer(
        &mut self,
        _point: &MultilinearPoint<EF>,
        num: &EF,
        den: &EF,
        run: impl FnOnce(&mut P, EF, EF) -> (Vec<EF>, [EF; 4]),
    ) -> (MultilinearPoint<EF>, EF, EF) {
        self.0.duplex();
        let alpha = self.0.sample();
        let (mut q_natural, inner_evals) = run(self.0, alpha, *num + alpha * *den);
        self.0.add_extension_scalars(&inner_evals);
        let beta = self.0.sample();
        let [nl_q, nr_q, dl_q, dr_q] = inner_evals;
        let one_minus_beta = EF::ONE - beta;
        q_natural.push(beta);
        (
            MultilinearPoint(q_natural),
            one_minus_beta * nl_q + beta * nr_q,
            one_minus_beta * dl_q + beta * dr_q,
        )
    }
}

/// `sum_i n_i prod_{j != i} d_j`: zero exactly when the quotients sum to zero, for nonzero
/// denominators. `values` is the numerators, then the denominators.
fn top_numerator<EF: Field>(values: &[EF]) -> EF {
    let (nums, dens) = values.split_at(values.len() / 2);
    (0..nums.len())
        .map(|i| nums[i] * (0..dens.len()).filter(|&j| j != i).map(|j| dens[j]).product::<EF>())
        .sum()
}

fn zk_top<EF: KoalaBearExtension>(forms: &[Affine<EF>], point: &MultilinearPoint<EF>) -> (Affine<EF>, Affine<EF>) {
    let weights = eval_eq_sequential(&point.0);
    let (nums, dens) = forms.split_at(forms.len() / 2);
    let at_point = |forms: &[Affine<EF>]| Affine::combine(weights.iter().copied().zip(forms));
    (at_point(nums), at_point(dens))
}

/// The layer's check `summand = eq(point, q) * (alpha d_l d_r + n_l d_r + n_r d_l)` on forms,
/// and the claims on the layer below at `(q, beta)`.
fn zk_layer<EF: KoalaBearExtension>(
    point: &MultilinearPoint<EF>,
    q_natural: &[EF],
    summand: &Affine<EF>,
    inner: &[Affine<EF>],
    constraint: &Affine<EF>,
    beta: EF,
) -> (Affine<EF>, MultilinearPoint<EF>, Affine<EF>, Affine<EF>) {
    let eq = point.eq_poly_outside(&MultilinearPoint(q_natural.to_vec()));
    let check = Affine::combine([(EF::ONE, summand), (-eq, constraint)]);
    let mut next = q_natural.to_vec();
    next.push(beta);
    let at_beta = |l: usize| Affine::combine([(EF::ONE - beta, &inner[l]), (beta, &inner[l + 1])]);
    (check, MultilinearPoint(next), at_beta(0), at_beta(2))
}

fn layer_constraint<EF: Field>(alpha: EF) -> impl Fn(&[EF]) -> EF {
    move |v| alpha * v[2] * v[3] + (v[0] * v[3] + v[1] * v[2])
}

impl<EF: KoalaBearExtension, P: FSProver<EF>> GkrChannel<EF> for ZkProver<'_, EF, P> {
    type Fs = Self;
    type Claim = Affine<EF>;
    /// The form of [`top_numerator`].
    type Sum = Affine<EF>;

    fn top(&mut self, nums: &[EF], dens: &[EF]) -> (Affine<EF>, MultilinearPoint<EF>, Affine<EF>, Affine<EF>) {
        let (forms, numerator) = self.line(&[nums, dens].concat(), nums.len(), top_numerator);
        let point = MultilinearPoint(self.fs.sample_vec(N_VARS_TO_SEND_GKR_COEFFS));
        let (num, den) = zk_top(&forms, &point);
        (numerator, point, num, den)
    }

    fn layer(
        &mut self,
        point: &MultilinearPoint<EF>,
        num: &Affine<EF>,
        den: &Affine<EF>,
        run: impl FnOnce(&mut Self, EF, EF) -> (Vec<EF>, [EF; 4]),
    ) -> (MultilinearPoint<EF>, Affine<EF>, Affine<EF>) {
        self.fs.duplex();
        let alpha: EF = self.fs.sample();
        let claim = Affine::combine([(EF::ONE, num), (alpha, den)]);
        let expected_sum = self.value(&claim);
        let ((q_natural, inner_evals), summand) =
            self.sumcheck(point.len(), 3, &claim, |zk| run(zk, alpha, expected_sum));
        let (inner, constraint) = self.line(&inner_evals, 2, layer_constraint(alpha));
        let beta = self.fs.sample();
        let (check, next_point, next_num, next_den) = zk_layer(point, &q_natural, &summand, &inner, &constraint, beta);
        self.assert_zero(check);
        (next_point, next_num, next_den)
    }
}

#[instrument(skip_all, name = "prove GKR")]
pub fn prove_gkr_quotient<'a, EF: KoalaBearExtension>(
    prover_state: &mut impl FSProver<EF>,
    nums_br: &'a [PFPacking<EF>], // already bit-reversed at `pivot`, ACTIVE prefix only (i.e. length may not be a power of 2)
    dens_br: ArenaVec<EFPacking<EF>>, // same active prefix as `nums_br`
    pivot: usize,
) -> (EF, MultilinearPoint<EF>) {
    let (quotient, point, _, _) = prove_gkr(&mut Clear(prover_state), nums_br, dens_br, pivot);
    (quotient, point)
}

/// [`prove_gkr_quotient`] in zero knowledge. Returns the form of the top layer's numerator
/// (the caller asserts what the sum is), the point, and the forms of the two claims there.
#[instrument(skip_all, name = "prove GKR")]
pub fn prove_gkr_quotient_zk<'a, EF: KoalaBearExtension, P: FSProver<EF>>(
    zk: &mut ZkProver<'_, EF, P>,
    nums_br: &'a [PFPacking<EF>],
    dens_br: ArenaVec<EFPacking<EF>>,
    pivot: usize,
) -> (Affine<EF>, MultilinearPoint<EF>, Affine<EF>, Affine<EF>) {
    prove_gkr(zk, nums_br, dens_br, pivot)
}

fn prove_gkr<'a, EF: KoalaBearExtension, C: GkrChannel<EF>>(
    channel: &mut C,
    nums_br: &'a [PFPacking<EF>],
    dens_br: ArenaVec<EFPacking<EF>>,
    pivot: usize,
) -> (C::Sum, MultilinearPoint<EF>, C::Claim, C::Claim) {
    let w = packing_log_width::<EF>();
    let total_n_vars = log2_ceil_usize(nums_br.len()) + w;
    assert!(total_n_vars > N_VARS_TO_SEND_GKR_COEFFS);
    assert!(pivot > w && total_n_vars > w);
    assert_eq!(nums_br.len(), dens_br.len());

    let initial = LayerStorage::Initial {
        nums: ArenaCow::Borrowed(nums_br),
        dens: ArenaCow::Owned(dens_br),
        chunk_log: pivot,
    };

    // Build layers bottom-up; only even levels are retained.
    let top_level = total_n_vars - N_VARS_TO_SEND_GKR_COEFFS;
    let mut retained_layers: Vec<(usize, LayerStorage<'a, EF>)> = vec![(0, initial)];
    let mut current_level = 0;
    while current_level + 1 < top_level {
        let next_layer = retained_layers.last().unwrap().1.sum_quotients_4_by_4(w);
        current_level += 2;
        retained_layers.push((current_level, next_layer));
    }

    let (top_nums, top_dens) = if current_level == top_level {
        let (top_level, top_layer) = retained_layers.pop().unwrap();
        debug_assert_eq!(top_level, current_level);
        top_layer.materialise_in_full()
    } else {
        debug_assert_eq!(current_level + 1, top_level);
        reduce_layer(&retained_layers.last().unwrap().1, w).materialise_in_full()
    };
    let (sum, mut point, mut claim_num, mut claim_den) = channel.top(&top_nums, &top_dens);

    let mut scratch_layer: Option<LayerStorage<'a, EF>> = None;
    for level in (0..top_level).rev() {
        let next = if level.is_multiple_of(2) {
            let (retained_level, layer) = retained_layers.pop().unwrap();
            debug_assert_eq!(retained_level, level);
            channel.layer(&point, &claim_num, &claim_den, |fs, alpha, expected_sum| {
                prove_gkr_layer(fs, layer, &point, alpha, expected_sum)
            })
        } else {
            let (retained_level, source) = retained_layers.last().unwrap();
            debug_assert_eq!(*retained_level + 1, level);
            if level == 1 {
                let LayerStorage::Initial { nums, dens, chunk_log } = source else {
                    unreachable!()
                };
                channel.layer(&point, &claim_num, &claim_den, |fs, alpha, expected_sum| {
                    quotient_sumcheck_prove_reduced_initial(
                        fs,
                        nums.as_ref(),
                        dens.as_ref(),
                        *chunk_log,
                        &point.0,
                        alpha,
                        expected_sum,
                    )
                })
            } else {
                if let Some(scratch) = &mut scratch_layer {
                    reduce_layer_reusing(source, w, scratch);
                } else {
                    scratch_layer = Some(reduce_layer(source, w));
                }
                let layer = scratch_layer.take().unwrap();
                channel.layer(&point, &claim_num, &claim_den, |fs, alpha, expected_sum| {
                    prove_gkr_layer(fs, layer, &point, alpha, expected_sum)
                })
            }
        };
        (point, claim_num, claim_den) = next;
    }
    debug_assert!(retained_layers.is_empty());

    (sum, point, claim_num, claim_den)
}

fn reduce_layer<'a, EF: KoalaBearExtension>(
    layer: &LayerStorage<'a, EF>,
    packing_log_width: usize,
) -> LayerStorage<'a, EF> {
    if layer.chunk_log() == packing_log_width {
        layer.convert_to_natural().sum_quotients_2_by_2()
    } else {
        layer.sum_quotients_2_by_2()
    }
}

fn reduce_layer_reusing<'a, EF: KoalaBearExtension>(
    layer: &LayerStorage<'a, EF>,
    packing_log_width: usize,
    output: &mut LayerStorage<'a, EF>,
) {
    if layer.chunk_log() == packing_log_width {
        *output = layer.convert_to_natural().sum_quotients_2_by_2();
    } else {
        layer.sum_quotients_2_by_2_reusing(output);
    }
}

/// The sumcheck of one layer; returns the challenges and the evaluations of the layer below.
fn prove_gkr_layer<EF: KoalaBearExtension>(
    prover_state: &mut impl FSProver<EF>,
    layer: LayerStorage<'_, EF>,
    claim_point: &MultilinearPoint<EF>, // K coords, natural order
    alpha: EF,
    expected_sum: EF,
) -> (Vec<EF>, [EF; 4]) {
    match layer {
        LayerStorage::Initial {
            nums,
            dens: ArenaCow::Owned(dens),
            chunk_log,
        } => quotient_sumcheck_prove_packed_br_base_in_place(
            prover_state,
            nums.as_ref(),
            dens,
            chunk_log,
            &claim_point.0,
            alpha,
            expected_sum,
        ),
        LayerStorage::Initial { .. } => unreachable!(),
        LayerStorage::PackedBr { nums, dens, chunk_log } => run_phase1_sumcheck(
            prover_state,
            nums,
            dens,
            chunk_log,
            claim_point.0.to_vec(),
            vec![],
            alpha,
            expected_sum,
            EF::ONE,
            None,
            None,
        ),
        LayerStorage::Natural { nums, dens } => {
            let (num_l, num_r) = even_odd_split(nums.as_ref());
            let (den_l, den_r) = even_odd_split(dens.as_ref());
            run_phase2_sumcheck(
                prover_state,
                num_l,
                num_r,
                den_l,
                den_r,
                claim_point.0.to_vec(),
                vec![],
                alpha,
                expected_sum,
                EF::ONE,
            )
        }
    }
}

fn compute_quotient<EF: KoalaBearExtension>(numerators: &[EF], denominators: &[EF]) -> Option<EF> {
    let mut acc = EF::ZERO;
    for (&n, &d) in numerators.iter().zip(denominators) {
        acc += n * d.try_inverse()?;
    }
    Some(acc)
}

/// [`verify_gkr_quotient`] in zero knowledge: the form of the top layer's numerator, the
/// point, and the forms of the two claims there.
pub fn verify_gkr_quotient_zk<EF: KoalaBearExtension, V: FSVerifier<EF>>(
    zk: &mut ZkVerifier<'_, EF, V>,
    n_vars: usize,
) -> Result<(Affine<EF>, MultilinearPoint<EF>, Affine<EF>, Affine<EF>), ProofError> {
    assert!(n_vars > N_VARS_TO_SEND_GKR_COEFFS);
    let send_len = 1 << N_VARS_TO_SEND_GKR_COEFFS;
    let (forms, numerator) = zk.line(2 * send_len, send_len, top_numerator)?;
    let mut point = MultilinearPoint(zk.fs.sample_vec(N_VARS_TO_SEND_GKR_COEFFS));
    let (mut num, mut den) = zk_top(&forms, &point);
    for n in N_VARS_TO_SEND_GKR_COEFFS..n_vars {
        zk.fs.duplex();
        let alpha: EF = zk.fs.sample();
        let claim = Affine::combine([(EF::ONE, &num), (alpha, &den)]);
        let (mut q_natural, summand) = zk.sumcheck(n, 3, &claim)?;
        q_natural.reverse();
        let (inner, constraint) = zk.line(4, 2, layer_constraint(alpha))?;
        let beta = zk.fs.sample();
        let check;
        (check, point, num, den) = zk_layer(&point, &q_natural, &summand, &inner, &constraint, beta);
        zk.assert_zero(check);
    }
    Ok((numerator, point, num, den))
}

pub fn verify_gkr_quotient<EF: KoalaBearExtension>(
    verifier_state: &mut impl FSVerifier<EF>,
    n_vars: usize,
) -> Result<(EF, MultilinearPoint<EF>, EF, EF), ProofError> {
    assert!(n_vars > N_VARS_TO_SEND_GKR_COEFFS);
    let send_len = 1 << N_VARS_TO_SEND_GKR_COEFFS;
    let last_nums = verifier_state.next_extension_scalars_vec(send_len)?;
    let last_dens = verifier_state.next_extension_scalars_vec(send_len)?;
    let quotient: EF = compute_quotient(&last_nums, &last_dens).ok_or(ProofError::InvalidProof)?;
    let mut point = MultilinearPoint(verifier_state.sample_vec(N_VARS_TO_SEND_GKR_COEFFS));
    let mut claims_num = last_nums.evaluate(&point);
    let mut claims_den = last_dens.evaluate(&point);
    for i in N_VARS_TO_SEND_GKR_COEFFS..n_vars {
        (point, claims_num, claims_den) = verify_gkr_quotient_step(verifier_state, i, &point, claims_num, claims_den)?;
    }
    Ok((quotient, point, claims_num, claims_den))
}

fn verify_gkr_quotient_step<EF: KoalaBearExtension>(
    verifier_state: &mut impl FSVerifier<EF>,
    n_vars: usize,
    point: &MultilinearPoint<EF>,
    claims_num: EF,
    claims_den: EF,
) -> Result<(MultilinearPoint<EF>, EF, EF), ProofError> {
    verifier_state.duplex();
    let alpha = verifier_state.sample();
    let expected_sum = claims_num + alpha * claims_den;
    let eq_alphas_rev: Vec<EF> = point.0.iter().rev().copied().collect();
    let mut postponed = sumcheck_verify(verifier_state, n_vars, 3, expected_sum, Some(&eq_alphas_rev))?;
    postponed.point.0.reverse();
    let inner_evals = verifier_state.next_extension_scalars_vec(4)?;
    let constraints_eval =
        alpha * inner_evals[2] * inner_evals[3] + (inner_evals[0] * inner_evals[3] + inner_evals[1] * inner_evals[2]);
    if postponed.value != point.eq_poly_outside(&postponed.point) * constraints_eval {
        return Err(ProofError::InvalidProof);
    }
    let beta = verifier_state.sample();
    let next_claims_numerators = (&inner_evals[..2]).evaluate(&MultilinearPoint(vec![beta]));
    let next_claims_denominators = (&inner_evals[2..]).evaluate(&MultilinearPoint(vec![beta]));
    let mut next_point = postponed.point.clone();
    next_point.0.push(beta);
    Ok((next_point, next_claims_numerators, next_claims_denominators))
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use crate::quotient_gkr::layers::bit_reverse_chunks;

    use super::*;
    use rand::{RngExt, SeedableRng, rngs::StdRng};

    type F = KoalaBear;
    type EF = QuinticExtensionFieldKB;

    #[test]
    fn quotient_requires_nonzero_denominators() {
        let send_len = 1 << N_VARS_TO_SEND_GKR_COEFFS;
        let denominators: Vec<EF> = (0..send_len)
            .map(|i| EF::from_basis_coefficients_fn(|j| F::from_usize(i + j + 2)))
            .collect();
        let quotients: Vec<EF> = (0..send_len).map(|i| EF::from_usize(i)).collect();
        let numerators: Vec<EF> = denominators.iter().zip(&quotients).map(|(&d, &q)| d * q).collect();
        assert_eq!(
            compute_quotient(&numerators, &denominators),
            Some(quotients.iter().copied().sum())
        );
        for position in 0..send_len {
            for numerator in [EF::ZERO, EF::ONE] {
                let mut numerators = numerators.clone();
                let mut denominators = denominators.clone();
                numerators[position] = numerator;
                denominators[position] = EF::ZERO;
                assert_eq!(compute_quotient(&numerators, &denominators), None);
            }
        }
    }

    fn sum_all_quotients(nums: &[F], den: &[EF]) -> EF {
        nums.iter().zip(den).map(|(&n, &d)| EF::from(n) / d).sum()
    }

    #[test]
    fn four_to_one_reduction_crosses_packing_boundary() {
        let width_log = packing_log_width::<EF>();
        for chunk_log in width_log..=width_log + 2 {
            let len = 5 << chunk_log;
            let nums: Vec<F> = (0..len).map(|i| F::from_usize(i + 1)).collect();
            let dens: Vec<EF> = (0..len).map(|i| EF::from_usize(i + 2)).collect();
            let nums_br = bit_reverse_chunks_and_pack_base::<EF>(&nums, chunk_log);
            let dens_br = bit_reverse_chunks_and_pack_ext::<EF>(&dens, chunk_log);
            let nums_ext: Vec<EF> = nums.iter().copied().map(EF::from).collect();
            let nums_ext_br = bit_reverse_chunks_and_pack_ext::<EF>(&nums_ext, chunk_log);
            let layers: [LayerStorage<'_, EF>; 2] = [
                LayerStorage::Initial {
                    nums: ArenaCow::Borrowed(&nums_br),
                    dens: ArenaCow::Borrowed(&dens_br),
                    chunk_log,
                },
                LayerStorage::PackedBr {
                    nums: ArenaCow::Borrowed(&nums_ext_br),
                    dens: ArenaCow::Borrowed(&dens_br),
                    chunk_log,
                },
            ];
            for layer in layers {
                let expected = layer
                    .convert_to_natural()
                    .sum_quotients_2_by_2()
                    .sum_quotients_2_by_2()
                    .materialise_in_full();
                let actual = layer.sum_quotients_4_by_4(width_log).materialise_in_full();
                assert_eq!(
                    actual.0.as_ref(),
                    expected.0.as_ref(),
                    "numerators at chunk_log={chunk_log}"
                );
                assert_eq!(
                    actual.1.as_ref(),
                    expected.1.as_ref(),
                    "denominators at chunk_log={chunk_log}"
                );
            }
        }
    }

    fn bit_reverse_chunks_and_pack_ext<EF: KoalaBearExtension>(v: &[EF], chunk_log: usize) -> Vec<EFPacking<EF>> {
        pack_extension(&bit_reverse_chunks(v, chunk_log))
    }

    fn bit_reverse_chunks_and_pack_base<EF: KoalaBearExtension>(v: &[PF<EF>], chunk_log: usize) -> Vec<PFPacking<EF>> {
        let width: usize = packing_width::<EF>();
        let mut res = unsafe { uninitialized_vec::<PFPacking<EF>>(v.len() / width) };
        let unpacked = PFPacking::<EF>::unpack_slice_mut(&mut res);
        let out = bit_reverse_chunks(v, chunk_log);
        unpacked.copy_from_slice(&out);
        res
    }

    fn run_gkr_quotient(log_n: usize, active_chunks_frac: (usize, usize)) {
        let n = 1 << log_n;

        let mut rng = StdRng::seed_from_u64(0);
        let pivot = ENDIANNESS_PIVOT_GKR.min(log_n);
        let total_chunks = 1usize << (log_n - pivot);
        let active_chunks = ((total_chunks * active_chunks_frac.0) / active_chunks_frac.1)
            .max(total_chunks / 2 + 1)
            .min(total_chunks);
        assert!(active_chunks <= total_chunks);
        let active_len = active_chunks << pivot;

        let mut numerators_raw: Vec<F> = (0..active_len).map(|_| rng.random()).collect();
        numerators_raw.extend(std::iter::repeat_n(F::ZERO, n - active_len));

        let c: EF = rng.random();
        let mut denominators_raw: Vec<EF> = (0..active_len)
            .map(|_| c - PF::<EF>::from_usize(rng.random_range(..n)))
            .collect();
        denominators_raw.extend(std::iter::repeat_n(EF::ONE, n - active_len));

        let real_quotient = sum_all_quotients(&numerators_raw, &denominators_raw);
        let mut prover_state = ProverState::new(get_poseidon16().clone(), Default::default());

        // Keep natural-layout MLEs to check claims at `claim_point`.
        let numerators_nat = MleOwned::BasePacked(pack_extension(&numerators_raw));
        let denominators_nat = MleOwned::ExtensionPacked(pack_extension(&denominators_raw));

        // Pre-BR the inputs for `prove_gkr_quotient_br`.
        let nums_br = bit_reverse_chunks_and_pack_base::<EF>(&numerators_raw, pivot);
        let dens_br = bit_reverse_chunks_and_pack_ext::<EF>(&denominators_raw, pivot);

        // GKR only needs the active prefix — the trailing (0, 1) chunks are
        // handled symbolically.
        let w = packing_log_width::<EF>();
        let active_packed = active_chunks << (pivot - w);

        let time = Instant::now();
        let (quotient_prover, claim_point_prover) = prove_gkr_quotient::<EF>(
            &mut prover_state,
            &nums_br[..active_packed],
            ArenaVec::from_slice(&dens_br[..active_packed]),
            pivot,
        );
        println!("Proving time: {:.3}s", time.elapsed().as_secs_f64());

        let mut verifier_state =
            VerifierState::<EF, _>::new(prover_state.into_proof(), get_poseidon16().clone(), Default::default())
                .unwrap();
        let verifier_statements = verify_gkr_quotient::<EF>(&mut verifier_state, log_n).unwrap();
        let (retrieved_quotient, claim_point, claim_num, claim_den) = verifier_statements;
        assert_eq!(claim_point_prover, claim_point);
        assert_eq!(quotient_prover, retrieved_quotient);
        assert_eq!(retrieved_quotient, real_quotient);
        assert_eq!(numerators_nat.evaluate(&claim_point), claim_num);
        assert_eq!(denominators_nat.evaluate(&claim_point), claim_den);
    }

    /// The masked protocol: the verifier's one claim on the pads holds for the prover's pads,
    /// and the forms it ends with are those of the true values.
    #[test]
    fn zk_gkr_quotient() {
        let (log_n, pivot) = (13, ENDIANNESS_PIVOT_GKR);
        let mut rng = StdRng::seed_from_u64(1);
        let numerators_raw: Vec<F> = (0..1 << log_n).map(|_| rng.random()).collect();
        let denominators_raw: Vec<EF> = (0..1 << log_n).map(|_| rng.random()).collect();
        let pads: Vec<EF> = (0..2000).map(|_| rng.random()).collect();

        let prove = |pads: &[EF]| {
            let mut prover_state = ProverState::new(get_poseidon16().clone(), Default::default());
            let mut zk = ZkProver::new(&mut prover_state, pads);
            let claims = prove_gkr_quotient_zk::<EF, _>(
                &mut zk,
                &bit_reverse_chunks_and_pack_base::<EF>(&numerators_raw, pivot),
                ArenaVec::from_slice(&bit_reverse_chunks_and_pack_ext::<EF>(&denominators_raw, pivot)),
                pivot,
            );
            let relation = zk.finish();
            (prover_state.into_proof(), claims, relation)
        };
        let (proof, prover_claims, prover_relation) = prove(&pads);

        let mut verifier_state =
            VerifierState::<EF, _>::new(proof.clone(), get_poseidon16().clone(), Default::default()).unwrap();
        let mut zk = ZkVerifier::new(&mut verifier_state);
        let (top, point, num, den) = verify_gkr_quotient_zk::<EF, _>(&mut zk, log_n).unwrap();
        let (covector, target) = zk.finish();
        assert_eq!((&covector, target), (&prover_relation.0, prover_relation.1));
        assert_eq!(point, prover_claims.1);
        let on_pads = |covector: &[EF]| covector.iter().zip(&pads).map(|(&c, &pad)| c * pad).sum::<EF>();
        assert_eq!(on_pads(&covector), target);
        println!("{} pads for {log_n} variables, proof of {} field elements", covector.len(), proof.proof_size_fe());

        let numerators_nat = MleOwned::BasePacked(pack_extension(&numerators_raw));
        let denominators_nat = MleOwned::ExtensionPacked(pack_extension(&denominators_raw));
        assert_eq!(num.eval(&pads), numerators_nat.evaluate(&point));
        assert_eq!(den.eval(&pads), denominators_nat.evaluate(&point));
        let product: EF = denominators_raw.iter().copied().product();
        assert_eq!(top.eval(&pads), sum_all_quotients(&numerators_raw, &denominators_raw) * product);

        // A changed message breaks the claim on the pads (or the sumcheck itself).
        let mut proof = proof;
        let n = proof.transcript_mut().len();
        for at in [0, n / 3, n / 2, n - 1] {
            let mut wrong = proof.clone();
            wrong.transcript_mut()[at] += F::ONE;
            let mut verifier_state =
                VerifierState::<EF, _>::new(wrong, get_poseidon16().clone(), Default::default()).unwrap();
            let mut zk = ZkVerifier::new(&mut verifier_state);
            let accepted = verify_gkr_quotient_zk::<EF, _>(&mut zk, log_n).is_ok_and(|_| {
                let (covector, target) = zk.finish();
                on_pads(&covector) == target
            });
            assert!(!accepted, "{at}");
        }

        // Other pads, same witness: nothing in the transcript repeats.
        let other: Vec<EF> = (0..2000).map(|_| rng.random()).collect();
        let (mut other_proof, _, _) = prove(&other);
        let (a, b) = (proof.transcript_mut(), other_proof.transcript_mut());
        assert!(a.len() == b.len() && a.iter().zip(b.iter()).filter(|(x, y)| x == y).count() < 3);
    }

    #[test]
    #[ignore]
    fn bench_gkr_quotient() {
        // init_tracing();
        println!("100% active:");
        run_gkr_quotient(25, (1, 1));
        println!("75% active:");
        run_gkr_quotient(25, (3, 4));
        println!("51% active:");
        run_gkr_quotient(25, (51, 100));
    }

    #[test]
    fn test_gkr_quotient_with_padding() {
        init_tracing();
        for log_n in [11, 13, 15] {
            for frac in [(51, 100), (2, 3), (3, 4), (7, 8), (1, 1)] {
                run_gkr_quotient(log_n, frac);
            }
        }
    }
}
