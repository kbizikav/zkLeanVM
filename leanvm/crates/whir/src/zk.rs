//! Hiding WHIR: a multilinear polynomial commitment whose opening proof reveals nothing about
//! the committed polynomial beyond the claimed evaluations (honest-verifier zero knowledge,
//! eprint 2026/391). The protocol follows the Plonky3 implementation of that paper
//! (`whir/src/pcs/zk`, MIT and Apache-2.0 licenses) on this crate's encoding, Merkle trees and
//! transcript.
//!
//! The prover carries one linear relation from reduction to reduction:
//!
//! ```text
//!     <f, W> + sum_i <xi_i, u_i> = target
//! ```
//!
//! `f` is the message of the current oracle, `W` a covector the verifier tracks term by term,
//! `xi_i` the messages of small committed mask codes and `u_i` covectors the verifier builds.
//!
//! - Commit: the message is cut into `2^fold` chunks. Column `b` of the oracle is the code of
//!   chunk `b`, blinded by `randomness` fresh coefficients of its own, so the rows a verifier
//!   opens are uniform (see [`encode`]).
//! - Masked sumcheck batch: `fold` rounds bind the first variables of `f`. Each round
//!   polynomial is blinded by a committed mask polynomial; the masks join the relation.
//!   Every mask code lives on one domain. The masks of a batch are committed in one tree with
//!   the mask of the code switch before it, and all blinds of the base case in one tree, so a
//!   verifier opens few trees, all at the same positions (the paper commits each on its own).
//! - Code switch: the folded message is committed as a new oracle. Out-of-domain answers and
//!   opened rows of the old oracle become new terms of `W`; the old oracle's folded randomness
//!   and a pad for the out-of-domain answers are committed as one more mask.
//! - Base case: every secret left (`f`, the last randomness, all masks) is revealed blinded by
//!   a one-time pad `fresh + gamma * secret`, and spot checks tie the reveals to the oracles
//!   (for the masks: one random combination of all of them).
//!   A plain sumcheck on the revealed message then reduces `<f*, W>` to one evaluation of `W`,
//!   so a verifier never builds `W`. This last step is not in the paper; it reveals nothing
//!   beyond `f*`, which is already public.
//!
//! The transcript is laid out so that the recursive verifier reuses the plain protocol's
//! parts: out-of-domain points are sampled together, the revealed message is sent as
//! univariate coefficients, and the proof ends with the sumcheck on the final message.
//!
//! The paper's verifier reads oracles; this one reads Merkle trees, whose paths carry digests of
//! rows it never opens. Every row is therefore hashed with a salt ([`commit_rows`]): the
//! blinding of a column is spent on the rows opened and leaves the others no entropy, so
//! without one whoever guesses the polynomial could recompute those rows and test the guess.
//!
//! What the proof still reveals is the statement itself: the evaluations the caller claims.
//!
//! Not re-derived here, taken from the reference: the soundness analysis. Query counts are
//! recomputed for the rate the randomness coefficients leave ([`ZkWhirConfig::new`]); the
//! out-of-domain sample counts and grinding bits are those of the plain protocol.
//!
//! ponytail: plain vectors and one equality table per query; the plain prover's packed
//! sumcheck and batched equality tables are the upgrade when proving time matters.

use fiat_shamir::{FSProver, FSVerifier, MerklePath, ProofError, ProofResult, try_pack_scalars_to_extension};
use field::{BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing, TwoAdicField};
use koala_bear::KoalaBear;
use poly::*;
use rand::distr::{Distribution, StandardUniform};
use rand::{Rng, RngExt};
use sumcheck::compute_product_sumcheck_polynomial;
use ::utils::{log2_ceil_usize, log2_strict_usize};
use zk_alloc::ArenaVec;

use crate::*;

type Root = [KoalaBear; DIGEST_ELEMS];

#[derive(Clone, Debug)]
pub struct ZkWhirConfig<EF: Field> {
    /// Round structure of the plain protocol. The query counts and their grinding are recomputed.
    pub whir: WhirConfig<EF>,
    /// Coefficients of a sumcheck mask polynomial; at least 3, the size of a plain round.
    pub ell_zk: usize,
    pub mask_log_inv_rate: usize,
    /// Spot checks on each mask code, which is also its number of blinding coefficients.
    pub mask_queries: usize,
}

/// One committed oracle: `2^fold` columns over `2^(vars - fold)` message rows.
#[derive(Clone, Copy, Debug)]
struct Oracle {
    vars: usize,
    fold: usize,
    log_inv_rate: usize,
    /// Blinding coefficients per column: the number of rows the verifier opens.
    randomness: usize,
}

impl Oracle {
    fn log_height(&self) -> usize {
        self.vars - self.fold + self.log_inv_rate
    }
}

impl<EF: KoalaBearExtension + TwoAdicField> ZkWhirConfig<EF> {
    /// Fails when the polynomial is too small for its blinding coefficients at this rate.
    /// `builder` and `num_variables` must be valid for the plain protocol.
    pub fn new(
        builder: &WhirConfigBuilder,
        num_variables: usize,
        ell_zk: usize,
        mask_log_inv_rate: usize,
    ) -> Result<Self, &'static str> {
        if ell_zk < 3 || mask_log_inv_rate == 0 {
            return Err("a mask must cover the degree-2 round polynomial, at a rate below one");
        }
        if !matches!(builder.soundness_type, SecurityAssumption::JohnsonBound) {
            return Err("query counts are derived for the Johnson bound only");
        }
        let mut whir = WhirConfig::<EF>::new(builder, num_variables);
        let n_rounds = whir.n_rounds();

        // A column of `rows` message values carries `t` more coefficients, so its code has rate
        // `(rows + t) / height`: more than the plain `2^-log_inv_rate`. Under the Johnson bound
        // a query misses with probability `sqrt(rate) * (1 + 1/c)`.
        let query_security = builder.security_level.saturating_sub(builder.pow_bits) as f64;
        let mut vars = num_variables;
        for i in 0..=n_rounds {
            let fold = whir.folding_factor.at_round(i);
            let log_inv_rate = whir.log_inv_rate_at(i);
            let rows = 1usize << (vars - fold);
            let log_c = WhirConfig::<EF>::compute_optimal_log_c_for_rate(builder, EF::bits(), vars, log_inv_rate);
            let mut t = if i < n_rounds {
                whir.round_parameters[i].num_queries
            } else {
                whir.final_queries
            };
            let bits_per_query = loop {
                let rate_bits = log_inv_rate as f64 - (1.0 + t as f64 / rows as f64).log2();
                let bits_per_query = rate_bits / 2.0 - (1.0 + 2f64.powf(-log_c)).log2();
                if rows + t > rows << log_inv_rate || bits_per_query <= 0.0 {
                    return Err("no room for the blinding coefficients: polynomial too small for this rate");
                }
                let needed = (query_security / bits_per_query).ceil() as usize;
                if needed <= t {
                    break bits_per_query;
                }
                t = needed;
            };
            // The plain grinding tops up the plain queries at the plain rate: these are worth less.
            let grinding = (builder.security_level as f64 - t as f64 * bits_per_query).ceil().max(0.0) as usize;
            let (queries, pow_bits) = if i < n_rounds {
                let round = &mut whir.round_parameters[i];
                (&mut round.num_queries, &mut round.query_pow_bits)
            } else {
                (&mut whir.final_queries, &mut whir.final_query_pow_bits)
            };
            *queries = t;
            *pow_bits = grinding.max(*pow_bits);
            vars -= fold;
        }

        // No grinding on the mask spot checks. The union bound is the reference's, over one
        // check per mask tree; the checks are now one combination, which needs no more.
        let union_bits = log2_ceil_usize(2 * n_rounds + 2);
        let bits_per_query = mask_log_inv_rate as f64 / 2.0 - (1.0 + 1.0 / 6.0f64).log2();
        let mask_queries = ((builder.security_level + union_bits) as f64 / bits_per_query).ceil() as usize;

        let config = Self {
            whir,
            ell_zk,
            mask_log_inv_rate,
            mask_queries,
        };
        if config.mask_log_domain() > KoalaBear::TWO_ADICITY {
            return Err("mask code larger than the two-adic subgroup");
        }
        Ok(config)
    }

    fn n_rounds(&self) -> usize {
        self.whir.n_rounds()
    }

    fn oracle(&self, index: usize) -> Oracle {
        let folded: usize = (0..index).map(|i| self.whir.folding_factor.at_round(i)).sum();
        Oracle {
            vars: self.whir.num_variables - folded,
            fold: self.whir.folding_factor.at_round(index),
            log_inv_rate: self.whir.log_inv_rate_at(index),
            randomness: if index < self.n_rounds() {
                self.whir.round_parameters[index].num_queries
            } else {
                self.whir.final_queries
            },
        }
    }

    /// Log size of the domain every mask code is evaluated on. A mask is a sumcheck mask
    /// (`ell_zk` coefficients) or the mask of a code switch (the old oracle's folded blinding,
    /// then one pad per out-of-domain answer), followed by `mask_queries` blinding coefficients.
    pub fn mask_log_domain(&self) -> usize {
        let longest = self
            .whir
            .round_parameters
            .iter()
            .map(|round| round.num_queries + round.ood_samples)
            .fold(self.ell_zk, usize::max);
        log2_ceil_usize(longest + self.mask_queries) + self.mask_log_inv_rate
    }
}

/// Evaluations over `{0,1}^v` (first variable = top index bit) of the multilinear polynomial
/// `P` with `P(a, a^2, a^4, ...) = sum_e coefficients[e] * a^e`.
fn coeffs_to_evals<A: Field>(mut coefficients: Vec<A>) -> Vec<A> {
    let v = log2_strict_usize(coefficients.len());
    for bit in 0..v {
        for e in 0..coefficients.len() {
            if e >> bit & 1 == 1 {
                let below = coefficients[e ^ (1 << bit)];
                coefficients[e] += below;
            }
        }
    }
    // Exponent bit `i` belongs to variable `i + 1`, the index bit `v - 1 - i`.
    (0..1usize << v)
        .map(|b| coefficients[if v == 0 { 0 } else { b.reverse_bits() >> (usize::BITS as usize - v) }])
        .collect()
}

/// Inverse of [`coeffs_to_evals`].
fn evals_to_coeffs<A: Field>(evals: &[A]) -> Vec<A> {
    let v = log2_strict_usize(evals.len());
    let mut coefficients: Vec<A> = (0..evals.len())
        .map(|e| evals[if v == 0 { 0 } else { e.reverse_bits() >> (usize::BITS as usize - v) }])
        .collect();
    for bit in 0..v {
        for e in 0..coefficients.len() {
            if e >> bit & 1 == 1 {
                let below = coefficients[e ^ (1 << bit)];
                coefficients[e] -= below;
            }
        }
    }
    coefficients
}

/// Encodes a message cut into `2^log_cols` chunks of `rows` values, with `t` blinding
/// coefficients per chunk (`randomness[col * t + s]`). Row `z`, column `b` of the result is
///
/// ```text
///     P_b(a, a^2, a^4, ...) + a^rows * sum_s randomness[b][s] * a^s      a = g^z
/// ```
///
/// with `P_b` the multilinear polynomial whose evaluations are chunk `b` and `g` the generator
/// of the subgroup of size `rows << log_inv_rate`. This is the plain protocol's code with the
/// next `t` coefficients filled in, so `t` opened rows are uniform.
fn encode<A>(message: &[A], randomness: &[A], t: usize, log_cols: usize, log_inv_rate: usize) -> Matrix<A, ArenaVec<A>>
where
    A: Field + BasedVectorSpace<KoalaBear>,
{
    let cols = 1usize << log_cols;
    let rows = message.len() >> log_cols;
    let log_height = log2_strict_usize(rows) + log_inv_rate;
    assert_eq!(randomness.len(), cols * t);
    assert!(rows + t <= 1 << log_height);

    // The DFT takes evaluations over `log_height` variables, the message variables first.
    // The blinding part depends on the first variables only; its table is indexed by them.
    let (table_vars, gate, table_of): (usize, Option<usize>, Box<dyn Fn(&[A]) -> Vec<A> + Sync>) = if t <= rows {
        // `a^rows` is the first variable after the message's, times a polynomial in the first
        // `log t` message variables.
        assert!(log_inv_rate >= 1);
        let table_vars = log2_ceil_usize(t);
        let table_of = move |column: &[A]| {
            let mut coefficients = column.to_vec();
            coefficients.resize(1 << table_vars, A::ZERO);
            coeffs_to_evals(coefficients)
        };
        (table_vars, Some(log_inv_rate - 1), Box::new(table_of))
    } else {
        let table_vars = log2_ceil_usize(rows + t);
        let table_of = move |column: &[A]| {
            let mut coefficients = A::zero_vec(1 << table_vars);
            coefficients[rows..rows + t].copy_from_slice(column);
            coeffs_to_evals(coefficients)
        };
        (table_vars, None, Box::new(table_of))
    };
    let tables: Vec<Vec<A>> = randomness.chunks(t).map(table_of).collect();
    let shift = log_height - table_vars;

    let mut values = ArenaVec::filled(A::ZERO, cols << log_height);
    let band_rows = (1usize << 12 >> log_cols).max(1);
    parallel::par_chunks_mut(&mut values, cols * band_rows, |band, out| {
        for (i, out_row) in out.chunks_mut(cols).enumerate() {
            let row = band * band_rows + i;
            let blinded = gate.is_none_or(|bit| row >> bit & 1 == 1);
            for (col, value) in out_row.iter_mut().enumerate() {
                *value = message[col * rows + (row >> log_inv_rate)];
                if blinded {
                    *value += tables[col][row >> shift];
                }
            }
        }
    });
    global_dft::<KoalaBear>().dft_algebra_batch_by_evals(Matrix::new(values, cols))
}

fn horner<EF: Field>(coefficients: &[EF], x: EF) -> EF {
    coefficients.iter().rev().fold(EF::ZERO, |acc, &c| acc * x + c)
}

fn dot<EF: Field>(a: &[EF], b: &[EF]) -> EF {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&x, &y)| x * y).sum()
}

/// The codeword of [`encode`] for one column, at `a`: `P(a, a^2, ...) + a^len * R(a)`.
fn code_at<EF: KoalaBearExtension>(message: &[EF], randomness: &[EF], a: EF) -> EF {
    let point = MultilinearPoint::expand_from_univariate(a, log2_strict_usize(message.len()));
    MleRef::Extension(message).evaluate(&point) + a.exp_u64(message.len() as u64) * horner(randomness, a)
}

/// A mask code word: the polynomial with these coefficients on the mask domain.
/// ponytail: Horner at every position, `domain * coefficients` multiplications; an FFT when
/// the mask rate is lowered further.
fn encode_masks<EF: KoalaBearExtension>(coefficients: &[Vec<EF>], log_domain: usize) -> Matrix<EF, ArenaVec<EF>> {
    let width = coefficients.len();
    let generator = KoalaBear::two_adic_generator(log_domain);
    let mut values = ArenaVec::filled(EF::ZERO, width << log_domain);
    parallel::par_chunks_mut(&mut values, width, |position, row| {
        let y = EF::from(generator.exp_u64(position as u64));
        for (value, coefficients) in row.iter_mut().zip(coefficients) {
            *value = horner(coefficients, y);
        }
    });
    Matrix::new(values, width)
}

fn random_vec<A, R: Rng>(rng: &mut R, len: usize) -> Vec<A>
where
    StandardUniform: Distribution<A>,
{
    (0..len).map(|_| rng.random()).collect()
}

/// `values[i] + gamma * (values[half + i] - values[i])`: binds the first variable.
fn fold_first<A, EF>(values: &[A], gamma: EF) -> Vec<EF>
where
    A: Field,
    EF: ExtensionField<A>,
{
    let half = values.len() / 2;
    let fold = |i: usize| gamma * (values[half + i] - values[i]) + values[i];
    if half < 1 << 10 {
        (0..half).map(fold).collect()
    } else {
        parallel::par_map_collect(half, fold)
    }
}

/// Combines the columns of a chunked vector (`values[col * len + s]`) by `eq(col, gammas)`.
fn fold_columns<A, EF>(values: &[A], len: usize, eq_gammas: &[EF]) -> Vec<EF>
where
    A: Field,
    EF: ExtensionField<A>,
{
    let mut out = EF::zero_vec(len);
    for (column, &weight) in values.chunks(len).zip(eq_gammas) {
        for (dst, &value) in out.iter_mut().zip(column) {
            *dst += weight * value;
        }
    }
    out
}

/// A mask code in the relation: its coefficients are a message, which the relation pairs
/// with `covector`, then `mask_queries` blinding coefficients.
struct Mask<EF> {
    coefficients: Vec<EF>,
    covector: Vec<EF>,
}

/// One term of the source covector `W`: `coeff * w(.)`, where `w` is `eq` or the next-row
/// weight at `point`, on the hypercube slice picked by `selector`.
struct Term<EF> {
    selector: usize,
    selector_vars: usize,
    point: Vec<EF>,
    is_next: bool,
    coeff: EF,
    /// Folding challenges drawn before the term appeared; the later ones bind its variables.
    skip: usize,
}

fn eq<EF: Field>(a: &[EF], b: &[EF]) -> EF {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&x, &y)| x * y + (EF::ONE - x) * (EF::ONE - y)).product()
}

impl<EF: KoalaBearExtension> Term<EF> {
    fn selector_weight(&self, at: &[EF]) -> EF {
        (0..self.selector_vars)
            .map(|j| {
                if self.selector >> (self.selector_vars - 1 - j) & 1 == 1 {
                    at[j]
                } else {
                    EF::ONE - at[j]
                }
            })
            .product()
    }

    /// The term at `at`, a point over all its variables.
    fn evaluate(&self, at: &[EF]) -> EF {
        let inner = &at[self.selector_vars..];
        let weight = if self.is_next {
            next_mle(&self.point, inner)
        } else {
            eq(&self.point, inner)
        };
        self.coeff * self.selector_weight(at) * weight
    }
}

/// The dense covector `sum_i alpha^i w_i` of a statement, and `sum_i alpha^i value_i`.
fn statement_weights<EF: KoalaBearExtension>(
    statement: &[SparseStatement<EF>],
    alpha: EF,
    num_variables: usize,
) -> (Vec<EF>, EF) {
    let mut weights = EF::zero_vec(1 << num_variables);
    let mut claim = EF::ZERO;
    let mut coeff = EF::ONE;
    for smt in statement {
        assert_eq!(smt.total_num_variables, num_variables);
        let inner = if smt.is_next {
            matrix_next_mle_folded(&smt.point.0)
        } else {
            eval_eq(&smt.point.0)
        };
        for value in &smt.values {
            let start = value.selector << smt.inner_num_variables();
            for (dst, &w) in weights[start..start + inner.len()].iter_mut().zip(inner.iter()) {
                *dst += coeff * w;
            }
            claim += coeff * value.value;
            coeff *= alpha;
        }
    }
    (weights, claim)
}

/// A linear claim on *pads*, random cells of the committed polynomial that mask the protocol
/// run before the opening. Pad `j` is the multilinear extension, at `zeta`, of the
/// `2^zeta.len()` cells from `first_cell + (j << zeta.len())`.
#[derive(Debug, Clone)]
pub struct PadClaim<EF> {
    pub first_cell: usize,
    pub zeta: Vec<EF>,
    /// `<pads, covector> = target`
    pub covector: Vec<EF>,
    pub target: EF,
    /// Value `i` of the statement, in order, is the evaluation it names plus `coeff * pad`.
    pub corrections: Vec<Option<(usize, EF)>>,
}

impl<EF: Field> PadClaim<EF> {
    /// The covector on the pads of the batched statement and what it adds to the target:
    /// `alpha` batches the statement's values, then this claim.
    fn batched(&self, alpha: EF) -> (Vec<EF>, EF) {
        let mut covector = EF::zero_vec(self.covector.len());
        let mut coeff = EF::ONE;
        for correction in &self.corrections {
            if let &Some((pad, scale)) = correction {
                covector[pad] += coeff * scale;
            }
            coeff *= alpha;
        }
        covector.iter_mut().zip(&self.covector).for_each(|(dst, &c)| *dst += coeff * c);
        (covector, coeff * self.target)
    }

    /// Pad `j` as a term of the opened covector.
    fn term(&self, j: usize, coeff: EF, num_variables: usize) -> Term<EF> {
        Term {
            selector: (self.first_cell >> self.zeta.len()) + j,
            selector_vars: num_variables - self.zeta.len(),
            point: self.zeta.clone(),
            is_next: false,
            coeff,
            skip: 0,
        }
    }

    /// What each of the first `count` pads weighs at `point`, the point [`ZkWhirConfig::verify`]
    /// returns: a verifier that cannot hold forms computes with these in place of the pads.
    pub fn weights_at(&self, point: &[EF], count: usize) -> Vec<EF>
    where
        EF: KoalaBearExtension,
    {
        (0..count).map(|j| self.term(j, EF::ONE, point.len()).evaluate(point)).collect()
    }

    fn fits<T>(&self, statement: &[SparseStatement<T>], num_variables: usize) -> bool {
        let cells = self.covector.len() << self.zeta.len();
        self.corrections.len() == statement.iter().map(|smt| smt.values.len()).sum::<usize>()
            && self.first_cell.is_multiple_of(1 << self.zeta.len())
            && self.first_cell + cells <= 1 << num_variables
            && self.corrections.iter().flatten().all(|&(pad, _)| pad < self.covector.len())
    }
}

/// Leaves are hashed in blocks of 8 base field elements.
const LEAF_BLOCK: usize = 8;

/// Fewest elements of a leaf's salt: 124 bits to guess, what a digest resists collisions with.
pub const ZK_LEAF_SALT: usize = 4;

/// Elements of a leaf: a row of `width`, then its salt, which fills the last block.
fn leaf_width(width: usize) -> usize {
    (width + ZK_LEAF_SALT).next_multiple_of(LEAF_BLOCK)
}

/// Merkle tree over the rows of `matrix`, each followed by a salt of its own: the digest of
/// a row tells nothing of it, and so neither does a path through the tree.
/// ponytail: the rows are copied, one after another, into a wider matrix; salts kept beside
/// the matrix, hashed in first, when the copy of the first oracle shows in the profile.
fn commit_rows<A: ExtensionField<KoalaBear>, R: Rng>(
    matrix: Matrix<A, ArenaVec<A>>,
    hash_profile: symetric::ProofHashProfile,
    rng: &mut R,
) -> (Root, RoundMerkleTree<KoalaBear>) {
    let width = matrix.width * <A as BasedVectorSpace<KoalaBear>>::DIMENSION;
    let full = leaf_width(width);
    let rows = flatten_to_base_arena::<KoalaBear, A>(matrix.values);
    let mut salted = ArenaVec::filled(KoalaBear::ZERO, rows.len() / width * full);
    for (leaf, row) in salted.chunks_mut(full).zip(rows.chunks(width)) {
        leaf[..width].copy_from_slice(row);
        leaf[width..].iter_mut().for_each(|salt| *salt = rng.random());
    }
    merkle_commit::<KoalaBear>(Matrix::new(salted, full), full, full, hash_profile)
}

/// Opens `tree` at `indices` and returns the rows as base field elements, each with its salt.
fn open<EF: KoalaBearExtension>(
    fs: &mut impl FSProver<EF>,
    tree: &RoundMerkleTree<KoalaBear>,
    indices: &[usize],
) -> Vec<Vec<KoalaBear>> {
    let (leaves, paths) = indices
        .iter()
        .map(|&leaf_index| {
            let (leaf_data, sibling_hashes) = tree.open(leaf_index);
            let path = MerklePath {
                leaf_data: leaf_data.clone(),
                sibling_hashes,
                leaf_index,
            };
            (leaf_data, path)
        })
        .unzip();
    fs.hint_merkle_paths_base(paths);
    leaves
}

/// Reads and authenticates the rows of an oracle at `indices`.
fn read_openings<EF: KoalaBearExtension, A: ExtensionField<KoalaBear>>(
    fs: &mut impl FSVerifier<EF>,
    root: &Root,
    indices: &[usize],
    log_height: usize,
    width: usize,
) -> ProofResult<Vec<Vec<A>>> {
    let base_width = width * <A as BasedVectorSpace<KoalaBear>>::DIMENSION;
    let dimension = Dimensions {
        width: leaf_width(base_width),
        height: 1 << log_height,
    };
    fs.begin_merkle_opening_batch(indices, log_height, dimension.width)?;
    indices
        .iter()
        .map(|&index| {
            let opening = fs.next_merkle_opening()?;
            let leaf = opening.leaf_data;
            if leaf.len() != dimension.width
                || !merkle_verify::<KoalaBear>(*root, index, dimension, leaf.clone(), &opening.path, fs.hash_profile())
            {
                return Err(ProofError::InvalidProof);
            }
            try_pack_scalars_to_extension(&leaf[..base_width]).ok_or(ProofError::InvalidProof)
        })
        .collect()
}

fn read_root<EF: KoalaBearExtension>(fs: &mut impl FSVerifier<EF>) -> ProofResult<Root> {
    fs.next_base_scalars_vec(DIGEST_ELEMS)?
        .try_into()
        .map_err(|_| ProofError::InvalidProof)
}

/// Prover data of a commitment: the oracle and the blinding coefficients of its columns.
pub struct ZkWitness {
    tree: RoundMerkleTree<KoalaBear>,
    randomness: Vec<KoalaBear>,
}

/// The message during a sumcheck batch: base field values until the first fold.
enum Message<'a, EF> {
    Base(&'a [KoalaBear]),
    Extension(Vec<EF>),
}

impl<EF> ZkWhirConfig<EF>
where
    EF: KoalaBearExtension + TwoAdicField,
    StandardUniform: Distribution<EF>,
{
    /// Commits to the multilinear polynomial with evaluations `message` and observes the root.
    /// `rng` must be cryptographically secure: the proof hides `message` only as well as it
    /// hides its own blinding.
    pub fn commit<R: Rng>(&self, fs: &mut impl FSProver<EF>, message: &[KoalaBear], rng: &mut R) -> ZkWitness {
        let oracle = self.oracle(0);
        assert_eq!(message.len(), 1 << oracle.vars);
        let randomness = random_vec::<KoalaBear, _>(rng, oracle.randomness << oracle.fold);
        let matrix = encode(message, &randomness, oracle.randomness, oracle.fold, oracle.log_inv_rate);
        let (root, tree) = commit_rows(matrix, fs.hash_profile(), rng);
        fs.add_base_scalars(&root);
        ZkWitness { tree, randomness }
    }

    /// Commits to the mask codes of `messages` in one tree; returns their coefficients.
    fn commit_masks<R: Rng>(
        &self,
        fs: &mut impl FSProver<EF>,
        mut messages: Vec<Vec<EF>>,
        rng: &mut R,
    ) -> (RoundMerkleTree<KoalaBear>, Vec<Vec<EF>>) {
        for message in &mut messages {
            message.extend(random_vec::<EF, _>(rng, self.mask_queries));
        }
        let (root, tree) = commit_rows(encode_masks(&messages, self.mask_log_domain()), fs.hash_profile(), rng);
        fs.add_base_scalars(&root);
        (tree, messages)
    }

    fn random_masks<R: Rng>(&self, rng: &mut R, count: usize) -> Vec<Vec<EF>> {
        (0..count).map(|_| random_vec(rng, self.ell_zk)).collect()
    }

    /// Binds the first variables of the message, one per committed mask of `batch`. On entry
    /// `sum = <message, weights>` and `aux` is the mask side of the relation; on return both
    /// describe the folded relation.
    #[allow(clippy::too_many_arguments)]
    fn sumcheck_batch(
        &self,
        fs: &mut impl FSProver<EF>,
        mut message: Message<'_, EF>,
        weights: &mut Vec<EF>,
        sum: &mut EF,
        aux: &mut EF,
        masks: &mut Vec<Mask<EF>>,
        batch: Vec<Vec<EF>>,
        pow_bits: usize,
    ) -> (Vec<EF>, Vec<EF>) {
        // One mask polynomial `s_l` per round, in the variable that round binds. The sum proved
        // is `eps * (sum + aux) + sum over the hypercube of all s_l`.
        let k = batch.len();
        let mask_polys: Vec<&[EF]> = batch.iter().map(|coefficients| &coefficients[..self.ell_zk]).collect();
        // s(0) + s(1)
        let ends: Vec<EF> = mask_polys.iter().map(|s| s[0] + s.iter().copied().sum::<EF>()).collect();
        let mut future: EF = ends.iter().copied().sum();
        let mask_sum = future * EF::TWO.exp_u64(k as u64 - 1);
        fs.add_extension_scalar(mask_sum);
        let eps: EF = fs.sample();

        let mut target = eps * (*sum + *aux) + mask_sum;
        let mut past = EF::ZERO;
        let mut constant = *aux;
        let mut gammas = Vec::with_capacity(k);
        for j in 1..=k {
            let plain = match &message {
                Message::Base(m) => compute_product_sumcheck_polynomial(m, weights, *sum, |x: EF| vec![x]),
                Message::Extension(m) => compute_product_sumcheck_polynomial(m, weights, *sum, |x: EF| vec![x]),
            };
            // The round polynomial sums, over the variables still free, the live mask, the masks
            // already bound, the later masks, and `eps` times the plain round with `aux` spread
            // evenly over the hypercube.
            let live = EF::TWO.exp_u64((k - j) as u64);
            future -= ends[j - 1];
            constant = constant.halve();
            let mut round_poly: Vec<EF> = mask_polys[j - 1].iter().map(|&c| c * live).collect();
            round_poly[0] += live * past + live.halve() * future + eps * constant;
            for (dst, &c) in round_poly.iter_mut().zip(&plain.coeffs) {
                *dst += eps * c;
            }
            debug_assert_eq!(round_poly[0] + round_poly.iter().copied().sum::<EF>(), target);
            fs.add_sumcheck_polynomial(&round_poly, None);
            fs.pow_grinding(pow_bits);
            let gamma: EF = fs.sample();

            target = horner(&round_poly, gamma);
            past += horner(mask_polys[j - 1], gamma);
            *sum = plain.evaluate(gamma);
            message = Message::Extension(match &message {
                Message::Base(m) => fold_first(m, gamma),
                Message::Extension(m) => fold_first(m, gamma),
            });
            *weights = fold_first(weights, gamma);
            gammas.push(gamma);
        }

        // target = eps * <f', W'> + eps * 2^-k * aux + sum_l s_l(gamma_l): the same relation
        // over the folded message, with every earlier mask rescaled and the new masks added.
        let scale = eps * EF::TWO.exp_u64(k as u64).inverse();
        for mask in masks.iter_mut() {
            mask.covector.iter_mut().for_each(|entry| *entry *= scale);
        }
        *aux = *aux * scale + past;
        *sum *= eps;
        weights.iter_mut().for_each(|w| *w *= eps);
        debug_assert_eq!(*sum + *aux, target);
        masks.extend(batch.into_iter().zip(&gammas).map(|(coefficients, gamma)| Mask {
            coefficients,
            covector: gamma.powers().collect_n(self.ell_zk),
        }));
        let Message::Extension(folded) = message else {
            unreachable!("a batch has at least one round")
        };
        (folded, gammas)
    }

    /// Proves that the committed polynomial satisfies `statement`. The statement must already
    /// be bound to the transcript.
    pub fn prove<R: Rng>(
        &self,
        fs: &mut impl FSProver<EF>,
        statement: Vec<SparseStatement<EF>>,
        pads: Option<&PadClaim<EF>>,
        witness: ZkWitness,
        message: &[KoalaBear],
        rng: &mut R,
    ) {
        let n_rounds = self.n_rounds();
        fs.duplex();
        let alpha: EF = fs.sample();
        let (mut weights, mut sum) = statement_weights(&statement, alpha, self.whir.num_variables);
        if let Some(pads) = pads {
            assert!(pads.fits(&statement, self.whir.num_variables));
            let (covector, target) = pads.batched(alpha);
            sum += target;
            let inner = eval_eq(&pads.zeta);
            for (cells, &scale) in weights[pads.first_cell..].chunks_mut(inner.len()).zip(&covector) {
                cells.iter_mut().zip(inner.iter()).for_each(|(dst, &w)| *dst += scale * w);
            }
        }
        let mut aux = EF::ZERO;
        let mut masks = Vec::new();
        let mut mask_trees = Vec::new();

        let first = self.oracle(0);
        let (mask_tree, batch) = self.commit_masks(fs, self.random_masks(rng, first.fold), rng);
        mask_trees.push(mask_tree);
        let (mut message, mut gammas) = self.sumcheck_batch(
            fs,
            Message::Base(message),
            &mut weights,
            &mut sum,
            &mut aux,
            &mut masks,
            batch,
            self.whir.starting_folding_pow_bits,
        );
        let mut tree = witness.tree;
        let mut oracle_randomness: Vec<EF> = fold_columns(&witness.randomness, first.randomness, &eval_eq(&gammas));

        for round in 0..n_rounds {
            let params = &self.whir.round_parameters[round];
            let (old, new) = (self.oracle(round), self.oracle(round + 1));

            // The folded message becomes the next oracle.
            let fresh: Vec<EF> = random_vec(rng, new.randomness << new.fold);
            let matrix = encode(&message, &fresh, new.randomness, new.fold, new.log_inv_rate);
            let (root, new_tree) = commit_rows(matrix, fs.hash_profile(), rng);
            fs.add_base_scalars(&root);

            // The folded old oracle is the code of (message, oracle_randomness). Its randomness
            // stays hidden in a mask, extended by one pad per out-of-domain answer.
            let mut mask_message = oracle_randomness;
            mask_message.extend(random_vec::<EF, _>(rng, params.ood_samples));
            // One tree for this mask and the masks of the sumcheck batch that follows.
            let mut group = vec![mask_message.clone()];
            group.extend(self.random_masks(rng, new.fold));
            let (mask_tree, mut batch) = self.commit_masks(fs, group, rng);
            mask_trees.push(mask_tree);
            let switch_coefficients = batch.remove(0);

            let rhos: Vec<EF> = fs.sample_vec(params.ood_samples);
            let ood: Vec<(EF, EF)> = rhos.iter().map(|&rho| (rho, code_at(&message, &mask_message, rho))).collect();
            fs.add_extension_scalars(&ood.iter().map(|&(_, answer)| answer).collect::<Vec<_>>());

            fs.pow_grinding(params.query_pow_bits);
            let indices = fs.sample_in_range(old.log_height(), old.randomness);
            let eq_gammas = eval_eq(&gammas);
            let rows = open(fs, &tree, &indices);
            fs.duplex();
            let nu: EF = fs.sample();

            // Every answer is <message, eq(point, .)> + <mask, powers>: one more term on each
            // side of the relation.
            let message_len = message.len() as u64;
            let mut covector = EF::zero_vec(mask_message.len());
            let mut answers = EF::ZERO;
            let mut coeff = nu;
            for &(rho, answer) in &ood {
                let point = MultilinearPoint::expand_from_univariate(rho, new.vars);
                compute_eval_eq::<KoalaBear, EF, true>(&point, &mut weights, coeff);
                let mut power = coeff * rho.exp_u64(message_len);
                for slot in &mut covector {
                    *slot += power;
                    power *= rho;
                }
                answers += coeff * answer;
                coeff *= nu;
            }
            let generator = KoalaBear::two_adic_generator(old.log_height());
            for (&index, row) in indices.iter().zip(&rows) {
                let value: EF = if round == 0 {
                    fold_columns(&row[..1 << old.fold], 1, &eq_gammas)[0]
                } else {
                    let row = row[..EF::DIMENSION << old.fold].to_vec();
                    fold_columns(&EF::reconstitute_from_base(row), 1, &eq_gammas)[0]
                };
                let a = generator.exp_u64(index as u64);
                let point = MultilinearPoint::expand_from_univariate(a, new.vars);
                compute_eval_eq_base::<KoalaBear, EF, true>(&point, &mut weights, coeff);
                let mut power = coeff * a.exp_u64(message_len);
                for slot in &mut covector[..old.randomness] {
                    *slot += power;
                    power *= a;
                }
                answers += coeff * value;
                coeff *= nu;
            }
            let mask_side = dot(&covector, &mask_message);
            sum += answers - mask_side;
            aux += mask_side;
            masks.push(Mask {
                coefficients: switch_coefficients,
                covector,
            });

            let (folded, new_gammas) = self.sumcheck_batch(
                fs,
                Message::Extension(message),
                &mut weights,
                &mut sum,
                &mut aux,
                &mut masks,
                batch,
                params.folding_pow_bits,
            );
            oracle_randomness = fold_columns(&fresh, new.randomness, &eval_eq(&new_gammas));
            (message, gammas, tree) = (folded, new_gammas, new_tree);
        }

        // Base case. The last oracle, folded, is the code of (message, oracle_randomness).
        let last = self.oracle(n_rounds);
        let fresh_message: Vec<EF> = random_vec(rng, message.len());
        let fresh_randomness: Vec<EF> = random_vec(rng, last.randomness);
        let matrix = encode(
            &fresh_message,
            &fresh_randomness,
            last.randomness,
            0,
            last.log_height() - log2_strict_usize(message.len()),
        );
        let (root, fresh_tree) = commit_rows(matrix, fs.hash_profile(), rng);
        fs.add_base_scalars(&root);
        let blinds: Vec<Vec<EF>> = masks.iter().map(|mask| random_vec(rng, mask.coefficients.len())).collect();
        let blind_codes = encode_masks(&blinds, self.mask_log_domain());
        let (root, blind_tree) = commit_rows(blind_codes, fs.hash_profile(), rng);
        fs.add_base_scalars(&root);

        // The relation on the blinds, fixed before the challenge that mixes in the secrets.
        let mut blind_claim = dot(&fresh_message, &weights);
        for (mask, blind) in masks.iter().zip(&blinds) {
            blind_claim += dot(&blind[..mask.covector.len()], &mask.covector);
        }
        fs.add_extension_scalar(blind_claim);
        let gamma: EF = fs.sample();

        let reveal =
            |blind: &[EF], secret: &[EF]| -> Vec<EF> { blind.iter().zip(secret).map(|(&b, &s)| b + gamma * s).collect() };
        let mut revealed = reveal(&fresh_message, &message);
        let mut final_message = evals_to_coeffs(&revealed);
        final_message.extend(reveal(&fresh_randomness, &oracle_randomness));
        fs.add_extension_scalars(&final_message);
        for (mask, blind) in masks.iter().zip(&blinds) {
            fs.add_extension_scalars(&reveal(blind, &mask.coefficients));
        }

        fs.pow_grinding(self.whir.final_query_pow_bits);
        let positions = fs.sample_in_range(last.log_height(), last.randomness);
        open(fs, &tree, &positions);
        open(fs, &fresh_tree, &positions);
        // The verifier checks one random combination of the masks, at the same positions.
        fs.duplex();
        let _combination: EF = fs.sample();
        fs.duplex();
        let positions = fs.sample_in_range(self.mask_log_domain(), self.mask_queries);
        for mask_tree in &mask_trees {
            open(fs, mask_tree, &positions);
        }
        open(fs, &blind_tree, &positions);

        // <revealed, W>, which the verifier derives from the relation, reduced to one point.
        let mut sum = dot(&revealed, &weights);
        while revealed.len() > 1 {
            let round_poly = compute_product_sumcheck_polynomial(&revealed, &weights, sum, |x: EF| vec![x]);
            fs.add_sumcheck_polynomial(&round_poly.coeffs, None);
            let r: EF = fs.sample();
            sum = round_poly.evaluate(r);
            revealed = fold_first(&revealed, r);
            weights = fold_first(&weights, r);
        }
    }
}

impl<EF: KoalaBearExtension + TwoAdicField> ZkWhirConfig<EF> {
    pub fn parse_commitment(&self, fs: &mut impl FSVerifier<EF>) -> ProofResult<[KoalaBear; DIGEST_ELEMS]> {
        read_root(fs)
    }

    /// Replays a masked sumcheck batch of `k` rounds and updates the relation. `masks` holds
    /// the covector of every mask, in the order the prover committed them.
    fn replay_batch(
        &self,
        fs: &mut impl FSVerifier<EF>,
        target: &mut EF,
        terms: &mut [Term<EF>],
        masks: &mut Vec<Vec<EF>>,
        challenges: &mut Vec<EF>,
        k: usize,
        pow_bits: usize,
    ) -> ProofResult<()> {
        let mask_sum = fs.next_extension_scalar()?;
        let eps: EF = fs.sample();
        let mut claim = eps * *target + mask_sum;
        let mut gammas = Vec::with_capacity(k);
        for _ in 0..k {
            // The transcript omits the constant coefficient: it follows from h(0) + h(1) = claim.
            let round_poly = fs.next_sumcheck_polynomial(self.ell_zk, claim, None)?;
            fs.check_pow_grinding(pow_bits)?;
            let gamma: EF = fs.sample();
            claim = horner(&round_poly, gamma);
            gammas.push(gamma);
        }
        let scale = eps * EF::TWO.exp_u64(k as u64).inverse();
        for covector in masks.iter_mut() {
            covector.iter_mut().for_each(|entry| *entry *= scale);
        }
        terms.iter_mut().for_each(|term| term.coeff *= eps);
        masks.extend(gammas.iter().map(|gamma| gamma.powers().collect_n(self.ell_zk)));
        challenges.extend(gammas);
        *target = claim;
        Ok(())
    }

    /// Reads rows of oracle `index` and folds each by the challenges of its sumcheck batch.
    fn read_folded_rows(
        &self,
        fs: &mut impl FSVerifier<EF>,
        root: &Root,
        index: usize,
        positions: &[usize],
        gammas: &[EF],
    ) -> ProofResult<Vec<EF>> {
        let oracle = self.oracle(index);
        let eq_gammas = eval_eq(gammas);
        let width = 1 << oracle.fold;
        Ok(if index == 0 {
            read_openings::<EF, KoalaBear>(fs, root, positions, oracle.log_height(), width)?
                .iter()
                .map(|row| fold_columns(row, 1, &eq_gammas)[0])
                .collect()
        } else {
            read_openings::<EF, EF>(fs, root, positions, oracle.log_height(), width)?
                .iter()
                .map(|row| fold_columns(row, 1, &eq_gammas)[0])
                .collect()
        })
    }

    /// Verifies an opening proof for `statement` against the commitment `root`. The statement
    /// must already be bound to the transcript.
    pub fn verify(
        &self,
        fs: &mut impl FSVerifier<EF>,
        root: &[KoalaBear; DIGEST_ELEMS],
        statement: Vec<SparseStatement<EF>>,
        pads: Option<&PadClaim<EF>>,
    ) -> ProofResult<Vec<EF>> {
        let n_rounds = self.n_rounds();
        if !valid_initial_statement(&statement, self.whir.num_variables)
            || pads.is_some_and(|pads| !pads.fits(&statement, self.whir.num_variables))
        {
            return Err(ProofError::InvalidProof);
        }
        fs.duplex();
        let alpha: EF = fs.sample();
        let mut terms = Vec::new();
        let mut target = EF::ZERO;
        let mut coeff = EF::ONE;
        for smt in &statement {
            for value in &smt.values {
                terms.push(Term {
                    selector: value.selector,
                    selector_vars: smt.selector_num_variables(),
                    point: smt.point.0.clone(),
                    is_next: smt.is_next,
                    coeff,
                    skip: 0,
                });
                target += coeff * value.value;
                coeff *= alpha;
            }
        }
        if let Some(pads) = pads {
            // ponytail: one term per pad; a verifier that counts multiplications evaluates
            // the covector's multilinear extension once instead.
            let (covector, pad_target) = pads.batched(alpha);
            target += pad_target;
            let n = self.whir.num_variables;
            terms.extend(covector.into_iter().enumerate().map(|(j, coeff)| pads.term(j, coeff, n)));
        }
        let mut masks = Vec::new();
        let mut challenges = Vec::new();
        // The trees of mask codes and how many each holds.
        let mut mask_roots = vec![(read_root(fs)?, self.oracle(0).fold)];
        self.replay_batch(
            fs,
            &mut target,
            &mut terms,
            &mut masks,
            &mut challenges,
            self.oracle(0).fold,
            self.whir.starting_folding_pow_bits,
        )?;
        let mut active_root = *root;

        for round in 0..n_rounds {
            let params = &self.whir.round_parameters[round];
            let (old, new) = (self.oracle(round), self.oracle(round + 1));
            let new_root = read_root(fs)?;
            mask_roots.push((read_root(fs)?, 1 + new.fold));
            let rhos: Vec<EF> = fs.sample_vec(params.ood_samples);
            let ood: Vec<(EF, EF)> = rhos
                .into_iter()
                .zip(fs.next_extension_scalars_vec(params.ood_samples)?)
                .collect();
            fs.check_pow_grinding(params.query_pow_bits)?;
            let indices = fs.sample_in_range(old.log_height(), old.randomness);
            let gammas = &challenges[challenges.len() - old.fold..];
            let values = self.read_folded_rows(fs, &active_root, round, &indices, gammas)?;
            fs.duplex();
            let nu: EF = fs.sample();

            let generator = KoalaBear::two_adic_generator(old.log_height());
            let queries = indices.iter().map(|&index| EF::from(generator.exp_u64(index as u64)));
            let answers = ood.iter().map(|&(rho, answer)| (rho, answer, old.randomness + params.ood_samples));
            let answers = answers.chain(queries.zip(&values).map(|(a, &value)| (a, value, old.randomness)));
            let mut covector = EF::zero_vec(old.randomness + params.ood_samples);
            let mut coeff = nu;
            for (a, answer, mask_slots) in answers {
                terms.push(Term {
                    selector: 0,
                    selector_vars: 0,
                    point: MultilinearPoint::expand_from_univariate(a, new.vars).0,
                    is_next: false,
                    coeff,
                    skip: challenges.len(),
                });
                let mut power = coeff * a.exp_u64(1 << new.vars);
                for slot in &mut covector[..mask_slots] {
                    *slot += power;
                    power *= a;
                }
                target += coeff * answer;
                coeff *= nu;
            }
            masks.push(covector);
            self.replay_batch(
                fs,
                &mut target,
                &mut terms,
                &mut masks,
                &mut challenges,
                new.fold,
                params.folding_pow_bits,
            )?;
            active_root = new_root;
        }

        // Base case: the reveals satisfy the relation, and they are what the oracles commit to.
        let last = self.oracle(n_rounds);
        let final_vars = last.vars - last.fold;
        let fresh_root = read_root(fs)?;
        let blind_root = read_root(fs)?;
        let blind_claim = fs.next_extension_scalar()?;
        let gamma: EF = fs.sample();
        // Coefficients of the code word: the message's, then the blinding.
        let final_message = fs.next_extension_scalars_vec((1 << final_vars) + last.randomness)?;
        let reveals = masks
            .iter()
            .map(|covector| fs.next_extension_scalars_vec(covector.len() + self.mask_queries))
            .collect::<ProofResult<Vec<_>>>()?;
        // blind_claim + gamma * target = <f*, W> + sum <xi*, u>
        let mut message_claim = blind_claim + gamma * target;
        for (reveal, covector) in reveals.iter().zip(&masks) {
            message_claim -= dot(&reveal[..covector.len()], covector);
        }

        fs.check_pow_grinding(self.whir.final_query_pow_bits)?;
        let positions = fs.sample_in_range(last.log_height(), last.randomness);
        let gammas = &challenges[challenges.len() - last.fold..];
        let values = self.read_folded_rows(fs, &active_root, n_rounds, &positions, gammas)?;
        let fresh = read_openings::<EF, EF>(fs, &fresh_root, &positions, last.log_height(), 1)?;
        let generator = KoalaBear::two_adic_generator(last.log_height());
        for ((&position, &value), fresh) in positions.iter().zip(&values).zip(&fresh) {
            let a = EF::from(generator.exp_u64(position as u64));
            if horner(&final_message, a) != fresh[0] + gamma * value {
                return Err(ProofError::InvalidProof);
            }
        }
        // Every reveal is blind + gamma * mask: one random combination of them, checked at
        // the same positions of every mask tree.
        fs.duplex();
        let combination: EF = fs.sample();
        fs.duplex();
        let log_domain = self.mask_log_domain();
        let positions = fs.sample_in_range(log_domain, self.mask_queries);
        let mut carried = vec![Vec::with_capacity(masks.len()); positions.len()];
        for (root, width) in &mask_roots {
            let rows = read_openings::<EF, EF>(fs, root, &positions, log_domain, *width)?;
            carried.iter_mut().zip(rows).for_each(|(all, row)| all.extend(row));
        }
        let blinds = read_openings::<EF, EF>(fs, &blind_root, &positions, log_domain, masks.len())?;
        let mut combined = EF::zero_vec(reveals.iter().map(Vec::len).max().unwrap_or(0));
        for (reveal, power) in reveals.iter().zip(combination.powers()) {
            combined.iter_mut().zip(reveal).for_each(|(dst, &c)| *dst += power * c);
        }
        let generator = KoalaBear::two_adic_generator(log_domain);
        for ((&position, carried), blinds) in positions.iter().zip(&carried).zip(&blinds) {
            let y = EF::from(generator.exp_u64(position as u64));
            let rows = blinds.iter().zip(carried).map(|(&blind, &mask)| blind + gamma * mask);
            let expected: EF = rows.zip(combination.powers()).map(|(row, power)| power * row).sum();
            if horner(&combined, y) != expected {
                return Err(ProofError::InvalidProof);
            }
        }

        let mut claim = message_claim;
        for _ in 0..final_vars {
            let round_poly = fs.next_sumcheck_polynomial(3, claim, None)?;
            let r: EF = fs.sample();
            claim = horner(&round_poly, r);
            challenges.push(r);
        }
        let coefficients = final_message[..1 << final_vars].to_vec();
        let message_at_point = MleRef::Extension(&coeffs_to_evals(coefficients)).evaluate(&MultilinearPoint(
            challenges[challenges.len() - final_vars..].to_vec(),
        ));
        let weights_at_point: EF = terms.iter().map(|term| term.evaluate(&challenges[term.skip..])).sum();
        if claim != message_at_point * weights_at_point {
            return Err(ProofError::InvalidProof);
        }
        Ok(challenges)
    }
}

#[cfg(test)]
mod tests {
    use koala_bear::QuinticExtensionFieldKB;
    use rand::{SeedableRng, rngs::StdRng};

    use super::*;

    type F = KoalaBear;
    type EF = QuinticExtensionFieldKB;

    /// Queries and their grinding reach the security level at the rate the blinding leaves
    /// (prover/profiles/upstream_100_zk.json, "direct").
    #[test]
    fn query_grinding_covers_the_blinded_rate() {
        let builder = WhirConfigBuilder {
            folding_factor: FoldingFactor::new(6, 4),
            soundness_type: SecurityAssumption::JohnsonBound,
            pow_bits: 22,
            max_num_variables_to_send_coeffs: 5,
            rs_domain_initial_reduction_factor: 2,
            security_level: 100,
            starting_log_inv_rate: 1,
        };
        for n_vars in 20..=25 {
            let config = ZkWhirConfig::<EF>::new(&builder, n_vars, 3, 6).unwrap();
            for i in 0..=config.n_rounds() {
                let Oracle { vars, fold, log_inv_rate, randomness } = config.oracle(i);
                let t = randomness as f64;
                let rate_bits = log_inv_rate as f64 - (1.0 + t / (1usize << (vars - fold)) as f64).log2();
                let log_c = WhirConfig::<EF>::compute_optimal_log_c_for_rate(&builder, EF::bits(), vars, log_inv_rate);
                let grinding = match config.whir.round_parameters.get(i) {
                    Some(round) => round.query_pow_bits,
                    None => config.whir.final_query_pow_bits,
                };
                let bits = t * (rate_bits / 2.0 - (1.0 + 2f64.powf(-log_c)).log2()) + grinding as f64;
                assert!(bits >= 100.0, "{n_vars} variables, oracle {i}: {bits}");
                assert!(grinding <= builder.pow_bits);
            }
        }
    }

    /// A tree is not a function of its rows: whoever knows them all still cannot recompute a
    /// digest on a path. Fails if the rows are hashed without their salts.
    #[test]
    fn rows_are_committed_with_salts() {
        let poseidon = symetric::ProofHashProfile::Poseidon1;
        let rows = || Matrix::new(ArenaVec::from_slice(&[1u32, 2, 3, 4, 5, 6].map(F::from_u32)), 3);
        let commit = |seed| commit_rows(rows(), poseidon, &mut StdRng::seed_from_u64(seed));
        let ((root, tree), (other_root, _)) = (commit(1), commit(2));
        assert_ne!(root, other_root);
        let (leaf, path) = tree.open(1);
        assert_eq!((&leaf[..3], leaf.len()), (&[4u32, 5, 6].map(F::from_u32)[..], leaf_width(3)));
        assert!(leaf.len() >= 3 + ZK_LEAF_SALT && leaf[3..].iter().all(|&salt| salt != F::ZERO));
        let dimension = Dimensions { width: leaf_width(3), height: 2 };
        assert!(merkle_verify::<F>(root, 1, dimension, leaf, &path, poseidon));
    }

    /// Pins the convention every other formula here rests on: what row `z` of an encoded column is.
    #[test]
    fn encode_is_the_blinded_code() {
        let mut rng = StdRng::seed_from_u64(1);
        // (rows per column, columns, rate, blinding coefficients): fewer and more than `rows`.
        for (log_rows, log_cols, log_inv_rate, t) in [(4, 2, 1, 5), (4, 0, 2, 16), (2, 1, 3, 6), (3, 2, 1, 1)] {
            let rows = 1usize << log_rows;
            let message: Vec<EF> = random_vec(&mut rng, rows << log_cols);
            let randomness: Vec<EF> = random_vec(&mut rng, t << log_cols);
            let matrix = encode(&message, &randomness, t, log_cols, log_inv_rate);
            let generator = F::two_adic_generator(log_rows + log_inv_rate);
            for z in 0..rows << log_inv_rate {
                let a = EF::from(generator.exp_u64(z as u64));
                for col in 0..1 << log_cols {
                    let expected = code_at(
                        &message[col * rows..(col + 1) * rows],
                        &randomness[col * t..(col + 1) * t],
                        a,
                    );
                    assert_eq!(matrix.values[(z << log_cols) + col], expected, "{log_rows} {t} {z} {col}");
                }
            }
        }
    }
}
