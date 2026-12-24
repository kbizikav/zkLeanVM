//! Zero knowledge for the interactive proofs that run before the polynomial opening.
//!
//! The prover commits, with its witness, to *pads*: uniformly random field elements nobody
//! else sees. Whatever the plain protocols would send in the clear is then replaced:
//!
//! - a value the verifier only uses linearly is sent with a pad added ([`ZkProver::seal`]);
//! - a sumcheck is run on `eps * (the plain summand) + (a random polynomial with pad
//!   coefficients)`, so its round polynomials are uniform ([`ZkProver::sumcheck`], the masking
//!   of Libra, eprint 2019/317);
//! - the values `v` of a non-linear check `y = f(v)` are opened on a line through pad values:
//!   the coefficients of `t -> f(v + t m)` are sealed, then `t` is sampled and `v + t m` sent
//!   ([`ZkProver::line`]).
//!
//! The verifier holds, instead of values, affine forms over the pads ([`Affine`]), and each of
//! its checks becomes a form that must vanish. `finish` combines them into one linear claim on
//! the pads, which the hiding opening proves together with the evaluation claims.
//!
//! Soundness of the line: `m` and the coefficients are fixed before `t`, and so is the true
//! `v` (it is what the committed polynomials evaluate to). A prover that sends `v + t m` for
//! the true `v` passes only if `y = f(v)`, up to `degree / |EF|`; one that sends anything
//! else has changed `v`, and the claims derived from it are false, as in the plain protocol.

use backend::*;

/// `constant + sum coefficient * pad[index]`
#[derive(Clone, Debug)]
pub struct Affine<EF> {
    pub constant: EF,
    pub pads: Vec<(usize, EF)>,
}

impl<EF: Field> Affine<EF> {
    pub fn constant(constant: EF) -> Self {
        Self { constant, pads: vec![] }
    }

    pub fn combine<'a>(parts: impl IntoIterator<Item = (EF, &'a Self)>) -> Self
    where
        EF: 'a,
    {
        let mut sum = Self::constant(EF::ZERO);
        for (scale, part) in parts {
            sum.constant += scale * part.constant;
            sum.pads.extend(part.pads.iter().map(|&(i, c)| (i, scale * c)));
        }
        sum
    }

    pub fn eval(&self, pads: &[EF]) -> EF {
        self.constant + self.pads.iter().map(|&(i, c)| c * pads[i]).sum::<EF>()
    }
}

/// A value the verifier computes with linearly: a field element, or the form of a hidden one.
pub trait LinearValue<EF>: Clone {
    fn constant(constant: EF) -> Self;
    fn add_scaled(&mut self, scale: EF, other: &Self);
}

impl<EF: Field> LinearValue<EF> for EF {
    fn constant(constant: EF) -> Self {
        constant
    }
    fn add_scaled(&mut self, scale: EF, other: &Self) {
        *self += scale * *other;
    }
}

impl<EF: Field> LinearValue<EF> for Affine<EF> {
    fn constant(constant: EF) -> Self {
        Self::constant(constant)
    }
    fn add_scaled(&mut self, scale: EF, other: &Self) {
        self.constant += scale * other.constant;
        self.pads.extend(other.pads.iter().map(|&(i, c)| (i, scale * c)));
    }
}

/// What prover and verifier both derive from the transcript: which pads are spent, and the
/// forms that must vanish.
#[derive(Debug)]
struct Ledger<EF> {
    next: usize,
    relations: Vec<Affine<EF>>,
}

impl<EF: Field> Ledger<EF> {
    fn alloc(&mut self, n: usize) -> usize {
        self.next += n;
        self.next - n
    }

    /// The masking polynomial of a sumcheck is `sum_j p_j(x_j)`; pad `first + j * (degree + 1)
    /// + c` is the coefficient of `X^c` in `p_j`. Returns its sum over the hypercube.
    fn mask_sum(first: usize, n_rounds: usize, degree: usize) -> Affine<EF> {
        // p_j(0) + p_j(1), over the 2^(n - 1) assignments of the other variables
        let scale = EF::TWO.exp_u64(n_rounds as u64 - 1);
        let pads = (0..n_rounds * (degree + 1))
            .map(|i| (first + i, if i % (degree + 1) == 0 { scale.double() } else { scale }))
            .collect();
        Affine { constant: EF::ZERO, pads }
    }

    /// The plain summand at the challenges, given the masked sumcheck's last value.
    fn unmask(first: usize, degree: usize, eps: EF, challenges: &[EF], value: EF) -> Option<Affine<EF>> {
        let scale = eps.try_inverse()?;
        let pads = challenges
            .iter()
            .enumerate()
            .flat_map(|(j, r)| {
                r.powers().take(degree + 1).enumerate().map(move |(c, power)| (first + j * (degree + 1) + c, -scale * power))
            })
            .collect();
        Some(Affine { constant: scale * value, pads })
    }

    /// `v = w - t m` and `f(v) = f(w) - sum_i t^i (sent_i - pad_i)`.
    fn line(m: usize, c: usize, t: EF, sent: &[EF], w: &[EF], f_w: EF) -> (Vec<Affine<EF>>, Affine<EF>) {
        let values = w.iter().enumerate().map(|(j, &w)| Affine { constant: w, pads: vec![(m + j, -t)] }).collect();
        let powers: Vec<EF> = t.powers().skip(1).take(sent.len()).collect();
        let image = Affine {
            constant: f_w - sent.iter().zip(&powers).map(|(&s, &power)| s * power).sum::<EF>(),
            pads: powers.iter().enumerate().map(|(i, &power)| (c + i, power)).collect(),
        };
        (values, image)
    }

    /// One claim `<pads, covector> = target` equivalent, up to `relations / |EF|`, to all of them.
    fn finish(&self, eta: EF) -> (Vec<EF>, EF) {
        let mut covector = EF::zero_vec(self.next);
        let mut target = EF::ZERO;
        for (relation, power) in self.relations.iter().zip(eta.powers()) {
            target -= power * relation.constant;
            for &(i, c) in &relation.pads {
                covector[i] += power * c;
            }
        }
        (covector, target)
    }
}

/// The sumcheck being masked.
#[derive(Debug)]
struct Mask<EF> {
    first: usize,
    degree: usize,
    n_rounds: usize,
    eps: EF,
    challenges: Vec<EF>,
    /// The round polynomial sent last, until its challenge is sampled.
    pending: Option<Vec<EF>>,
    value: EF,
}

/// A transcript that masks: the plain provers write to it as to any other.
#[derive(Debug)]
pub struct ZkProver<'a, EF: KoalaBearExtension, P: FSProver<EF>> {
    pub fs: &'a mut P,
    pads: &'a [EF],
    ledger: Ledger<EF>,
    mask: Option<Mask<EF>>,
}

impl<'a, EF: KoalaBearExtension, P: FSProver<EF>> ZkProver<'a, EF, P> {
    pub fn new(fs: &'a mut P, pads: &'a [EF]) -> Self {
        let ledger = Ledger { next: 0, relations: vec![] };
        Self { fs, pads, ledger, mask: None }
    }

    pub fn value(&self, form: &Affine<EF>) -> EF {
        form.eval(self.pads)
    }

    pub fn assert_zero(&mut self, form: Affine<EF>) {
        debug_assert_eq!(form.eval(self.pads), EF::ZERO);
        self.ledger.relations.push(form);
    }

    /// Sends `value` hidden; the verifier gets it as a form.
    pub fn seal(&mut self, value: EF) -> Affine<EF> {
        let pad = self.ledger.alloc(1);
        let sent = value + self.pads[pad];
        self.fs.add_extension_scalar(sent);
        Affine { constant: sent, pads: vec![(pad, EF::NEG_ONE)] }
    }

    /// Runs a plain sumcheck prover (`run`, on a summand of degree `degree` per variable whose
    /// sum is `claim`) masked. Returns the form of the summand at the challenges.
    pub fn sumcheck<R>(
        &mut self,
        n_rounds: usize,
        degree: usize,
        claim: &Affine<EF>,
        run: impl FnOnce(&mut Self) -> R,
    ) -> (R, Affine<EF>) {
        assert!(n_rounds > 0 && self.mask.is_none());
        let first = self.ledger.alloc(n_rounds * (degree + 1));
        self.fs.duplex();
        let eps: EF = self.fs.sample();
        let masked = Affine::combine([(eps, claim), (EF::ONE, &Ledger::mask_sum(first, n_rounds, degree))]);
        let value = masked.eval(self.pads);
        self.fs.add_extension_scalar(value);
        self.assert_zero(Affine::combine([(EF::ONE, &masked), (-value, &Affine::constant(EF::ONE))]));
        self.mask = Some(Mask { first, degree, n_rounds, eps, challenges: vec![], pending: None, value });
        let result = run(self);
        let mask = self.mask.take().unwrap();
        assert!(mask.challenges.len() == n_rounds && mask.pending.is_none());
        let unmasked = Ledger::unmask(first, degree, eps, &mask.challenges, mask.value);
        (result, unmasked.expect("a zero masking challenge"))
    }

    /// Opens `values` on a line; returns their forms and the form of `f(values)`, for an `f`
    /// of total degree at most `degree`.
    pub fn line(&mut self, values: &[EF], degree: usize, f: impl Fn(&[EF]) -> EF) -> (Vec<Affine<EF>>, Affine<EF>) {
        let m = self.ledger.alloc(values.len());
        let c = self.ledger.alloc(degree);
        let pads = self.pads;
        let direction = &pads[m..m + values.len()];
        let at = |t: EF| -> Vec<EF> { values.iter().zip(direction).map(|(&v, &m)| v + t * m).collect() };
        let samples: Vec<(PF<EF>, EF)> =
            (0..=degree).map(|t| (PF::<EF>::from_usize(t), f(&at(EF::from_usize(t))))).collect();
        let mut coefficients = DensePolynomial::lagrange_interpolation(&samples).unwrap().coeffs;
        coefficients.resize(degree + 1, EF::ZERO);
        let sent: Vec<EF> = (0..degree).map(|i| coefficients[i + 1] + pads[c + i]).collect();
        self.fs.add_extension_scalars(&sent);
        let t: EF = self.fs.sample();
        let w = at(t);
        self.fs.add_extension_scalars(&w);
        Ledger::line(m, c, t, &sent, &w, f(&w))
    }

    /// Number of pads spent, and the one claim on them left to prove.
    pub fn finish(self) -> (Vec<EF>, EF) {
        self.fs.duplex();
        let eta = self.fs.sample();
        self.ledger.finish(eta)
    }
}

impl<EF: KoalaBearExtension, P: FSProver<EF>> ChallengeSampler<EF> for ZkProver<'_, EF, P> {
    fn sample_vec(&mut self, len: usize) -> Vec<EF> {
        let sampled = self.fs.sample_vec(len);
        // The challenge after a round polynomial is that round's.
        if let Some(mask) = &mut self.mask {
            if let Some(polynomial) = mask.pending.take() {
                assert_eq!(len, 1, "a sumcheck round takes one challenge");
                mask.value = DensePolynomial::new(polynomial).evaluate(sampled[0]);
                mask.challenges.push(sampled[0]);
            }
        }
        sampled
    }

    fn sample_in_range(&mut self, bits: usize, n_samples: usize) -> Vec<usize> {
        self.fs.sample_in_range(bits, n_samples)
    }
}

impl<EF: KoalaBearExtension, P: FSProver<EF>> FSProver<EF> for ZkProver<'_, EF, P> {
    fn hash_profile(&self) -> ProofHashProfile {
        self.fs.hash_profile()
    }
    fn state(&self) -> String {
        self.fs.state()
    }
    /// With pads, everything sent goes through [`Self::seal`], [`Self::line`] or
    /// [`Self::sumcheck`]: a value written here would reach the verifier unmasked.
    fn add_base_scalars(&mut self, scalars: &[PF<EF>]) {
        assert!(self.pads.is_empty(), "a value sent in the clear in a masked proof");
        self.fs.add_base_scalars(scalars);
    }
    fn observe_scalars(&mut self, scalars: &[PF<EF>]) {
        self.fs.observe_scalars(scalars);
    }
    fn duplex(&mut self) {
        self.fs.duplex();
    }
    fn pow_grinding(&mut self, bits: usize) {
        self.fs.pow_grinding(bits);
    }
    fn hint_merkle_paths_base(&mut self, paths: Vec<MerklePath<PF<EF>, PF<EF>>>) {
        self.fs.hint_merkle_paths_base(paths);
    }

    fn add_sumcheck_polynomial(&mut self, coeffs: &[EF], eq_alpha: Option<EF>) {
        let Some(mask) = &mut self.mask else {
            assert!(self.pads.is_empty(), "a sumcheck run unmasked in a masked proof");
            return self.fs.add_sumcheck_polynomial(coeffs, eq_alpha);
        };
        assert!(mask.pending.is_none());
        let mut round = eq_alpha.map_or_else(|| coeffs.to_vec(), |alpha| expand_bare_to_full(coeffs, alpha));
        assert!(round.len() <= mask.degree + 1);
        round.resize(mask.degree + 1, EF::ZERO);
        round.iter_mut().for_each(|c| *c *= mask.eps);

        // The masking polynomial summed over the variables still free: the masks already
        // bound, this round's, and the later ones.
        let pads = &self.pads[mask.first..];
        let p = |j: usize| &pads[j * (mask.degree + 1)..(j + 1) * (mask.degree + 1)];
        let i = mask.challenges.len();
        let free = EF::TWO.exp_u64((mask.n_rounds - 1 - i) as u64);
        let past: EF = (0..i).map(|j| DensePolynomial::new(p(j).to_vec()).evaluate(mask.challenges[j])).sum();
        let later: EF = (i + 1..mask.n_rounds).map(|j| p(j)[0] + p(j).iter().copied().sum::<EF>()).sum();
        round[0] += free * (past + later.halve());
        round.iter_mut().zip(p(i)).for_each(|(c, &pad)| *c += free * pad);

        self.fs.add_sumcheck_polynomial(&round, None);
        mask.pending = Some(round);
    }
}

/// The verifier's side of [`ZkProver`].
#[derive(Debug)]
pub struct ZkVerifier<'a, EF: KoalaBearExtension, V: FSVerifier<EF>> {
    pub fs: &'a mut V,
    ledger: Ledger<EF>,
}

impl<'a, EF: KoalaBearExtension, V: FSVerifier<EF>> ZkVerifier<'a, EF, V> {
    pub fn new(fs: &'a mut V) -> Self {
        let ledger = Ledger { next: 0, relations: vec![] };
        Self { fs, ledger }
    }

    pub fn assert_zero(&mut self, form: Affine<EF>) {
        self.ledger.relations.push(form);
    }

    pub fn seal(&mut self) -> ProofResult<Affine<EF>> {
        let pad = self.ledger.alloc(1);
        Ok(Affine { constant: self.fs.next_extension_scalar()?, pads: vec![(pad, EF::NEG_ONE)] })
    }

    /// Returns the challenges, in round order, and the form of the summand there.
    pub fn sumcheck(&mut self, n_rounds: usize, degree: usize, claim: &Affine<EF>) -> ProofResult<(Vec<EF>, Affine<EF>)> {
        assert!(n_rounds > 0);
        let first = self.ledger.alloc(n_rounds * (degree + 1));
        self.fs.duplex();
        let eps: EF = self.fs.sample();
        let value = self.fs.next_extension_scalar()?;
        self.ledger.relations.push(Affine::combine([
            (eps, claim),
            (EF::ONE, &Ledger::mask_sum(first, n_rounds, degree)),
            (-value, &Affine::constant(EF::ONE)),
        ]));
        let last = sumcheck_verify(self.fs, n_rounds, degree, value, None)?;
        let unmasked = Ledger::unmask(first, degree, eps, &last.point.0, last.value).ok_or(ProofError::InvalidProof)?;
        Ok((last.point.0, unmasked))
    }

    pub fn line(&mut self, len: usize, degree: usize, f: impl Fn(&[EF]) -> EF) -> ProofResult<(Vec<Affine<EF>>, Affine<EF>)> {
        let m = self.ledger.alloc(len);
        let c = self.ledger.alloc(degree);
        let sent = self.fs.next_extension_scalars_vec(degree)?;
        let t: EF = self.fs.sample();
        let w = self.fs.next_extension_scalars_vec(len)?;
        Ok(Ledger::line(m, c, t, &sent, &w, f(&w)))
    }

    pub fn finish(self) -> (Vec<EF>, EF) {
        self.fs.duplex();
        let eta = self.fs.sample();
        self.ledger.finish(eta)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type EF = QuinticExtensionFieldKB;

    /// With pads, a plain value written to the transcript would reach the verifier unmasked.
    #[test]
    #[should_panic(expected = "in the clear")]
    fn a_masked_proof_sends_nothing_in_the_clear() {
        let mut fs = ProverState::<EF, _>::new(get_poseidon16().clone(), Default::default());
        let pads = [EF::ONE; 4];
        ZkProver::new(&mut fs, &pads).add_extension_scalar(EF::TWO);
    }

    /// A sumcheck outside [`ZkProver::sumcheck`] would send its plain round polynomials.
    #[test]
    #[should_panic(expected = "unmasked")]
    fn a_masked_proof_runs_no_plain_sumcheck() {
        let mut fs = ProverState::<EF, _>::new(get_poseidon16().clone(), Default::default());
        let pads = [EF::ONE; 4];
        ZkProver::new(&mut fs, &pads).add_sumcheck_polynomial(&[EF::ONE, EF::TWO], None);
    }

    /// Without pads the prover is the plain one, and writes what it is given.
    #[test]
    fn a_plain_proof_sends_values() {
        let mut fs = ProverState::<EF, _>::new(get_poseidon16().clone(), Default::default());
        ZkProver::new(&mut fs, &[]).add_extension_scalar(EF::TWO);
        assert_eq!(fs.into_proof().transcript_mut().len(), 5);
    }
}
