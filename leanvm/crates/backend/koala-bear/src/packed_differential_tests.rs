//! Differential test: every packed (SIMD) operation must agree, lane by lane, with the scalar field.
//!
//! Written against `<KoalaBear as Field>::Packing`, so it checks whichever backend is compiled in.

use field::{
    Field, PackedField, PackedFieldExtension, PackedFieldPow2, PackedValue, PrimeCharacteristicRing, PrimeField32,
};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

use crate::quintic_extension::extension::quintic_mul;
use crate::symmetric::Permutation;
use crate::{KoalaBear, PackedQuinticExtensionFieldKB, QuinticExtensionFieldKB, default_koalabear_poseidon1_16};

type P = <KoalaBear as Field>::Packing;
const W: usize = <P as PackedValue>::WIDTH;

/// A random scalar, biased towards the edge cases 0, 1, 2 and P - 1.
fn scalar(rng: &mut StdRng) -> KoalaBear {
    match rng.random_range(0..8) {
        0 => KoalaBear::ZERO,
        1 => KoalaBear::ONE,
        2 => KoalaBear::TWO,
        3 => KoalaBear::NEG_ONE,
        _ => rng.random(),
    }
}

fn packed(rng: &mut StdRng) -> P {
    P::from_fn(|_| scalar(rng))
}

#[track_caller]
fn check(got: P, want: impl Fn(usize) -> KoalaBear, what: &str) {
    for i in 0..W {
        assert_eq!(got.as_slice()[i], want(i), "{what}, lane {i}");
    }
}

fn check_dot_products<const N: usize>(u: [P; N], v: [P; N], coeffs: [KoalaBear; N]) {
    let naive = |i: usize, c: &dyn Fn(usize) -> KoalaBear| (0..N).map(|j| c(j) * v[j].as_slice()[i]).sum::<KoalaBear>();
    check(P::dot_product(&u, &v), |i| naive(i, &|j| u[j].as_slice()[i]), "dot_product");
    check(
        P::packed_linear_combination::<N>(&coeffs, &v),
        |i| naive(i, &|j| coeffs[j]),
        "packed_linear_combination",
    );
}

fn random_dot_products<const N: usize>(rng: &mut StdRng) {
    for _ in 0..100 {
        check_dot_products::<N>(
            core::array::from_fn(|_| packed(rng)),
            core::array::from_fn(|_| packed(rng)),
            core::array::from_fn(|_| scalar(rng)),
        );
    }
    // All products maximal: stresses the delayed-reduction accumulators.
    check_dot_products::<N>([P::NEG_ONE; N], [P::NEG_ONE; N], [KoalaBear::NEG_ONE; N]);
}

fn check_interleave<PF: PackedFieldPow2<Scalar = KoalaBear>>(a: PF, b: PF) {
    let (x, y) = (a.as_slice(), b.as_slice());
    let mut block_len = 1;
    while block_len < PF::WIDTH {
        let (r0, r1) = a.interleave(b, block_len);
        for k in 0..PF::WIDTH {
            let (block, offset) = (k / block_len, k % block_len);
            let (want0, want1) = if block % 2 == 0 {
                (x[k], x[k + block_len])
            } else {
                (y[(block - 1) * block_len + offset], y[k])
            };
            assert_eq!((r0.as_slice()[k], r1.as_slice()[k]), (want0, want1), "interleave {block_len}, lane {k}");
        }
        block_len *= 2;
    }
    let (r0, r1) = a.interleave(b, PF::WIDTH);
    assert_eq!((r0.as_slice(), r1.as_slice()), (x, y));
}

#[test]
fn packing_width() {
    #[cfg(any(
        all(target_arch = "aarch64", target_feature = "neon"),
        all(target_arch = "wasm32", target_feature = "simd128")
    ))]
    assert_eq!(W, 4);
    assert!(W.is_power_of_two());
}

#[test]
fn packed_ops_match_scalar() {
    let mut rng = StdRng::seed_from_u64(0);
    for _ in 0..5000 {
        let (a, b, s) = (packed(&mut rng), packed(&mut rng), scalar(&mut rng));
        let (x, y) = (a.as_slice(), b.as_slice());
        check(a + b, |i| x[i] + y[i], "add");
        check(a - b, |i| x[i] - y[i], "sub");
        check(-a, |i| -x[i], "neg");
        check(a * b, |i| x[i] * y[i], "mul");
        check(a + s, |i| x[i] + s, "add scalar");
        check(a - s, |i| x[i] - s, "sub scalar");
        check(a * s, |i| x[i] * s, "mul scalar");
        check(a.halve(), |i| x[i].halve(), "halve");
        check(a.double(), |i| x[i] + x[i], "double");
        check(a.square(), |i| x[i] * x[i], "square");
        check(a.cube(), |i| x[i] * x[i] * x[i], "cube");
        check(a.exp_const_u64::<5>(), |i| x[i].exp_u64(5), "exp 5");
        check(a.exp_const_u64::<7>(), |i| x[i].exp_u64(7), "exp 7");
        check(a.fused_sub_mul(b, s), |i| (x[i] - y[i]) * s, "fused_sub_mul");
        check_interleave(a, b);
    }
}

#[test]
fn packed_dot_products_match_scalar() {
    let mut rng = StdRng::seed_from_u64(1);
    random_dot_products::<1>(&mut rng);
    random_dot_products::<2>(&mut rng);
    random_dot_products::<3>(&mut rng);
    random_dot_products::<4>(&mut rng);
    random_dot_products::<5>(&mut rng);
    random_dot_products::<6>(&mut rng);
    random_dot_products::<7>(&mut rng);
    random_dot_products::<8>(&mut rng);
    random_dot_products::<9>(&mut rng);
    random_dot_products::<15>(&mut rng);
    random_dot_products::<16>(&mut rng);
    random_dot_products::<64>(&mut rng);

    // Carry cascade in the 5-term dot product (same inputs as the NEON regression test).
    let p = KoalaBear::ORDER_U32;
    let lhs = KoalaBear::new_array([p - 1, 1, 8, p - 3, p - 2]);
    let rhs = KoalaBear::new_array([p - 4, 9, p - 2, p - 5, 6]);
    check_dot_products::<5>(lhs.map(P::from), rhs.map(P::from), lhs);
}

#[test]
fn packed_poseidon_matches_scalar() {
    let poseidon = default_koalabear_poseidon1_16();
    let mut rng = StdRng::seed_from_u64(2);
    for _ in 0..20 {
        let input: [P; 16] = core::array::from_fn(|_| packed(&mut rng));
        let permuted = poseidon.permute(input);
        let mut compressed = input;
        poseidon.compress_in_place(&mut compressed);
        for i in 0..W {
            let scalar_input = input.map(|p| p.as_slice()[i]);
            assert_eq!(permuted.map(|p| p.as_slice()[i]), poseidon.permute(scalar_input));
            let mut scalar_compressed = scalar_input;
            poseidon.compress_in_place(&mut scalar_compressed);
            assert_eq!(compressed.map(|p| p.as_slice()[i]), scalar_compressed);
        }
    }
}

#[test]
fn quintic_extension_matches_generic() {
    let mut rng = StdRng::seed_from_u64(3);
    for _ in 0..500 {
        let a: [QuinticExtensionFieldKB; W] = core::array::from_fn(|_| rng.random());
        let b: [QuinticExtensionFieldKB; W] = core::array::from_fn(|_| rng.random());
        let s = scalar(&mut rng);
        let naive_dot = |u: &[KoalaBear; 5], v: &[KoalaBear; 5]| (0..5).map(|j| u[j] * v[j]).sum::<KoalaBear>();
        let want: Vec<_> = (0..W)
            .map(|i| QuinticExtensionFieldKB::new(quintic_mul(&a[i].value, &b[i].value, naive_dot)))
            .collect();

        // Scalar extension arithmetic (uses the packed base field internally when available).
        for i in 0..W {
            assert_eq!(a[i] * b[i], want[i]);
            assert_eq!((a[i] + b[i]).value, core::array::from_fn(|j| a[i].value[j] + b[i].value[j]));
            assert_eq!((a[i] - b[i]).value, core::array::from_fn(|j| a[i].value[j] - b[i].value[j]));
            assert_eq!((a[i] * s).value, a[i].value.map(|c| c * s));
        }

        // Packed extension arithmetic.
        let (pa, pb) = (
            PackedQuinticExtensionFieldKB::from_ext_slice(&a),
            PackedQuinticExtensionFieldKB::from_ext_slice(&b),
        );
        let got: Vec<QuinticExtensionFieldKB> = 
            PackedFieldExtension::<KoalaBear, QuinticExtensionFieldKB>::to_ext_lanes(pa * pb).collect();
        assert_eq!(got, want);
    }
}
