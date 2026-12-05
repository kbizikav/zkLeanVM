// Credits: Plonky3 (https://github.com/Plonky3/Plonky3) (MIT and Apache-2.0 licenses).

//! WebAssembly SIMD (`simd128`) packing. Mirrors the NEON backend (same width, same trait
//! surface); the arithmetic uses widening multiplies as `sqdmulh` has no wasm equivalent.

use alloc::vec::Vec;
use core::arch::wasm32::{self, v128};
use core::iter::{Product, Sum};
use core::mem::transmute;
use core::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use field::op_assign_macros::{
    impl_add_assign, impl_add_base_field, impl_div_methods, impl_mul_base_field, impl_mul_methods, impl_packed_value,
    impl_rng, impl_sub_assign, impl_sub_base_field, impl_sum_prod_base_field, ring_sum,
};
use field::{
    Algebra, Field, InjectiveMonomial, PackedField, PackedFieldPow2, PackedValue, PermutationMonomial,
    PrimeCharacteristicRing, impl_packed_field_pow_2,
};
use rand::Rng;
use rand::distr::{Distribution, StandardUniform};
use utils::reconstitute_from_base;

use super::utils::{halve_wasm, interleave_u32, interleave_u64, mod_add, mod_sub};
use crate::{FieldParameters, MontyField31, PackedMontyParameters, RelativelyPrimePower};

const WIDTH: usize = 4;

pub trait MontyParametersWasm {
    const PACKED_P: v128;
    const PACKED_MU: v128;
}

/// A trait to allow functions to be generic over scalar `MontyField31` and packed `PackedMontyField31Wasm`.
trait IntoVec<P: PackedMontyParameters>: Copy {
    /// Convert the value to a SIMD vector, broadcasting if it's a scalar.
    fn into_vec(self) -> v128;
}

impl<P: PackedMontyParameters> IntoVec<P> for PackedMontyField31Wasm<P> {
    #[inline(always)]
    fn into_vec(self) -> v128 {
        self.to_vector()
    }
}

impl<P: PackedMontyParameters> IntoVec<P> for MontyField31<P> {
    #[inline(always)]
    fn into_vec(self) -> v128 {
        // Broadcast the scalar value to all lanes of the vector.
        wasm32::u32x4_splat(self.value)
    }
}

/// Vectorized WebAssembly SIMD implementation of `MontyField31` arithmetic.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)] // Needed to make `transmute`s safe.
#[must_use]
pub struct PackedMontyField31Wasm<PMP: PackedMontyParameters>(pub [MontyField31<PMP>; WIDTH]);

impl<PMP: PackedMontyParameters> PackedMontyField31Wasm<PMP> {
    /// Get an arch-specific vector representing the packed values.
    #[inline]
    #[must_use]
    pub(crate) fn to_vector(self) -> v128 {
        unsafe {
            // Safety: `MontyField31` is `repr(transparent)` so it can be transmuted to `u32`. It
            // follows that `[MontyField31; WIDTH]` can be transmuted to `[u32; WIDTH]`, which can be
            // transmuted to `v128`, since arrays are guaranteed to be contiguous in memory.
            // Finally `PackedMontyField31Wasm` is `repr(transparent)` so it can be transmuted to
            // `[MontyField31; WIDTH]`.
            transmute(self)
        }
    }

    /// Make a packed field vector from an arch-specific vector.
    ///
    /// SAFETY: The caller must ensure that each element of `vector` represents a valid `MontyField31`.
    /// In particular, each element of vector must be in `0..P` (canonical form).
    #[inline]
    pub(crate) unsafe fn from_vector(vector: v128) -> Self {
        unsafe {
            // Safety: It is up to the user to ensure that elements of `vector` represent valid
            // `MontyField31` values. We must only reason about memory representations. `v128` can be
            // transmuted to `[u32; WIDTH]`, which can be transmuted to `[MontyField31; WIDTH]` (since
            // `MontyField31` is `repr(transparent)`), which in turn can be transmuted to
            // `PackedMontyField31Wasm` (since `PackedMontyField31Wasm` is also `repr(transparent)`).
            transmute(vector)
        }
    }

    /// Copy `value` to all positions in a packed vector. This is the same as
    /// `From<MontyField31>::from`, but `const`.
    #[inline]
    pub(crate) const fn broadcast(value: MontyField31<PMP>) -> Self {
        Self([value; WIDTH])
    }
}

impl<PMP: PackedMontyParameters> From<MontyField31<PMP>> for PackedMontyField31Wasm<PMP> {
    #[inline]
    fn from(value: MontyField31<PMP>) -> Self {
        Self::broadcast(value)
    }
}

impl<PMP: PackedMontyParameters> Add for PackedMontyField31Wasm<PMP> {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        let res = mod_add(self.to_vector(), rhs.to_vector(), PMP::PACKED_P);
        unsafe {
            // Safety: `mod_add` returns values in canonical form when given values in canonical form.
            Self::from_vector(res)
        }
    }
}

impl<PMP: PackedMontyParameters> Sub for PackedMontyField31Wasm<PMP> {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        let res = mod_sub(self.to_vector(), rhs.to_vector(), PMP::PACKED_P);
        unsafe {
            // Safety: `mod_sub` returns values in canonical form when given values in canonical form.
            Self::from_vector(res)
        }
    }
}

impl<PMP: PackedMontyParameters> Neg for PackedMontyField31Wasm<PMP> {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        let res = neg::<PMP>(self.to_vector());
        unsafe {
            // Safety: `neg` returns values in canonical form when given values in canonical form.
            Self::from_vector(res)
        }
    }
}

impl<PMP: PackedMontyParameters> Mul for PackedMontyField31Wasm<PMP> {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let res = mul::<PMP>(self.to_vector(), rhs.to_vector());
        unsafe {
            // Safety: `mul` returns values in canonical form when given values in canonical form.
            Self::from_vector(res)
        }
    }
}

impl_add_assign!(PackedMontyField31Wasm, (PackedMontyParameters, PMP));
impl_sub_assign!(PackedMontyField31Wasm, (PackedMontyParameters, PMP));
impl_mul_methods!(PackedMontyField31Wasm, (FieldParameters, FP));
ring_sum!(PackedMontyField31Wasm, (FieldParameters, FP));
impl_rng!(PackedMontyField31Wasm, (PackedMontyParameters, PMP));

impl<FP: FieldParameters> PrimeCharacteristicRing for PackedMontyField31Wasm<FP> {
    type PrimeSubfield = MontyField31<FP>;

    const ZERO: Self = Self::broadcast(MontyField31::ZERO);
    const ONE: Self = Self::broadcast(MontyField31::ONE);
    const TWO: Self = Self::broadcast(MontyField31::TWO);
    const NEG_ONE: Self = Self::broadcast(MontyField31::NEG_ONE);

    #[inline]
    fn from_prime_subfield(f: Self::PrimeSubfield) -> Self {
        f.into()
    }

    #[inline]
    fn halve(&self) -> Self {
        let halved = halve_wasm::<FP>(self.to_vector());
        unsafe {
            // Safety: `halve_wasm` returns values in canonical form when given values in canonical form.
            Self::from_vector(halved)
        }
    }

    #[inline]
    fn cube(&self) -> Self {
        let res = cube::<FP>(self.to_vector());
        unsafe {
            // Safety: `cube` returns values in canonical form when given values in canonical form.
            Self::from_vector(res)
        }
    }

    #[inline(always)]
    fn dot_product<const N: usize>(u: &[Self; N], v: &[Self; N]) -> Self {
        general_dot_product::<_, _, _, N>(u, v)
    }

    #[inline(always)]
    fn zero_vec(len: usize) -> Vec<Self> {
        // SAFETY: this is a repr(transparent) wrapper around an array.
        unsafe { reconstitute_from_base(MontyField31::<FP>::zero_vec(len * WIDTH)) }
    }

    #[inline(always)]
    fn exp_const_u64<const POWER: u64>(&self) -> Self {
        // We provide specialised code for the powers 3, 5, 7 as these turn up regularly.
        // The other powers could be specialised similarly but we ignore this for now.
        match POWER {
            0 => Self::ONE,
            1 => *self,
            2 => self.square(),
            3 => self.cube(),
            4 => self.square().square(),
            5 => unsafe {
                // Safety: `exp_5` returns values in canonical form when given values in canonical form.
                Self::from_vector(exp_5::<FP>(self.to_vector()))
            },
            6 => self.square().cube(),
            7 => unsafe {
                // Safety: `exp_7` returns values in canonical form when given values in canonical form.
                Self::from_vector(exp_7::<FP>(self.to_vector()))
            },
            _ => self.exp_u64(POWER),
        }
    }
}

impl_add_base_field!(PackedMontyField31Wasm, MontyField31, (PackedMontyParameters, PMP));
impl_sub_base_field!(PackedMontyField31Wasm, MontyField31, (PackedMontyParameters, PMP));
impl_mul_base_field!(PackedMontyField31Wasm, MontyField31, (PackedMontyParameters, PMP));
impl_div_methods!(PackedMontyField31Wasm, MontyField31, (FieldParameters, FP));
impl_sum_prod_base_field!(PackedMontyField31Wasm, MontyField31, (FieldParameters, FP));

impl<FP: FieldParameters> Algebra<MontyField31<FP>> for PackedMontyField31Wasm<FP> {}

impl<FP: FieldParameters> PackedMontyField31Wasm<FP> {
    /// Compute the dot product of a packed vector with a scalar vector.
    #[inline(always)]
    pub fn mixed_dot_product<const N: usize>(lhs: &[Self; N], rhs: &[MontyField31<FP>; N]) -> Self {
        general_dot_product::<_, _, _, N>(lhs, rhs)
    }
}

impl<FP: FieldParameters + RelativelyPrimePower<D>, const D: u64> InjectiveMonomial<D> for PackedMontyField31Wasm<FP> {}

impl<FP: FieldParameters + RelativelyPrimePower<D>, const D: u64> PermutationMonomial<D>
    for PackedMontyField31Wasm<FP>
{
    fn injective_exp_root_n(&self) -> Self {
        FP::exp_root_d(*self)
    }
}

/// The low 32 bits of each 64-bit lane of `(lo, hi)`.
#[inline(always)]
#[must_use]
fn lo32(lo: v128, hi: v128) -> v128 {
    wasm32::i32x4_shuffle::<0, 2, 4, 6>(lo, hi)
}

/// The high 32 bits of each 64-bit lane of `(lo, hi)`.
#[inline(always)]
#[must_use]
fn hi32(lo: v128, hi: v128) -> v128 {
    wasm32::i32x4_shuffle::<1, 3, 5, 7>(lo, hi)
}

/// Unsigned 32x32 -> 64 products of the four lanes, as `(lanes 0 & 1, lanes 2 & 3)`.
#[inline(always)]
#[must_use]
fn widening_mul(a: v128, b: v128) -> (v128, v128) {
    (
        wasm32::u64x2_extmul_low_u32x4(a, b),
        wasm32::u64x2_extmul_high_u32x4(a, b),
    )
}

/// Reduce signed 32-bit integers in `(-P, P)` to canonical form `[0, P)`.
#[inline(always)]
#[must_use]
fn canonicalize<MPWasm: MontyParametersWasm>(d: v128) -> v128 {
    // If `d` is negative (a large u32), `d + P` is correct. Otherwise `d < d + P` is correct.
    wasm32::u32x4_min(d, wasm32::i32x4_add(d, MPWasm::PACKED_P))
}

// MONTGOMERY MULTIPLICATION
//   The reduction is the one of the NEON backend (see `aarch64_neon/packing.rs` for the proof):
//
// Constants: P < 2^31
//            B = 2^32
//            μ = P^-1 mod B
// Input: -P^2 <= C <= P^2
// Output: -P < D < P such that D = C B^-1 (mod P)
// Algorithm:
//   1. Q := smod_B(μ C)
//   2. D := (C - Q P) / B
//
// NEON gets the high halves of `C` and `Q P` with `sqdmulh`. Here both are full signed 64-bit
// products; `C - Q P` fits in an `i64`, is divisible by `B`, and its high 32 bits are `D`.

#[inline]
#[must_use]
fn mulby_mu<MPWasm: MontyParametersWasm>(val: v128) -> v128 {
    wasm32::i32x4_mul(val, MPWasm::PACKED_MU)
}

/// Multiply MontyField31 field elements.
///
/// Inputs must be signed 32-bit integers in the range [-P, P].
/// Outputs will be a unsigned 32-bit integers in canonical form [0, ..., P).
#[inline]
#[must_use]
fn mul<MPWasm: MontyParametersWasm>(lhs: v128, rhs: v128) -> v128 {
    let mu_rhs = mulby_mu::<MPWasm>(rhs);
    mul_with_precomp::<MPWasm, true>(lhs, rhs, mu_rhs)
}

/// Multiply MontyField31 field elements using precomputation.
///
/// Allows us to reuse `mu_rhs`.
///
/// Both `lhs` and `rhs` must be signed 32-bit integers in the range [-P, P].
/// `mu_rhs` must be equal to `MPWasm::PACKED_MU * rhs mod 2^32`
///
/// Output will be signed 32-bit integers either in (-P, P) if CANONICAL is set to false
/// or in [0, P) if CANONICAL is set to true.
#[inline]
#[must_use]
fn mul_with_precomp<MPWasm: MontyParametersWasm, const CANONICAL: bool>(lhs: v128, rhs: v128, mu_rhs: v128) -> v128 {
    // Form `Q`.
    let q = wasm32::i32x4_mul(lhs, mu_rhs);

    // `C - Q P` for lanes 0 & 1, then lanes 2 & 3.
    let d_l = wasm32::i64x2_sub(
        wasm32::i64x2_extmul_low_i32x4(lhs, rhs),
        wasm32::i64x2_extmul_low_i32x4(q, MPWasm::PACKED_P),
    );
    let d_h = wasm32::i64x2_sub(
        wasm32::i64x2_extmul_high_i32x4(lhs, rhs),
        wasm32::i64x2_extmul_high_i32x4(q, MPWasm::PACKED_P),
    );
    let d = hi32(d_l, d_h);

    // This branch will be removed by the compiler.
    if CANONICAL { canonicalize::<MPWasm>(d) } else { d }
}

/// Take cube of MontyField31 field elements.
///
/// Inputs must be signed 32-bit integers in the range [-P, P].
/// Outputs will be a unsigned 32-bit integers in canonical form [0, ..., P).
#[inline]
#[must_use]
fn cube<MPWasm: MontyParametersWasm>(val: v128) -> v128 {
    let mu_val = mulby_mu::<MPWasm>(val);

    let val_2 = mul_with_precomp::<MPWasm, false>(val, val, mu_val);
    mul_with_precomp::<MPWasm, true>(val_2, val, mu_val)
}

/// Take the fifth power of the MontyField31 field elements.
///
/// Inputs must be signed 32-bit integers in the range [-P, P].
/// Outputs will be a unsigned 32-bit integers in canonical form [0, ..., P).
#[inline]
#[must_use]
fn exp_5<MPWasm: MontyParametersWasm>(val: v128) -> v128 {
    let mu_val = mulby_mu::<MPWasm>(val);

    let val_2 = mul_with_precomp::<MPWasm, false>(val, val, mu_val);

    // mu_val_2 and val_3 can be computed in parallel.
    let mu_val_2 = mulby_mu::<MPWasm>(val_2);
    let val_3 = mul_with_precomp::<MPWasm, false>(val_2, val, mu_val);

    mul_with_precomp::<MPWasm, true>(val_3, val_2, mu_val_2)
}

/// Take the seventh power of the MontyField31 field elements.
///
/// Inputs must be signed 32-bit integers in the range [-P, P].
/// Outputs will be a unsigned 32-bit integers in canonical form [0, ..., P).
#[inline]
#[must_use]
fn exp_7<MPWasm: MontyParametersWasm>(val: v128) -> v128 {
    let mu_val = mulby_mu::<MPWasm>(val);

    let val_2 = mul_with_precomp::<MPWasm, false>(val, val, mu_val);

    // mu_val_2, val_4 and val_3, mu_val_3 can be computed in parallel.
    let mu_val_2 = mulby_mu::<MPWasm>(val_2);
    let val_3 = mul_with_precomp::<MPWasm, false>(val_2, val, mu_val);

    let mu_val_3 = mulby_mu::<MPWasm>(val_3);
    let val_4 = mul_with_precomp::<MPWasm, false>(val_2, val_2, mu_val_2);

    mul_with_precomp::<MPWasm, true>(val_4, val_3, mu_val_3)
}

/// Negate a vector of Monty31 field elements in canonical form.
/// If the inputs are not in canonical form, the result is undefined.
#[inline]
#[must_use]
fn neg<MPWasm: MontyParametersWasm>(val: v128) -> v128 {
    //   We want to return (-val) mod P. This is equivalent to returning `0` if `val = 0` and
    // `P - val` otherwise, since `val` is in `0, ..., P - 1`.
    let t = wasm32::i32x4_sub(MPWasm::PACKED_P, val);
    let is_zero = wasm32::i32x4_eq(val, wasm32::i32x4_splat(0));
    wasm32::v128_andnot(t, is_zero)
}

impl_packed_value!(
    PackedMontyField31Wasm,
    MontyField31,
    WIDTH,
    (PackedMontyParameters, PMP)
);

unsafe impl<FP: FieldParameters> PackedField for PackedMontyField31Wasm<FP> {
    type Scalar = MontyField31<FP>;

    #[inline]
    fn packed_linear_combination<const N: usize>(coeffs: &[Self::Scalar], vecs: &[Self]) -> Self {
        general_dot_product::<_, _, _, N>(coeffs, vecs)
    }

    /// Fused `(self - rhs) * scalar` that skips the intermediate modular reduction on the
    /// subtraction. This is valid because `x - y` with `x, y ∈ [0, P)` lies in `(-P, P)` as an
    /// `i32` — exactly the signed input range that Montgomery multiplication accepts.
    #[inline]
    fn fused_sub_mul(self, rhs: Self, scalar: Self::Scalar) -> Self {
        let diff = wasm32::i32x4_sub(self.to_vector(), rhs.to_vector());
        let res = mul::<FP>(diff, wasm32::u32x4_splat(scalar.value));
        unsafe {
            // Safety: `mul` returns values in canonical form [0, P).
            Self::from_vector(res)
        }
    }
}

impl_packed_field_pow_2!(
    PackedMontyField31Wasm, (FieldParameters, FP);
    [
        (1, interleave_u32),
        (2, interleave_u64),
    ],
    WIDTH
);

/// Montgomery-reduce the 64-bit values `c_hi * 2^32 + c_lo`, given `c_hi` in `[0, P)`.
///
/// Output is in canonical form `[0, P)`.
#[inline(always)]
#[must_use]
fn monty_reduce_split<P: MontyParametersWasm>(c_lo: v128, c_hi: v128) -> v128 {
    // q ≡ c_lo ⋅ μ (mod 2^{32}), so that q⋅P ≡ c_lo (mod 2^{32}).
    let q = wasm32::i32x4_mul(c_lo, P::PACKED_MU);

    // (q⋅P)_hi = high 32 bits of q⋅P per lane (exact unsigned widening multiply). It is < P.
    let (qp_l, qp_h) = widening_mul(q, P::PACKED_P);
    let qp_hi = hi32(qp_l, qp_h);

    // d = (C - q⋅P) / B lies in (-P, P).
    canonicalize::<P>(wasm32::i32x4_sub(c_hi, qp_hi))
}

/// Reduce unsigned 32-bit integers in `[0, 2P)` to `[0, P)`.
#[inline(always)]
#[must_use]
fn reduce_2p<P: MontyParametersWasm>(val: v128) -> v128 {
    wasm32::u32x4_min(val, wasm32::i32x4_sub(val, P::PACKED_P))
}

/// Compute the elementary function `l0*r0 + l1*r1` given four inputs
/// in canonical form.
#[inline]
fn dot_product_2<P, LHS, RHS>(lhs: &[LHS; 2], rhs: &[RHS; 2]) -> PackedMontyField31Wasm<P>
where
    P: FieldParameters + MontyParametersWasm,
    LHS: IntoVec<P>,
    RHS: IntoVec<P>,
{
    // Accumulate the full 64-bit sum C = l0*r0 + l1*r1.
    let (l0, h0) = widening_mul(lhs[0].into_vec(), rhs[0].into_vec());
    let (l1, h1) = widening_mul(lhs[1].into_vec(), rhs[1].into_vec());
    let sum_l = wasm32::i64x2_add(l0, l1);
    let sum_h = wasm32::i64x2_add(h0, h1);

    // Since C < 2P^2 and P < 2^{31}, c_hi = C >> 32 is already < P.
    let res = monty_reduce_split::<P>(lo32(sum_l, sum_h), hi32(sum_l, sum_h));
    unsafe {
        // Safety: `monty_reduce_split` returns values in canonical form [0, P).
        PackedMontyField31Wasm::from_vector(res)
    }
}

/// A general fast dot product implementation.
#[inline(always)]
fn general_dot_product<P, LHS, RHS, const N: usize>(lhs: &[LHS], rhs: &[RHS]) -> PackedMontyField31Wasm<P>
where
    P: FieldParameters + MontyParametersWasm,
    LHS: IntoVec<P> + Into<PackedMontyField31Wasm<P>>,
    RHS: IntoVec<P> + Into<PackedMontyField31Wasm<P>>,
{
    assert_eq!(lhs.len(), N);
    assert_eq!(rhs.len(), N);
    match N {
        0 => PackedMontyField31Wasm::<P>::ZERO,
        1 => lhs[0].into() * rhs[0].into(),
        2 => dot_product_2(&[lhs[0], lhs[1]], &[rhs[0], rhs[1]]),
        3 => {
            let lhs_packed = [
                lhs[0].into(),
                lhs[1].into(),
                lhs[2].into(),
                PackedMontyField31Wasm::<P>::ZERO,
            ];
            let rhs_packed = [
                rhs[0].into(),
                rhs[1].into(),
                rhs[2].into(),
                PackedMontyField31Wasm::<P>::ZERO,
            ];
            dot_product_4(&lhs_packed, &rhs_packed)
        }
        4 => dot_product_4(&[lhs[0], lhs[1], lhs[2], lhs[3]], &[rhs[0], rhs[1], rhs[2], rhs[3]]),
        5 => dot_product_5(
            &[lhs[0], lhs[1], lhs[2], lhs[3], lhs[4]],
            &[rhs[0], rhs[1], rhs[2], rhs[3], rhs[4]],
        ),
        64 => {
            let sum_4s: [PackedMontyField31Wasm<P>; 16] = core::array::from_fn(|i| {
                let start = i * 4;
                dot_product_4(
                    &[lhs[start], lhs[start + 1], lhs[start + 2], lhs[start + 3]],
                    &[rhs[start], rhs[start + 1], rhs[start + 2], rhs[start + 3]],
                )
            });
            PackedMontyField31Wasm::<P>::sum_array::<16>(&sum_4s)
        }
        _ => {
            // Initialize accumulator with the first chunk of 4.
            let mut acc = dot_product_4(&[lhs[0], lhs[1], lhs[2], lhs[3]], &[rhs[0], rhs[1], rhs[2], rhs[3]]);

            // Loop over the rest of the full chunks of 4.
            for i in (4..N).step_by(4) {
                if i + 3 < N {
                    acc += dot_product_4(
                        &[lhs[i], lhs[i + 1], lhs[i + 2], lhs[i + 3]],
                        &[rhs[i], rhs[i + 1], rhs[i + 2], rhs[i + 3]],
                    );
                }
            }

            // Handle the remainder recursively by creating new arrays and calling self.
            match N % 4 {
                0 => acc,
                1 => {
                    let rem_start = N - 1;
                    let lhs_rem: [_; 1] = core::array::from_fn(|i| lhs[rem_start + i]);
                    let rhs_rem: [_; 1] = core::array::from_fn(|i| rhs[rem_start + i]);
                    acc + general_dot_product::<_, _, _, 1>(&lhs_rem, &rhs_rem)
                }
                2 => {
                    let rem_start = N - 2;
                    let lhs_rem: [_; 2] = core::array::from_fn(|i| lhs[rem_start + i]);
                    let rhs_rem: [_; 2] = core::array::from_fn(|i| rhs[rem_start + i]);
                    acc + general_dot_product::<_, _, _, 2>(&lhs_rem, &rhs_rem)
                }
                3 => {
                    let rem_start = N - 3;
                    let lhs_rem: [_; 3] = core::array::from_fn(|i| lhs[rem_start + i]);
                    let rhs_rem: [_; 3] = core::array::from_fn(|i| rhs[rem_start + i]);
                    acc + general_dot_product::<_, _, _, 3>(&lhs_rem, &rhs_rem)
                }
                _ => unreachable!(),
            }
        }
    }
}

/// Compute the elementary function `l0*r0 + l1*r1 + l2*r2 + l3*r3` given eight inputs
/// in canonical form.
#[inline]
fn dot_product_4<P, LHS, RHS>(lhs: &[LHS; 4], rhs: &[RHS; 4]) -> PackedMontyField31Wasm<P>
where
    P: FieldParameters + MontyParametersWasm,
    LHS: IntoVec<P>,
    RHS: IntoVec<P>,
{
    // Accumulate the full 64-bit sum C = Σ lhs_i ⋅ rhs_i. Safe: 4*(P-1)^2 < 2^64.
    let (mut sum_l, mut sum_h) = widening_mul(lhs[0].into_vec(), rhs[0].into_vec());
    for i in 1..4 {
        let (l, h) = widening_mul(lhs[i].into_vec(), rhs[i].into_vec());
        sum_l = wasm32::i64x2_add(sum_l, l);
        sum_h = wasm32::i64x2_add(sum_h, h);
    }

    // Since C < 4P^2 and P < 2^{31}, we have c_hi < 2P.
    let c_hi = reduce_2p::<P>(hi32(sum_l, sum_h));

    let res = monty_reduce_split::<P>(lo32(sum_l, sum_h), c_hi);
    unsafe {
        // Safety: `monty_reduce_split` returns values in canonical form [0, P).
        PackedMontyField31Wasm::from_vector(res)
    }
}

/// Compute the elementary function `l0*r0 + l1*r1 + l2*r2 + l3*r3 + l4*r4` given ten inputs
/// in canonical form.
#[inline]
fn dot_product_5<P, LHS, RHS>(lhs: &[LHS; 5], rhs: &[RHS; 5]) -> PackedMontyField31Wasm<P>
where
    P: FieldParameters + MontyParametersWasm,
    LHS: IntoVec<P>,
    RHS: IntoVec<P>,
{
    // Group A: accumulate terms 0-2 in wide form. Safe: 3*(P-1)^2 < 2^64.
    let (mut sum_al, mut sum_ah) = widening_mul(lhs[0].into_vec(), rhs[0].into_vec());
    for i in 1..3 {
        let (l, h) = widening_mul(lhs[i].into_vec(), rhs[i].into_vec());
        sum_al = wasm32::i64x2_add(sum_al, l);
        sum_ah = wasm32::i64x2_add(sum_ah, h);
    }

    // Group B: accumulate terms 3-4 in wide form. Safe: 2*(P-1)^2 < 2^64.
    let (l3, h3) = widening_mul(lhs[3].into_vec(), rhs[3].into_vec());
    let (l4, h4) = widening_mul(lhs[4].into_vec(), rhs[4].into_vec());
    let sum_bl = wasm32::i64x2_add(l3, l4);
    let sum_bh = wasm32::i64x2_add(h3, h4);

    // Split each group into 32-bit c_lo, c_hi.
    let c_lo_a = lo32(sum_al, sum_ah);
    let c_lo_b = lo32(sum_bl, sum_bh);
    // Reduce group A's c_hi from [0, 2P) to [0, P). Group B's c_hi < P needs no reduction.
    let c_hi_a_red = reduce_2p::<P>(hi32(sum_al, sum_ah));
    let c_hi_b = hi32(sum_bl, sum_bh);

    // Merge the two groups with carry propagation.
    //
    // c_lo = c_lo_a + c_lo_b (wrapping u32 add).
    let c_lo = wasm32::i32x4_add(c_lo_a, c_lo_b);
    // carry = -1 (all 1s) if c_lo wrapped, 0 otherwise.
    let carry = wasm32::u32x4_lt(c_lo, c_lo_a);

    // c_hi_sum ∈ [0, 2P-2].
    let c_hi_sum = wasm32::i32x4_add(c_hi_a_red, c_hi_b);
    // Subtracting -1 adds 1; subtracting 0 is a no-op. c_hi ∈ [0, 2P-1].
    let c_hi = reduce_2p::<P>(wasm32::i32x4_sub(c_hi_sum, carry));

    let res = monty_reduce_split::<P>(c_lo, c_hi);
    unsafe {
        // Safety: `monty_reduce_split` returns values in canonical form [0, P).
        PackedMontyField31Wasm::from_vector(res)
    }
}

/// Multiplication by a base field element in a binomial extension field.
#[inline]
pub fn base_mul_packed<FP, const WIDTH: usize>(
    a: [MontyField31<FP>; WIDTH],
    b: MontyField31<FP>,
    res: &mut [MontyField31<FP>; WIDTH],
) where
    FP: FieldParameters,
{
    match WIDTH {
        1 => res[0] = a[0] * b,
        4 => {
            let lhs = PackedMontyField31Wasm([a[0], a[1], a[2], a[3]]);

            let out = lhs * b;

            res.copy_from_slice(&out.0[..4]);
        }
        5 => {
            let lhs = PackedMontyField31Wasm([a[0], a[1], a[2], a[3]]);

            let out = lhs * b;
            res[4] = a[4] * b;

            res[..4].copy_from_slice(&out.0[..4]);
        }
        8 => {
            let lhs_lo = PackedMontyField31Wasm([a[0], a[1], a[2], a[3]]);
            let lhs_hi = PackedMontyField31Wasm([a[4], a[5], a[6], a[7]]);

            let out_lo = lhs_lo * b;
            let out_hi = lhs_hi * b;

            res[..4].copy_from_slice(&out_lo.0);
            res[4..].copy_from_slice(&out_hi.0);
        }
        _ => panic!("Unsupported binomial extension degree: {}", WIDTH),
    }
}

/// Raise MontyField31 field elements to a small constant power `D`.
///
/// Currently, `D` must be one of 3, 5, or 7, if other powers are needed we can easily add them.
///
/// Inputs must be signed 32-bit integers in the range `[-P, P]`.
/// Outputs will be unsigned 32-bit integers in canonical form `[0, P)`.
#[inline(always)]
#[must_use]
pub(crate) fn exp_small<PMP, const D: u64>(val: v128) -> v128
where
    PMP: PackedMontyParameters + FieldParameters,
{
    match D {
        3 => cube::<PMP>(val),
        5 => exp_5::<PMP>(val),
        7 => exp_7::<PMP>(val),
        _ => panic!("No exp function for given D"),
    }
}
