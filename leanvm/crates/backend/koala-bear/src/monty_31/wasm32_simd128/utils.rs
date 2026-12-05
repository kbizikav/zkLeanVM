// Credits: Plonky3 (https://github.com/Plonky3/Plonky3) (MIT and Apache-2.0 licenses).

use core::arch::wasm32::{self, v128};

use crate::{PackedMontyParameters, TwoAdicData};

/// Add the packed vectors `a` and `b` modulo `p`.
///
/// Assumes that `p` is less than `2^31` and `a + b <= 2P`. The result is in `[0, P]`,
/// and in `[0, P)` provided `a + b < 2P`.
#[inline]
#[must_use]
pub(crate) fn mod_add(a: v128, b: v128, p: v128) -> v128 {
    // See field/src/packed/x86_64_avx.rs for a proof of correctness of this algorithm.
    let t = wasm32::i32x4_add(a, b);
    let u = wasm32::i32x4_sub(t, p);
    wasm32::u32x4_min(t, u)
}

/// Subtract the packed vectors `a` and `b` modulo `p`.
///
/// Assumes that `p` is less than `2^31` and `|a - b| <= P`. The result is in `[0, P]`,
/// and in `[0, P)` provided `a - b < P`.
#[inline]
#[must_use]
pub(crate) fn mod_sub(a: v128, b: v128, p: v128) -> v128 {
    // See field/src/packed/x86_64_avx.rs for a proof of correctness of this algorithm.
    let t = wasm32::i32x4_sub(a, b);
    let u = wasm32::i32x4_add(t, p);
    wasm32::u32x4_min(t, u)
}

/// Interleave two vectors of 32-bit integers.
///
/// Maps `[a0, ..., a3], [b0, ..., b3], ` to `[a0, b0, a2, b2], [a1, b1, a3, b3]`.
#[inline]
#[must_use]
pub(crate) fn interleave_u32(v0: v128, v1: v128) -> (v128, v128) {
    (
        wasm32::i32x4_shuffle::<0, 4, 2, 6>(v0, v1),
        wasm32::i32x4_shuffle::<1, 5, 3, 7>(v0, v1),
    )
}

/// Interleave two vectors of 64-bit integers.
///
/// Maps `[a0, a1], [b0, b1], ` to `[a0, b0], [a1, b1]`.
#[inline]
#[must_use]
pub(crate) fn interleave_u64(v0: v128, v1: v128) -> (v128, v128) {
    (
        wasm32::i64x2_shuffle::<0, 2>(v0, v1),
        wasm32::i64x2_shuffle::<1, 3>(v0, v1),
    )
}

/// Halve a vector of Monty31 field elements in canonical form.
///
/// - If `val` is even, computes `val / 2`.
/// - If `val` is odd, computes `(val + P) / 2`.
#[inline(always)]
pub(crate) fn halve_wasm<PMP: PackedMontyParameters>(input: v128) -> v128 {
    // All 1s if the least significant bit is set (i.e., if the number is odd), all 0s otherwise.
    let is_odd_mask = wasm32::i32x4_neg(wasm32::v128_and(input, wasm32::u32x4_splat(1)));

    // Select `P` if the corresponding input is odd, or `0` if it's even.
    let to_add = wasm32::v128_and(PMP::PACKED_P, is_odd_mask);

    // `input + to_add < 2P < 2^32` so the sum does not overflow.
    wasm32::u32x4_shr(wasm32::i32x4_add(input, to_add), 1)
}

/// Multiply a vector of Monty31 field elements by `2^{-N}`.
///
/// # Safety
/// - The prime `P` must be of the form `P = r * 2^j + 1` with `r` odd and `j` equal to `TAD::TWO_ADICITY`.
/// - `N` must be less than or equal to `j`.
/// - Inputs must be in canonical form `[0, P)`.
/// - Output will be in canonical form `[0, P)`.
#[inline(always)]
pub unsafe fn mul_2exp_neg_n_wasm<TAD: TwoAdicData + PackedMontyParameters, const N: i32>(input: v128) -> v128 {
    // Verifies the constants at compile time.
    const {
        assert!(N <= TAD::TWO_ADICITY as i32);
    }

    // Decompose the input into high and low bits.
    let mask = wasm32::u32x4_splat((1u32 << N) - 1);
    let lo = wasm32::v128_and(input, mask);
    let hi = wasm32::u32x4_shr(input, N as u32);

    // This computes `hi - lo * (r * 2^N_PRIME) = hi - lo * (P-1)/2^N`.
    //
    // As `lo < 2^N`, `r * lo * 2^N_PRIME < r * 2^(N + N_PRIME) = r * 2^TWO_ADICITY < P`, so no overflow occurs.
    let n_prime = TAD::TWO_ADICITY as i32 - N;
    let r_shifted = wasm32::u32x4_splat((TAD::ODD_FACTOR as u32) << n_prime);
    let res = wasm32::i32x4_sub(hi, wasm32::i32x4_mul(lo, r_shifted));

    // The result `res` is now in `(-P, P)`. If it is negative (a large u32), `res + P` is correct.
    // Otherwise, `res` is correct. `u32x4_min` selects the correct one.
    let u = wasm32::i32x4_add(res, TAD::PACKED_P);
    wasm32::u32x4_min(res, u)
}

/// Multiply a vector of Monty31 elements by `2^{-N}` where `P = 2^31 - 2^N + 1`.
///
/// This is a specialized version for primes where the odd factor `r` has the form `2^k - 1`,
/// which simplifies the multiplication `r * lo` to `(lo << k) - lo`.
///
/// # Safety
/// - The prime `P` must have the special form `P = 2^31 - 2^N + 1`.
/// - The constants must satisfy `N + N_PRIME = 31`.
/// - Input must be canonical `[0, P)`.
/// - Output will be in canonical form `[0, P)`.
#[inline(always)]
pub unsafe fn mul_2exp_neg_two_adicity_wasm<
    TAD: TwoAdicData + PackedMontyParameters,
    const N: i32,
    const N_PRIME: i32,
>(
    input: v128,
) -> v128 {
    // Verifies the constants at compile time.
    const {
        assert!(N == TAD::TWO_ADICITY as i32);
        assert!(N + N_PRIME == 31);
    }

    // Decompose into high and low bits.
    let mask = wasm32::u32x4_splat((1u32 << N) - 1);
    let lo = wasm32::v128_and(input, mask);
    let hi_plus_lo = wasm32::i32x4_add(lo, wasm32::u32x4_shr(input, N as u32));

    // Multiply the lo bits by 2^N_PRIME = (r + 1)
    let lo_shft = wasm32::u32x4_shl(lo, N_PRIME as u32);

    // Compute input * 2^{-N} = hi + lo - (r + 1) * lo
    let res = wasm32::i32x4_sub(hi_plus_lo, lo_shft);

    // Branchless reduction from `(-P, P)` to `[0, P)`.
    let u = wasm32::i32x4_add(res, TAD::PACKED_P);
    wasm32::u32x4_min(res, u)
}
