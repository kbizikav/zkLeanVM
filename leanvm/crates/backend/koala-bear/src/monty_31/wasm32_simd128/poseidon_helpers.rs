// Credits: Plonky3 (https://github.com/Plonky3/Plonky3) (MIT and Apache-2.0 licenses).

//! WebAssembly SIMD helpers shared by Poseidon1 permutations.

use core::arch::wasm32::{self, v128};
use core::mem::transmute;

use super::exp_small;
use crate::{FieldParameters, MontyParameters, PackedMontyField31Wasm, PackedMontyParameters, RelativelyPrimePower};

/// A specialized representation of the Poseidon state for a width of 16.
///
/// Splits the state into `s0` (undergoes S-box) and `s_hi` (undergoes only linear transforms),
/// enabling instruction-level parallelism between the two independent data paths.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct InternalLayer16<PMP: PackedMontyParameters> {
    pub(crate) s0: PackedMontyField31Wasm<PMP>,
    pub(crate) s_hi: [v128; 15],
}

impl<PMP: PackedMontyParameters> InternalLayer16<PMP> {
    #[inline]
    pub(crate) unsafe fn to_packed_field_array(self) -> [PackedMontyField31Wasm<PMP>; 16] {
        unsafe { transmute(self) }
    }

    #[inline]
    #[must_use]
    pub(crate) fn from_packed_field_array(vector: [PackedMontyField31Wasm<PMP>; 16]) -> Self {
        unsafe { transmute(vector) }
    }
}

/// Converts a scalar constant into a packed vector in "negative form" (`c - P`).
#[inline(always)]
pub(crate) fn convert_to_vec_neg_form<MP: MontyParameters>(input: i32) -> v128 {
    wasm32::i32x4_splat(input - (MP::PRIME as i32))
}

/// Performs the fused AddRoundConstant and S-Box operation `x -> (x + c)^D`.
///
/// `val` must contain elements in canonical form `[0, P)`.
/// `rc` must contain round constants in negative form `[-P, 0)`.
pub(crate) fn add_rc_and_sbox<PMP, const D: u64>(val: &mut PackedMontyField31Wasm<PMP>, rc: v128)
where
    PMP: PackedMontyParameters + FieldParameters + RelativelyPrimePower<D>,
{
    // The sum lies in `[-P, P)`, which the signed Montgomery multiplication accepts.
    let val_plus_rc = wasm32::i32x4_add(val.to_vector(), rc);
    let output = exp_small::<PMP, D>(val_plus_rc);
    // Safety: `exp_small` returns values in canonical form.
    *val = unsafe { PackedMontyField31Wasm::<PMP>::from_vector(output) };
}

/// Applies the S-Box `x -> x^D` to a packed vector. Output is in canonical form.
#[inline(always)]
pub(crate) fn sbox<PMP, const D: u64>(val: PackedMontyField31Wasm<PMP>) -> PackedMontyField31Wasm<PMP>
where
    PMP: PackedMontyParameters + FieldParameters + RelativelyPrimePower<D>,
{
    let out = exp_small::<PMP, D>(val.to_vector());
    // Safety: `exp_small` returns values in canonical form.
    unsafe { PackedMontyField31Wasm::<PMP>::from_vector(out) }
}
