// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { KoalaBear } from "./KoalaBear.sol";

library KoalaBearExt5 {
    uint256 internal constant DEGREE = 5;
    uint256 internal constant COEFF_MASK = 0xffffffff;
    uint256 internal constant ONE = uint256(1) << 224;
    uint256 internal constant TWO = uint256(2) << 224;
    uint256 internal constant INV_TWO = 1_065_353_217;
    uint256 internal constant LOW_96_MASK = (uint256(1) << 96) - 1;
    uint256 internal constant PACKED_HIGH_BIT = uint256(0x80000000) << 224
        | (uint256(0x80000000) << 192) | (uint256(0x80000000) << 160) | (uint256(0x80000000) << 128)
        | (uint256(0x80000000) << 96);
    uint256 internal constant PACKED_LOW_31 = uint256(0x7fffffff) << 224
        | (uint256(0x7fffffff) << 192) | (uint256(0x7fffffff) << 160) | (uint256(0x7fffffff) << 128)
        | (uint256(0x7fffffff) << 96);
    uint256 internal constant PACKED_CANONICAL_BIAS = uint256(0x00ffffff) << 224
        | (uint256(0x00ffffff) << 192) | (uint256(0x00ffffff) << 160) | (uint256(0x00ffffff) << 128)
        | (uint256(0x00ffffff) << 96);

    error BaseScalarOutOfRange(uint256 value);
    error PackedExtensionElementOutOfRange(uint256 value);

    function pack(uint256[5] memory coeffs) internal pure returns (uint256 packed) {
        unchecked {
            packed = (coeffs[0] << 224) | (coeffs[1] << 192) | (coeffs[2] << 160)
                | (coeffs[3] << 128) | (coeffs[4] << 96);
        }
    }

    function unpack(uint256 packed) internal pure returns (uint256[5] memory coeffs) {
        coeffs[0] = packed >> 224;
        coeffs[1] = (packed >> 192) & COEFF_MASK;
        coeffs[2] = (packed >> 160) & COEFF_MASK;
        coeffs[3] = (packed >> 128) & COEFF_MASK;
        coeffs[4] = (packed >> 96) & COEFF_MASK;
    }

    function validatePacked(uint256 packed) internal pure {
        unchecked {
            uint256 invalidHighBits = packed & PACKED_HIGH_BIT;
            uint256 invalidLow31 =
                ((packed & PACKED_LOW_31) + PACKED_CANONICAL_BIAS) & PACKED_HIGH_BIT;
            if (((packed & LOW_96_MASK) | invalidHighBits | invalidLow31) == 0) {
                return;
            }
            revert PackedExtensionElementOutOfRange(packed);
        }
    }

    /// @dev Lane-wise canonical a + b. Branchless and small, so solc inlines it at most call
    /// sites; KoalaBearExt5Shared.add is the same function kept out of line.
    function add(uint256 a, uint256 b) internal pure returns (uint256 out) {
        assembly ("memory-safe") {
            let sum := add(a, b)
            // Lanes that reached the modulus have their top bit set after adding 2^24 - 1;
            // shr(31, .) turns each into a 1 at its lane's lowest bit, i.e. one p to subtract.
            out := and(
                sub(
                    sum,
                    mul(
                        shr(
                            31,
                            and(
                                add(
                                    sum,
                                    0x00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000000000
                                ),
                                0x8000000080000000800000008000000080000000000000000000000000000000
                            )
                        ),
                        0x7f000001
                    )
                ),
                0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000
            )
        }
    }

    /// @dev Lane-wise canonical a - b, branchless; KoalaBearExt5Shared.sub is the out-of-line copy.
    function sub(uint256 a, uint256 b) internal pure returns (uint256 out) {
        assembly ("memory-safe") {
            let tmp :=
                sub(add(a, 0x7f0000017f0000017f0000017f0000017f000001000000000000000000000000), b)
            // Lanes that did not borrow are >= p: subtract p from exactly those.
            out := and(
                sub(
                    tmp,
                    mul(
                        shr(
                            31,
                            and(
                                add(
                                    tmp,
                                    0x00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000000000
                                ),
                                0x8000000080000000800000008000000080000000000000000000000000000000
                            )
                        ),
                        0x7f000001
                    )
                ),
                0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000
            )
        }
    }

    function mul(uint256 a, uint256 b) internal pure returns (uint256) {
        return _mulPacked(a, b);
    }

    function mulReference(uint256 a, uint256 b) internal pure returns (uint256) {
        return pack(_mulCoeffs(unpack(a), unpack(b)));
    }

    function square(uint256 a) internal pure returns (uint256) {
        return _squarePacked(a);
    }

    function fromBase(uint256 value) internal pure returns (uint256) {
        if (value >= KoalaBear.MODULUS) {
            revert BaseScalarOutOfRange(value);
        }
        return value << 224;
    }

    function mulBase(uint256 a, uint256 scalar) internal pure returns (uint256) {
        if (scalar >= KoalaBear.MODULUS) {
            revert BaseScalarOutOfRange(scalar);
        }
        return _scalarMul(a, scalar);
    }

    /// @dev Gaussian-elimination fallback. Keep this out of verifier hot paths unless re-profiled.
    function inv(uint256 a) internal pure returns (uint256) {
        require(a != 0, "ZERO_INV");
        uint256[5] memory coeffs = unpack(a);
        uint256[5][5] memory mat;
        uint256[5] memory rhs;
        rhs[0] = 1;

        unchecked {
            for (uint256 col = 0; col < DEGREE; ++col) {
                uint256[5] memory basis;
                basis[col] = 1;
                uint256[5] memory product = _mulCoeffs(coeffs, basis);
                for (uint256 row = 0; row < DEGREE; ++row) {
                    mat[row][col] = product[row];
                }
            }

            for (uint256 pivot = 0; pivot < DEGREE; ++pivot) {
                uint256 pivotRow = pivot;
                while (pivotRow < DEGREE && mat[pivotRow][pivot] == 0) {
                    ++pivotRow;
                }
                require(pivotRow < DEGREE, "SINGULAR");

                if (pivotRow != pivot) {
                    for (uint256 col = pivot; col < DEGREE; ++col) {
                        (mat[pivot][col], mat[pivotRow][col]) =
                        (mat[pivotRow][col], mat[pivot][col]);
                    }
                    (rhs[pivot], rhs[pivotRow]) = (rhs[pivotRow], rhs[pivot]);
                }

                uint256 invPivot = KoalaBear.inv(mat[pivot][pivot]);
                for (uint256 col = pivot; col < DEGREE; ++col) {
                    mat[pivot][col] = KoalaBear.mul(mat[pivot][col], invPivot);
                }
                rhs[pivot] = KoalaBear.mul(rhs[pivot], invPivot);

                for (uint256 row = 0; row < DEGREE; ++row) {
                    if (row == pivot) {
                        continue;
                    }
                    uint256 factor = mat[row][pivot];
                    if (factor == 0) {
                        continue;
                    }
                    for (uint256 col = pivot; col < DEGREE; ++col) {
                        mat[row][col] =
                            KoalaBear.sub(mat[row][col], KoalaBear.mul(factor, mat[pivot][col]));
                    }
                    rhs[row] = KoalaBear.sub(rhs[row], KoalaBear.mul(factor, rhs[pivot]));
                }
            }
        }

        return pack(rhs);
    }

    function extrapolate_012(uint256 e0, uint256 e1, uint256 e2, uint256 r)
        internal
        pure
        returns (uint256)
    {
        return _extrapolate012Fast(e0, e1, e2, r);
    }

    function extrapolate_012_reference(uint256 e0, uint256 e1, uint256 e2, uint256 r)
        internal
        pure
        returns (uint256)
    {
        uint256 l0 = _scalarMul(mul(sub(r, ONE), sub(r, TWO)), INV_TWO);
        uint256 l1 = mul(r, sub(TWO, r));
        uint256 l2 = _scalarMul(mul(r, sub(r, ONE)), INV_TWO);
        return add(add(mul(e0, l0), mul(e1, l1)), mul(e2, l2));
    }

    function extrapolate_012_from_sumcheck(uint256 c0, uint256 claimedEval, uint256 c2, uint256 r)
        internal
        pure
        returns (uint256)
    {
        return extrapolate_012(c0, sub(claimedEval, c0), c2, r);
    }

    function eq_poly_eval(uint256[] memory p, uint256[] memory q)
        internal
        pure
        returns (uint256 acc)
    {
        require(p.length == q.length, "LEN");
        acc = ONE;
        unchecked {
            for (uint256 i = 0; i < p.length; ++i) {
                uint256 term = add(ONE, sub(sub(_scalarMul(mul(p[i], q[i]), 2), p[i]), q[i]));
                acc = mul(acc, term);
            }
        }
    }

    function evaluate_hypercube(uint256[] memory evals, uint256[] memory point)
        internal
        pure
        returns (uint256)
    {
        uint256 size = evals.length;
        require(size != 0 && (size & (size - 1)) == 0, "BAD_EVALS");
        require(size == (uint256(1) << point.length), "DIM");

        unchecked {
            for (uint256 i = 0; i < point.length; ++i) {
                size >>= 1;
                for (uint256 j = 0; j < size; ++j) {
                    evals[j] = _foldOnce(evals[j], evals[j + size], point[i]);
                }
            }
        }

        return evals[0];
    }

    function _foldOnce(uint256 a0, uint256 a1, uint256 r) internal pure returns (uint256) {
        return add(a0, mul(r, sub(a1, a0)));
    }

    function _scalarMul(uint256 a, uint256 scalar) private pure returns (uint256) {
        uint256 out;
        assembly ("memory-safe") {
            let modulus := 0x7f000001
            let mask := 0xffffffff
            out := or(
                or(
                    or(
                        shl(224, mulmod(shr(224, a), scalar, modulus)),
                        shl(192, mulmod(and(shr(192, a), mask), scalar, modulus))
                    ),
                    or(
                        shl(160, mulmod(and(shr(160, a), mask), scalar, modulus)),
                        shl(128, mulmod(and(shr(128, a), mask), scalar, modulus))
                    )
                ),
                shl(96, mulmod(and(shr(96, a), mask), scalar, modulus))
            )
        }
        return out;
    }

    /// @dev Split the reversed transport polynomial into even/odd radix-2^64 lanes.
    /// If r = p-1, even/odd convolution lanes are <= 3*r^2 < 2^64.
    /// Direct mixed products have lanes <= 2*r^2; their sum has lanes
    /// <= 4*r^2 < 2^64, with no carries. Both have degree at most three
    /// in radix 2^64, so the cross result is also < 2^256.
    /// The omitted degree-four even product is a0*b0, computed separately.
    /// All reduced numerators are nonnegative and < 2^68 after the p*2^35 bias.
    /// Exact for lanes < 2^31 (then 4*r^2 < 2^64 still holds); the low 96 bits are ignored.
    /// Two exact shortcuts (round 3): W = (even >> 64) + odd is the integer c6 + c4*2^64 + c2*2^128
    /// (c6 < 2^64), so c4 = (W >> 64) - (c2 << 64) without masking the two summands; and lane 3 is
    /// reduced in place, mod(n3 * 2^128, p * 2^128) = (n3 mod p) * 2^128, since cross's lane 2 (c3)
    /// is already at bit 128 and n3 < 2^68. The statement order is the one with the fewest stack
    /// swaps found by gas/r3mul/lab/search.py; it does not change any value.
    function _mulPacked(uint256 a, uint256 b) private pure returns (uint256 out) {
        assembly ("memory-safe") {
            let ae := and(shr(96, a), 0xffffffff00000000ffffffff00000000ffffffff)
            let ao := and(shr(128, a), 0xffffffff00000000ffffffff00000000ffffffff)
            let bo := and(shr(128, b), 0xffffffff00000000ffffffff00000000ffffffff)
            let c0 := mul(shr(224, a), shr(224, b))
            let be := and(0xffffffff00000000ffffffff00000000ffffffff, shr(96, b))
            let cross := add(mul(bo, ae), mul(be, ao))
            let even := mul(ae, be)
            let c7 := and(cross, 0xffffffffffffffff)
            let c8 := and(even, 0xffffffffffffffff)
            let odd := mul(ao, bo)
            let c2 := add(shr(192, even), shr(128, odd))
            let W := add(odd, shr(64, even))
            let c4 := sub(shr(64, W), shl(64, c2))
            let c6 := and(W, 0xffffffffffffffff)
            let c1 := shr(192, cross)
            let c5 := and(0xffffffffffffffff, shr(64, cross))
            // bias = p << 35 = 0x3f800000800000000
            out := or(
                or(
                    mod(
                        add(
                            and(0xffffffffffffffff00000000000000000000000000000000, cross),
                            shl(128, add(sub(0x3f800000800000000, c6), c8))
                        ),
                        0x7f00000100000000000000000000000000000000
                    ),
                    or(
                        shl(192, mod(add(c1, c6), 0x7f000001)),
                        shl(
                            160,
                            mod(add(c8, add(add(c2, sub(0x3f800000800000000, c5)), c7)), 0x7f000001)
                        )
                    )
                ),
                or(
                    shl(96, mod(add(sub(0x3f800000800000000, c7), c4), 0x7f000001)),
                    shl(224, mod(add(sub(0x3f800000800000000, c8), add(c5, c0)), 0x7f000001))
                )
            )
        }
    }

    /// @dev add(c, mul(a, b)) for canonical c, with the addition folded into the reduction.
    /// c's lanes are added into lanes of the unreduced product that already hold the
    /// coefficient of the same power: c1, c3 into the top two 64-bit lanes of cross,
    /// c2, c4 into the top two lanes of odd, c0 into the separate c0 product. Each of
    /// those lanes is at most 4*(p-1)^2 < 2^64 - 2^57 (cross) or 2*(p-1)^2 (odd) before,
    /// so adding c_i < 2^31 cannot carry. Every output lane is then reduced by MOD,
    /// hence canonical and equal to the canonical add of the canonical product and c.
    /// The same bounds hold for every lane < 2^31 (4*(2^31-1)^2 + 2^31 < 2^64); low 96 bits are
    /// ignored. Same W / in-place lane-3 shortcuts and swap-minimal order as _mulPacked.
    function mulAdd(uint256 a, uint256 b, uint256 c) internal pure returns (uint256 out) {
        assembly ("memory-safe") {
            let ae := and(shr(96, a), 0xffffffff00000000ffffffff00000000ffffffff)
            let ao := and(0xffffffff00000000ffffffff00000000ffffffff, shr(128, a))
            let bo := and(0xffffffff00000000ffffffff00000000ffffffff, shr(128, b))
            let be := and(shr(96, b), 0xffffffff00000000ffffffff00000000ffffffff)
            let cross :=
                add(
                    and(0x00000000ffffffff00000000ffffffff00000000000000000000000000000000, c),
                    add(mul(ao, be), mul(ae, bo))
                )
            let c1 := shr(192, cross)
            let even := mul(ae, be)
            let c8 := and(0xffffffffffffffff, even)
            let c7 := and(0xffffffffffffffff, cross)
            let odd :=
                add(
                    and(
                        0x000000000000000000000000ffffffff00000000ffffffff0000000000000000,
                        shr(32, c)
                    ),
                    mul(bo, ao)
                )
            let c2 := add(shr(128, odd), shr(192, even))
            let W := add(odd, shr(64, even))
            let c4 := sub(shr(64, W), shl(64, c2))
            let c6 := and(0xffffffffffffffff, W)
            let c5 := and(shr(64, cross), 0xffffffffffffffff)
            out := or(
                or(
                    or(
                        mod(
                            add(
                                and(0xffffffffffffffff00000000000000000000000000000000, cross),
                                shl(128, add(c8, sub(0x3f800000800000000, c6)))
                            ),
                            0x7f00000100000000000000000000000000000000
                        ),
                        shl(
                            160,
                            mod(add(c7, add(c8, add(c2, sub(0x3f800000800000000, c5)))), 0x7f000001)
                        )
                    ),
                    shl(96, mod(add(sub(0x3f800000800000000, c7), c4), 0x7f000001))
                ),
                or(
                    shl(192, mod(add(c6, c1), 0x7f000001)),
                    shl(
                        224,
                        mod(
                            add(
                                sub(0x3f800000800000000, c8),
                                add(c5, add(shr(224, c), mul(shr(224, a), shr(224, b))))
                            ),
                            0x7f000001
                        )
                    )
                )
            )
        }
    }

    /// @dev The same even/odd split, with cross = 2*even*odd by symmetry.
    /// Each lane before doubling is <= 2*(p-1)^2 < 2^63, so doubling cannot
    /// carry between lanes or overflow the retained 256-bit cross polynomial.
    /// Exact for lanes < 2^31 (low 96 bits ignored); same shortcuts and order search as _mulPacked.
    function _squarePacked(uint256 a) private pure returns (uint256 out) {
        assembly ("memory-safe") {
            let ao := and(0xffffffff00000000ffffffff00000000ffffffff, shr(128, a))
            let odd := mul(ao, ao)
            let a0 := shr(224, a)
            let ae := and(shr(96, a), 0xffffffff00000000ffffffff00000000ffffffff)
            let even := mul(ae, ae)
            let cross := shl(1, mul(ao, ae))
            let c5 := and(0xffffffffffffffff, shr(64, cross))
            let c1 := shr(192, cross)
            let c7 := and(0xffffffffffffffff, cross)
            let c0 := mul(a0, a0)
            let c2 := add(shr(192, even), shr(128, odd))
            let W := add(shr(64, even), odd)
            let c4 := sub(shr(64, W), shl(64, c2))
            let c6 := and(0xffffffffffffffff, W)
            let c8 := and(even, 0xffffffffffffffff)
            out := or(
                or(
                    or(
                        shl(
                            160,
                            mod(add(add(add(sub(0x3f800000800000000, c5), c2), c8), c7), 0x7f000001)
                        ),
                        shl(192, mod(add(c6, c1), 0x7f000001))
                    ),
                    shl(224, mod(add(add(sub(0x3f800000800000000, c8), c0), c5), 0x7f000001))
                ),
                or(
                    shl(96, mod(add(sub(0x3f800000800000000, c7), c4), 0x7f000001)),
                    mod(
                        add(
                            shl(128, add(c8, sub(0x3f800000800000000, c6))),
                            and(cross, 0xffffffffffffffff00000000000000000000000000000000)
                        ),
                        0x7f00000100000000000000000000000000000000
                    )
                )
            )
        }
    }

    function _extrapolate012Fast(uint256 e0, uint256 e1, uint256 e2, uint256 r)
        private
        pure
        returns (uint256)
    {
        uint256 delta = sub(e1, e0);
        uint256 q2Packed = sub(sub(e2, e1), delta);
        assembly ("memory-safe") {
            // Canonical x is halved by (x + (x & 1) * p) / 2.
            // Each even numerator is below 2p < 2^32, so lanes do not carry.
            let odd :=
                and(q2Packed, 0x0000000100000001000000010000000100000001000000000000000000000000)
            q2Packed := shr(1, add(q2Packed, mul(odd, 0x7f000001)))
        }
        return add(e0, mul(r, add(sub(delta, q2Packed), mul(r, q2Packed))));
    }

    function _mulCoeffs(uint256[5] memory a, uint256[5] memory b)
        private
        pure
        returns (uint256[5] memory out)
    {
        uint256 c0 = KoalaBear.mul(a[0], b[0]);
        uint256 c1 = _sum2(a[0], b[1], a[1], b[0]);
        uint256 c2 = _sum3(a[0], b[2], a[1], b[1], a[2], b[0]);
        uint256 c3 = _sum4(a[0], b[3], a[1], b[2], a[2], b[1], a[3], b[0]);
        uint256 c4 = _sum5(a[0], b[4], a[1], b[3], a[2], b[2], a[3], b[1], a[4], b[0]);
        uint256 c5 = _sum4(a[1], b[4], a[2], b[3], a[3], b[2], a[4], b[1]);
        uint256 c6 = _sum3(a[2], b[4], a[3], b[3], a[4], b[2]);
        uint256 c7 = _sum2(a[3], b[4], a[4], b[3]);
        uint256 c8 = KoalaBear.mul(a[4], b[4]);
        uint256 c5MinusC8 = KoalaBear.sub(c5, c8);

        out[0] = KoalaBear.add(c0, c5MinusC8);
        out[1] = KoalaBear.add(c1, c6);
        out[2] = KoalaBear.add(KoalaBear.sub(c2, c5MinusC8), c7);
        out[3] = KoalaBear.add(KoalaBear.sub(c3, c6), c8);
        out[4] = KoalaBear.sub(c4, c7);
    }

    function _sum2(uint256 a0, uint256 b0, uint256 a1, uint256 b1) private pure returns (uint256) {
        return KoalaBear.add(KoalaBear.mul(a0, b0), KoalaBear.mul(a1, b1));
    }

    function _sum3(uint256 a0, uint256 b0, uint256 a1, uint256 b1, uint256 a2, uint256 b2)
        private
        pure
        returns (uint256)
    {
        return KoalaBear.add(_sum2(a0, b0, a1, b1), KoalaBear.mul(a2, b2));
    }

    function _sum4(
        uint256 a0,
        uint256 b0,
        uint256 a1,
        uint256 b1,
        uint256 a2,
        uint256 b2,
        uint256 a3,
        uint256 b3
    ) private pure returns (uint256) {
        return KoalaBear.add(_sum2(a0, b0, a1, b1), _sum2(a2, b2, a3, b3));
    }

    function _sum5(
        uint256 a0,
        uint256 b0,
        uint256 a1,
        uint256 b1,
        uint256 a2,
        uint256 b2,
        uint256 a3,
        uint256 b3,
        uint256 a4,
        uint256 b4
    ) private pure returns (uint256) {
        return KoalaBear.add(_sum4(a0, b0, a1, b1, a2, b2, a3, b3), KoalaBear.mul(a4, b4));
    }
}
