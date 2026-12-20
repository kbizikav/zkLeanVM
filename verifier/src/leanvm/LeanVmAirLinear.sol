// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

/// @dev Poseidon round kernels and matrix products over canonical packed quintic values.
/// Callers must validate input coefficients and the zero low 96 padding bits.
/// Sixteen products of a 31-bit coefficient and a u32 scalar sum below 2^67,
/// so 80-bit lanes neither carry nor overflow a 256-bit word. Outputs are canonical.
library LeanVmAirLinear {
    error MatrixConstantsLength();

    function matrix16(
        uint256[16] memory input,
        bytes memory constants,
        uint256 offset,
        uint256[16] memory output
    ) internal pure {
        if (offset > constants.length / 4 || 256 > constants.length / 4 - offset) {
            revert MatrixConstantsLength();
        }
        _transform(input, output, constants, offset);
    }

    /// @dev Two Poseidon full rounds in place: add the round constants, cube, apply the
    /// circulant MDS. `state` holds canonical packed quintic values. The MDS is evaluated
    /// as its two halves modulo x^8 - 1 and x^8 + 1 (8 + 8 scalar products per pair of
    /// outputs instead of 32), exactly over the integers; see the bounds in the block.
    function fullRoundPair(uint256[16] memory state, bytes memory constants, uint256 offset)
        internal
        pure
    {
        if (offset > constants.length / 4 || 32 > constants.length / 4 - offset) {
            revert MatrixConstantsLength();
        }
        assembly ("memory-safe") {
            // a^3, bit-identical to mul(mul(a, a), a): the square uses 2*ae*ao for the cross
            // term (the same integer as ae*ao + ao*ae), and its reduced lanes are placed
            // straight into the even/odd operands of the second product.
            function cubeE(a) -> out {
                // Square half then product half, both with the round-3 shortcuts of KoalaBearExt5._mulPacked:
                // c4 = (W >> 64) - (c2 << 64) with W = (even >> 64) + odd, and lane 3 of the result reduced in
                // place at bit 128; s0/se/so keep the even/odd lane layout of the second product's operand.
                // Statement order from gas/r3mul/lab/cube_search.py (fewest stack swaps); p << 35 = 0x3f8...0.
                let a0 := shr(224, a)
                let ao := and(0xffffffff00000000ffffffff00000000ffffffff, shr(128, a))
                let O1 := mul(ao, ao)
                let ae := and(0xffffffff00000000ffffffff00000000ffffffff, shr(96, a))
                let X1 := shl(1, mul(ao, ae))
                let c5a := and(shr(64, X1), 0xffffffffffffffff)
                let c7a := and(X1, 0xffffffffffffffff)
                let E1 := mul(ae, ae)
                let c8a := and(0xffffffffffffffff, E1)
                let s0 := mod(add(c5a, add(mul(a0, a0), sub(0x3f800000800000000, c8a))), 0x7f000001)
                let c0 := mul(a0, s0)
                let c2a := add(shr(192, E1), shr(128, O1))
                let W1 := add(O1, shr(64, E1))
                let c6a := and(W1, 0xffffffffffffffff)
                let so :=
                    or(
                        shl(64, mod(add(shr(192, X1), c6a), 0x7f000001)),
                        mod(
                            add(
                                and(shr(128, X1), 0xffffffffffffffff),
                                add(c8a, sub(0x3f800000800000000, c6a))
                            ),
                            0x7f000001
                        )
                    )
                let se :=
                    or(
                        shl(128, s0),
                        or(
                            shl(
                                64,
                                mod(
                                    add(c7a, add(c2a, add(c8a, sub(0x3f800000800000000, c5a)))),
                                    0x7f000001
                                )
                            ),
                            mod(
                                add(sub(0x3f800000800000000, c7a), sub(shr(64, W1), shl(64, c2a))),
                                0x7f000001
                            )
                        )
                    )
                let X := add(mul(ao, se), mul(ae, so))
                let c7 := and(0xffffffffffffffff, X)
                let c5 := and(shr(64, X), 0xffffffffffffffff)
                let E := mul(se, ae)
                let c8 := and(0xffffffffffffffff, E)
                let O := mul(ao, so)
                let c2 := add(shr(192, E), shr(128, O))
                let W := add(shr(64, E), O)
                let c6 := and(0xffffffffffffffff, W)
                out := or(
                    shl(
                        160,
                        mod(add(add(add(sub(0x3f800000800000000, c5), c7), c8), c2), 0x7f000001)
                    ),
                    or(
                        or(
                            shl(192, mod(add(c6, shr(192, X)), 0x7f000001)),
                            or(
                                mod(
                                    add(
                                        and(0xffffffffffffffff00000000000000000000000000000000, X),
                                        shl(128, add(sub(0x3f800000800000000, c6), c8))
                                    ),
                                    0x7f00000100000000000000000000000000000000
                                ),
                                shl(
                                    224,
                                    mod(add(sub(0x3f800000800000000, c8), add(c5, c0)), 0x7f000001)
                                )
                            )
                        ),
                        shl(
                            96,
                            mod(
                                add(sub(0x3f800000800000000, c7), sub(shr(64, W), shl(64, c2))),
                                0x7f000001
                            )
                        )
                    )
                )
            }
            // state[i] + round constant (lane 0), cubed, spread to lanes at bits 128 (c0), 212 (c1),
            // 64 (c2), 170 (c3), 0 (c4): the even lanes keep their 64-bit spacing, each lane has
            // at least 42 bits of room, and the top one ends at bit 254.
            function sbox(st, rcp, i) -> s {
                let v := mload(add(st, shl(5, i)))
                v := shr(
                    96,
                    cubeE(
                        or(
                            shl(
                                224,
                                mod(
                                    add(shr(224, v), shr(224, mload(add(rcp, shl(2, i))))),
                                    0x7f000001
                                )
                            ),
                            and(v, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
                        )
                    )
                )
                s := or(
                    and(v, 0xffffffff00000000ffffffff00000000ffffffff),
                    or(
                        shl(138, and(v, 0xffffffff00000000)),
                        shl(116, and(v, 0xffffffff000000000000000000000000))
                    )
                )
            }
            // Twice a canonical output in that layout (each lane even, < 2^42) -> packed canonical.
            function pack(w) -> out {
                let p := 0x7f000001
                let lane := 0x3ffffffffff
                w := shr(1, w)
                out := or(
                    or(
                        or(shl(224, mod(and(shr(128, w), lane), p)), shl(192, mod(shr(212, w), p))),
                        or(
                            shl(160, mod(and(shr(64, w), lane), p)),
                            shl(128, mod(and(shr(170, w), lane), p))
                        )
                    ),
                    shl(96, mod(and(w, lane), p))
                )
            }
            // The circulant MDS y_i = sum_k c_k x_(i+k mod 16), first row
            // c = 1,1,51,1,11,17,2,1,101,63,15,2,67,22,13,3, via x^16 - 1 = (x^8 - 1)(x^8 + 1):
            // for i < 8, S_i = y_i + y_(i+8) = sum_k (c_k + c_(k+8)) u_(i+k mod 8) with u_j = x_j + x_(j+8),
            // and D_i = y_i - y_(i+8) = sum_k (c_(k+8) - c_k) d_(i+k) with d_m = x_(m+8) - x_m
            // (indices mod 16, d_(m+8) = -d_m). The slots hold T_m = d_m + p >= 1, and a negative
            // coefficient (only k = 2: 15 - 51) reads T_(m+8) - p = -(T_m - p) instead, so
            // N_i = sum_k |c_(k+8) - c_k| T_.. = D_i + 273 p (273 = sum of the moduli) per lane.
            // Then 2 y_i = S_i + N_i - 273 p and 2 y_(i+8) = S_i + 273 p - N_i, exactly as integers.
            // Lanes: x canonical, u <= 2p - 2, T <= 2p - 1, so S <= 371 (2p - 2) and N <= 273 (2p - 1),
            // S + N <= 1288 p and S + 273 p <= 1015 p are below 2^42: no lane reaches the next one.
            // The words are only added, subtracted and scaled by constants, so each final word is
            // exactly sum_k 2 y_k 2^pos_k; what matters is that every final lane 2 y_k <= 742 (p - 1)
            // lies in [0, 2^42) and the word below 2^256.
            // p48 / p273 hold p / 273 p in every lane.
            let p273 := 0x876f00011121dbc000444876f000111000000876f000111000000876f000111
            let p48 := 0x7f000001001fc000004007f000001000000007f000001000000007f000001
            // Temporary words past the free pointer, nothing here outlives the block:
            // [0, 512) u_0..u_7 twice, [512, 1088) T_0..T_17 (T_16 = T_0, T_17 = T_1).
            let scratch := mload(0x40)
            let rc := add(add(constants, 32), shl(2, offset))
            for { let round := 0 } lt(round, 2) { round := add(round, 1) } {
                for { let j := 0 } lt(j, 8) { j := add(j, 1) } {
                    let a := sbox(state, rc, j)
                    let b := sbox(state, rc, add(j, 8))
                    let dst := add(scratch, shl(5, j))
                    let u := add(a, b)
                    mstore(dst, u)
                    mstore(add(dst, 256), u)
                    let t := sub(add(b, p48), a)
                    mstore(add(dst, 512), t)
                    mstore(add(dst, 1024), t)
                    mstore(add(dst, 768), sub(add(a, p48), b))
                }
                rc := add(rc, 64)
                for { let i := 0 } lt(i, 8) { i := add(i, 1) } {
                    let base := add(scratch, shl(5, i))
                    // c_k + c_(k+8) = 102,64,66,3,78,39,15,4
                    let s := add(mul(102, mload(base)), shl(6, mload(add(base, 32))))
                    s := add(s, mul(66, mload(add(base, 64))))
                    s := add(s, mul(3, mload(add(base, 96))))
                    s := add(s, mul(78, mload(add(base, 128))))
                    s := add(s, mul(39, mload(add(base, 160))))
                    s := add(s, mul(15, mload(add(base, 192))))
                    s := add(s, shl(2, mload(add(base, 224))))
                    // c_(k+8) - c_k = 100,62,-36,1,56,5,11,2
                    base := add(base, 512)
                    let n := add(mul(100, mload(base)), mul(62, mload(add(base, 32))))
                    n := add(n, mul(36, mload(add(base, 320))))
                    n := add(n, mload(add(base, 96)))
                    n := add(n, mul(56, mload(add(base, 128))))
                    n := add(n, mul(5, mload(add(base, 160))))
                    n := add(n, mul(11, mload(add(base, 192))))
                    n := add(n, shl(1, mload(add(base, 224))))
                    let dst := add(state, shl(5, i))
                    mstore(dst, pack(sub(add(s, n), p273)))
                    mstore(add(dst, 256), pack(sub(add(s, p273), n)))
                }
            }
        }
    }

    /// @dev The twenty sparse partial rounds in place. cubes[r] is state[0]^3 on entry to
    /// round r; the round then continues from posts[r] (the committed S-box output) plus
    /// its round constant. The fifteen tail values stay reduced in two words of 80-bit
    /// lanes: a dot product of sixteen lanes with u32 scalars stays below 2^67, and a
    /// tail update below 2^63 + 2^31.
    function partialRounds(
        uint256[16] memory state,
        uint256[] memory flat,
        uint256 postsStart,
        bytes memory constants,
        uint256 scalarRc,
        uint256 firstRow,
        uint256 sparseV
    ) internal pure returns (uint256[20] memory cubes) {
        uint256 words = constants.length / 4;
        if (
            flat.length < postsStart + 20 || scalarRc + 19 > words || firstRow + 320 > words
                || sparseV + 319 > words
        ) {
            revert MatrixConstantsLength();
        }
        assembly ("memory-safe") {
            // a^3, bit-identical to mul(mul(a, a), a): the square uses 2*ae*ao for the cross
            // term (the same integer as ae*ao + ao*ae), and its reduced lanes are placed
            // straight into the even/odd operands of the second product.
            function cubeE(a) -> out {
                // Square half then product half, both with the round-3 shortcuts of KoalaBearExt5._mulPacked:
                // c4 = (W >> 64) - (c2 << 64) with W = (even >> 64) + odd, and lane 3 of the result reduced in
                // place at bit 128; s0/se/so keep the even/odd lane layout of the second product's operand.
                // Statement order from gas/r3mul/lab/cube_search.py (fewest stack swaps); p << 35 = 0x3f8...0.
                let a0 := shr(224, a)
                let ao := and(0xffffffff00000000ffffffff00000000ffffffff, shr(128, a))
                let O1 := mul(ao, ao)
                let ae := and(0xffffffff00000000ffffffff00000000ffffffff, shr(96, a))
                let X1 := shl(1, mul(ao, ae))
                let c5a := and(shr(64, X1), 0xffffffffffffffff)
                let c7a := and(X1, 0xffffffffffffffff)
                let E1 := mul(ae, ae)
                let c8a := and(0xffffffffffffffff, E1)
                let s0 := mod(add(c5a, add(mul(a0, a0), sub(0x3f800000800000000, c8a))), 0x7f000001)
                let c0 := mul(a0, s0)
                let c2a := add(shr(192, E1), shr(128, O1))
                let W1 := add(O1, shr(64, E1))
                let c6a := and(W1, 0xffffffffffffffff)
                let so :=
                    or(
                        shl(64, mod(add(shr(192, X1), c6a), 0x7f000001)),
                        mod(
                            add(
                                and(shr(128, X1), 0xffffffffffffffff),
                                add(c8a, sub(0x3f800000800000000, c6a))
                            ),
                            0x7f000001
                        )
                    )
                let se :=
                    or(
                        shl(128, s0),
                        or(
                            shl(
                                64,
                                mod(
                                    add(c7a, add(c2a, add(c8a, sub(0x3f800000800000000, c5a)))),
                                    0x7f000001
                                )
                            ),
                            mod(
                                add(sub(0x3f800000800000000, c7a), sub(shr(64, W1), shl(64, c2a))),
                                0x7f000001
                            )
                        )
                    )
                let X := add(mul(ao, se), mul(ae, so))
                let c7 := and(0xffffffffffffffff, X)
                let c5 := and(shr(64, X), 0xffffffffffffffff)
                let E := mul(se, ae)
                let c8 := and(0xffffffffffffffff, E)
                let O := mul(ao, so)
                let c2 := add(shr(192, E), shr(128, O))
                let W := add(shr(64, E), O)
                let c6 := and(0xffffffffffffffff, W)
                out := or(
                    shl(
                        160,
                        mod(add(add(add(sub(0x3f800000800000000, c5), c7), c8), c2), 0x7f000001)
                    ),
                    or(
                        or(
                            shl(192, mod(add(c6, shr(192, X)), 0x7f000001)),
                            or(
                                mod(
                                    add(
                                        and(0xffffffffffffffff00000000000000000000000000000000, X),
                                        shl(128, add(sub(0x3f800000800000000, c6), c8))
                                    ),
                                    0x7f00000100000000000000000000000000000000
                                ),
                                shl(
                                    224,
                                    mod(add(sub(0x3f800000800000000, c8), add(c5, c0)), 0x7f000001)
                                )
                            )
                        ),
                        shl(
                            96,
                            mod(
                                add(sub(0x3f800000800000000, c7), sub(shr(64, W), shl(64, c2))),
                                0x7f000001
                            )
                        )
                    )
                )
            }
            let p := 0x7f000001
            let m := 0xffffffff
            let lane := 0xffffffffffffffffffff
            let table := add(constants, 32)
            let posts := add(add(flat, 32), shl(5, postsStart))
            // 32 temporary words past the free pointer; slot i holds tail i.
            let scratch := mload(0x40)
            for { let i := 1 } lt(i, 16) { i := add(i, 1) } {
                let v := mload(add(state, shl(5, i)))
                let dst := add(scratch, shl(6, i))
                mstore(
                    dst,
                    or(or(shr(224, v), shl(80, and(shr(192, v), m))), shl(160, and(shr(160, v), m)))
                )
                mstore(add(dst, 32), or(and(shr(128, v), m), shl(80, and(shr(96, v), m))))
            }
            let s0 := mload(state)
            for { let r := 0 } lt(r, 20) { r := add(r, 1) } {
                mstore(add(cubes, shl(5, r)), cubeE(s0))
                let x := mload(add(posts, shl(5, r)))
                let x0 := shr(224, x)
                if lt(r, 19) {
                    x0 := mod(add(x0, shr(224, mload(add(table, shl(2, add(scalarRc, r)))))), p)
                }
                let xlo := or(or(x0, shl(80, and(shr(192, x), m))), shl(160, and(shr(160, x), m)))
                let xhi := or(and(shr(128, x), m), shl(80, and(shr(96, x), m)))
                let row := add(table, shl(2, add(firstRow, shl(4, r))))
                // v_(i-1) of round r, addressed as vrow + 4i.
                let vrow := add(table, shl(2, sub(add(sparseV, shl(4, r)), 1)))
                let w := shr(224, mload(row))
                let alo := mul(xlo, w)
                let ahi := mul(xhi, w)
                for { let slot := add(scratch, 64) } lt(slot, add(scratch, 1024)) {
                    slot := add(slot, 64)
                } {
                    // slot = scratch + 64i; k = 4i.
                    let k := shr(4, sub(slot, scratch))
                    let tlo := mload(slot)
                    let thi := mload(add(slot, 32))
                    w := shr(224, mload(add(row, k)))
                    alo := add(alo, mul(tlo, w))
                    ahi := add(ahi, mul(thi, w))
                    w := shr(224, mload(add(vrow, k)))
                    tlo := add(tlo, mul(xlo, w))
                    thi := add(thi, mul(xhi, w))
                    mstore(
                        slot,
                        or(
                            or(mod(and(tlo, lane), p), shl(80, mod(and(shr(80, tlo), lane), p))),
                            shl(160, mod(shr(160, tlo), p))
                        )
                    )
                    mstore(add(slot, 32), or(mod(and(thi, lane), p), shl(80, mod(shr(80, thi), p))))
                }
                s0 := or(
                    or(
                        or(
                            shl(224, mod(and(alo, lane), p)),
                            shl(192, mod(and(shr(80, alo), lane), p))
                        ),
                        or(shl(160, mod(shr(160, alo), p)), shl(128, mod(and(ahi, lane), p)))
                    ),
                    shl(96, mod(shr(80, ahi), p))
                )
            }
            mstore(state, s0)
            for { let i := 1 } lt(i, 16) { i := add(i, 1) } {
                let slot := add(scratch, shl(6, i))
                let lo := mload(slot)
                let hi := mload(add(slot, 32))
                mstore(
                    add(state, shl(5, i)),
                    or(
                        or(
                            or(shl(224, and(lo, m)), shl(192, and(shr(80, lo), m))),
                            or(shl(160, shr(160, lo)), shl(128, and(hi, m)))
                        ),
                        shl(96, shr(80, hi))
                    )
                )
            }
        }
    }

    /// @dev A general u32 matrix, as two integers with 80-bit lanes per input.
    function _transform(
        uint256[16] memory input,
        uint256[16] memory output,
        bytes memory constants,
        uint256 offset
    ) private pure {
        assembly ("memory-safe") {
            // All inputs are prepared before any output is written. Input and
            // output may alias; neither can point into this temporary allocation.
            let scratch := mload(0x40)
            mstore(0x40, add(scratch, 1024))
            for { let j := 0 } lt(j, 16) { j := add(j, 1) } {
                let value := mload(add(input, shl(5, j)))
                let dst := add(scratch, shl(6, j))
                mstore(
                    dst,
                    or(
                        or(shr(224, value), shl(80, and(shr(192, value), 0xffffffff))),
                        shl(160, and(shr(160, value), 0xffffffff))
                    )
                )
                mstore(
                    add(dst, 32),
                    or(and(shr(128, value), 0xffffffff), shl(80, and(shr(96, value), 0xffffffff)))
                )
            }
            let rows := add(add(constants, 32), shl(2, offset))
            let mask := sub(shl(80, 1), 1)
            let p := 0x7f000001
            for { let i := 0 } lt(i, 16) { i := add(i, 1) } {
                let a := 0
                let b := 0
                // rows walks the 256 scalars in row-major order, four bytes each.
                // Four scalars per iteration.
                for { let src := scratch } lt(src, add(scratch, 1024)) { src := add(src, 256) } {
                    let scalar := shr(224, mload(rows))
                    a := add(a, mul(scalar, mload(src)))
                    b := add(b, mul(scalar, mload(add(src, 32))))
                    scalar := shr(224, mload(add(rows, 4)))
                    a := add(a, mul(scalar, mload(add(src, 64))))
                    b := add(b, mul(scalar, mload(add(src, 96))))
                    scalar := shr(224, mload(add(rows, 8)))
                    a := add(a, mul(scalar, mload(add(src, 128))))
                    b := add(b, mul(scalar, mload(add(src, 160))))
                    scalar := shr(224, mload(add(rows, 12)))
                    rows := add(rows, 16)
                    a := add(a, mul(scalar, mload(add(src, 192))))
                    b := add(b, mul(scalar, mload(add(src, 224))))
                }
                mstore(
                    add(output, shl(5, i)),
                    or(
                        or(
                            or(
                                shl(224, mod(and(a, mask), p)),
                                shl(192, mod(and(shr(80, a), mask), p))
                            ),
                            shl(160, mod(shr(160, a), p))
                        ),
                        or(shl(128, mod(and(b, mask), p)), shl(96, mod(shr(80, b), p)))
                    )
                )
            }
            // No pointer into scratch escapes this function.
            mstore(0x40, scratch)
        }
    }
}
