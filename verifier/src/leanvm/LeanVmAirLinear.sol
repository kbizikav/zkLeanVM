// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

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
    /// circulant MDS. `state` holds canonical packed quintic values. Cubes are spread to
    /// 40-bit lanes and stored twice, so row i reads sixteen consecutive words from i.
    /// MDS rows sum to 371, so each lane stays below 371*(p-1) < 2^40.
    function fullRoundPair(uint256[16] memory state, bytes memory constants, uint256 offset)
        internal
        pure
    {
        if (offset > constants.length / 4 || 32 > constants.length / 4 - offset) {
            revert MatrixConstantsLength();
        }
        assembly ("memory-safe") {
            function mulE(a, b) -> out {
                let M := 0x7f000001
                let mask := 0xffffffff00000000ffffffff00000000ffffffff
                let ae := and(shr(96, a), mask)
                let ao := and(shr(128, a), mask)
                let be := and(shr(96, b), mask)
                let bo := and(shr(128, b), mask)
                let even := mul(ae, be)
                let odd := mul(ao, bo)
                let cross := add(mul(ae, bo), mul(ao, be))
                let c0 := mul(shr(224, a), shr(224, b))
                let laneMask := 0xffffffffffffffff
                let c5 := and(shr(64, cross), laneMask)
                let c6 := add(and(shr(64, even), laneMask), and(odd, laneMask))
                let c7 := and(cross, laneMask)
                let c8 := and(even, laneMask)
                let bias := shl(35, M)
                out := or(
                    or(
                        or(
                            shl(224, mod(add(add(c0, c5), sub(bias, c8)), M)),
                            shl(192, mod(add(shr(192, cross), c6), M))
                        ),
                        or(
                            shl(
                                160,
                                mod(
                                    add(
                                        add(
                                            add(add(shr(192, even), shr(128, odd)), sub(bias, c5)),
                                            c7
                                        ),
                                        c8
                                    ),
                                    M
                                )
                            ),
                            shl(
                                128,
                                mod(add(add(and(shr(128, cross), laneMask), sub(bias, c6)), c8), M)
                            )
                        )
                    ),
                    shl(
                        96,
                        mod(
                            add(
                                add(and(shr(128, even), laneMask), and(shr(64, odd), laneMask)),
                                sub(bias, c7)
                            ),
                            M
                        )
                    )
                )
            }
            let p := 0x7f000001
            let m := 0xffffffff
            let lane := 0xffffffffff
            // 32 temporary words past the free pointer; nothing here outlives the block.
            let scratch := mload(0x40)
            let rc := add(add(constants, 32), shl(2, offset))
            for { let round := 0 } lt(round, 2) { round := add(round, 1) } {
                for { let i := 0 } lt(i, 16) { i := add(i, 1) } {
                    let v := mload(add(state, shl(5, i)))
                    v := or(
                        shl(224, mod(add(shr(224, v), shr(224, mload(add(rc, shl(2, i))))), p)),
                        and(v, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
                    )
                    v := mulE(mulE(v, v), v)
                    v := or(
                        or(
                            or(shr(224, v), shl(40, and(shr(192, v), m))),
                            or(shl(80, and(shr(160, v), m)), shl(120, and(shr(128, v), m)))
                        ),
                        shl(160, and(shr(96, v), m))
                    )
                    let dst := add(scratch, shl(5, i))
                    mstore(dst, v)
                    mstore(add(dst, 512), v)
                }
                rc := add(rc, 64)
                for { let i := 0 } lt(i, 16) { i := add(i, 1) } {
                    // First row 1,1,51,1,11,17,2,1,101,63,15,2,67,22,13,3; row i is its rotation.
                    let base := add(scratch, shl(5, i))
                    let a := add(mload(base), mload(add(base, 32)))
                    a := add(a, mul(51, mload(add(base, 64))))
                    a := add(a, mload(add(base, 96)))
                    a := add(a, mul(11, mload(add(base, 128))))
                    a := add(a, mul(17, mload(add(base, 160))))
                    a := add(a, shl(1, mload(add(base, 192))))
                    a := add(a, mload(add(base, 224)))
                    a := add(a, mul(101, mload(add(base, 256))))
                    a := add(a, mul(63, mload(add(base, 288))))
                    a := add(a, mul(15, mload(add(base, 320))))
                    a := add(a, shl(1, mload(add(base, 352))))
                    a := add(a, mul(67, mload(add(base, 384))))
                    a := add(a, mul(22, mload(add(base, 416))))
                    a := add(a, mul(13, mload(add(base, 448))))
                    a := add(a, mul(3, mload(add(base, 480))))
                    mstore(
                        add(state, shl(5, i)),
                        or(
                            or(
                                or(
                                    shl(224, mod(and(a, lane), p)),
                                    shl(192, mod(and(shr(40, a), lane), p))
                                ),
                                or(
                                    shl(160, mod(and(shr(80, a), lane), p)),
                                    shl(128, mod(and(shr(120, a), lane), p))
                                )
                            ),
                            shl(96, mod(shr(160, a), p))
                        )
                    )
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
            function mulE(a, b) -> out {
                let M := 0x7f000001
                let mask := 0xffffffff00000000ffffffff00000000ffffffff
                let ae := and(shr(96, a), mask)
                let ao := and(shr(128, a), mask)
                let be := and(shr(96, b), mask)
                let bo := and(shr(128, b), mask)
                let even := mul(ae, be)
                let odd := mul(ao, bo)
                let cross := add(mul(ae, bo), mul(ao, be))
                let c0 := mul(shr(224, a), shr(224, b))
                let laneMask := 0xffffffffffffffff
                let c5 := and(shr(64, cross), laneMask)
                let c6 := add(and(shr(64, even), laneMask), and(odd, laneMask))
                let c7 := and(cross, laneMask)
                let c8 := and(even, laneMask)
                let bias := shl(35, M)
                out := or(
                    or(
                        or(
                            shl(224, mod(add(add(c0, c5), sub(bias, c8)), M)),
                            shl(192, mod(add(shr(192, cross), c6), M))
                        ),
                        or(
                            shl(
                                160,
                                mod(
                                    add(
                                        add(
                                            add(add(shr(192, even), shr(128, odd)), sub(bias, c5)),
                                            c7
                                        ),
                                        c8
                                    ),
                                    M
                                )
                            ),
                            shl(
                                128,
                                mod(add(add(and(shr(128, cross), laneMask), sub(bias, c6)), c8), M)
                            )
                        )
                    ),
                    shl(
                        96,
                        mod(
                            add(
                                add(and(shr(128, even), laneMask), and(shr(64, odd), laneMask)),
                                sub(bias, c7)
                            ),
                            M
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
                    or(
                        or(shr(224, v), shl(80, and(shr(192, v), m))),
                        shl(160, and(shr(160, v), m))
                    )
                )
                mstore(add(dst, 32), or(and(shr(128, v), m), shl(80, and(shr(96, v), m))))
            }
            let s0 := mload(state)
            for { let r := 0 } lt(r, 20) { r := add(r, 1) } {
                mstore(add(cubes, shl(5, r)), mulE(mulE(s0, s0), s0))
                let x := mload(add(posts, shl(5, r)))
                let x0 := shr(224, x)
                if lt(r, 19) {
                    x0 := mod(add(x0, shr(224, mload(add(table, shl(2, add(scalarRc, r)))))), p)
                }
                let xlo := or(or(x0, shl(80, and(shr(192, x), m))), shl(160, and(shr(160, x), m)))
                let xhi := or(and(shr(128, x), m), shl(80, and(shr(96, x), m)))
                let row := add(table, shl(2, add(firstRow, shl(4, r))))
                let vrow := add(table, shl(2, add(sparseV, shl(4, r))))
                let w := shr(224, mload(row))
                let alo := mul(xlo, w)
                let ahi := mul(xhi, w)
                for { let i := 1 } lt(i, 16) { i := add(i, 1) } {
                    let slot := add(scratch, shl(6, i))
                    let tlo := mload(slot)
                    let thi := mload(add(slot, 32))
                    w := shr(224, mload(add(row, shl(2, i))))
                    alo := add(alo, mul(tlo, w))
                    ahi := add(ahi, mul(thi, w))
                    w := shr(224, mload(add(vrow, shl(2, sub(i, 1)))))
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
                        or(shl(224, mod(and(alo, lane), p)), shl(192, mod(and(shr(80, alo), lane), p))),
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
                for { let j := 0 } lt(j, 16) { j := add(j, 1) } {
                    let scalar := shr(224, mload(add(rows, shl(2, add(shl(4, i), j)))))
                    let src := add(scratch, shl(6, j))
                    a := add(a, mul(scalar, mload(src)))
                    b := add(b, mul(scalar, mload(add(src, 32))))
                }
                mstore(
                    add(output, shl(5, i)),
                    or(
                        or(
                            or(shl(224, mod(and(a, mask), p)), shl(192, mod(and(shr(80, a), mask), p))),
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
