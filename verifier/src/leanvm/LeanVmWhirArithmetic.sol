// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { KoalaBearPackedField as Packed } from "../field/KoalaBearPackedField.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";

/// @dev Prepared evaluation of eq([x,x^2,...], point), with x in the base field.
library LeanVmWhirArithmetic {
    uint256 internal constant ONE = uint256(1) << 224;
    uint256 internal constant MODULUS = 2_130_706_433;

    function prepareBaseEq(uint256[] memory point, uint256 offset, uint256 variables)
        internal
        pure
        returns (uint256[] memory cache)
    {
        require(offset + variables <= point.length, "EQ_POINT");
        uint256 pairs = variables / 2;
        // five words for each whole pair of variables: `pairs` rounds down on purpose
        // forge-lint: disable-next-line(divide-before-multiply)
        cache = new uint256[](5 * pairs + 1);
        for (uint256 i; i < pairs; ++i) {
            // offset + 2i + 1 < offset + variables <= point.length (required above).
            uint256 r;
            uint256 s;
            unchecked {
                r = U.get(point, offset + 2 * i);
                s = U.get(point, offset + 2 * i + 1);
            }
            uint256 rs = Packed.mul(r, s);
            uint256 twiceRs = EF.add(rs, rs);
            uint256 twiceR = EF.add(r, r);
            uint256 twiceS = EF.add(s, s);
            // ((1-r)+(2r-1)x) * ((1-s)+(2s-1)x^2).
            uint256 a = EF.add(EF.sub(EF.sub(ONE, r), s), rs);
            uint256 b = EF.sub(EF.add(twiceR, s), EF.add(ONE, twiceRs));
            uint256 c = EF.sub(EF.add(twiceS, r), EF.add(ONE, twiceRs));
            uint256 d = EF.add(EF.sub(EF.sub(EF.add(twiceRs, twiceRs), twiceR), twiceS), ONE);
            uint256 ptr;
            assembly ("memory-safe") { ptr := add(add(cache, 32), mul(i, 160)) }
            storeForm(ptr, a);
            storeForm(ptr + 32, b);
            storeForm(ptr + 64, c);
            storeForm(ptr + 96, d);
            assembly ("memory-safe") {
                mstore(
                    add(ptr, 128),
                    or(
                        or(and(shr(96, a), 0xffffffff), shl(64, and(shr(96, b), 0xffffffff))),
                        or(
                            shl(128, and(shr(96, c), 0xffffffff)),
                            shl(192, and(shr(96, d), 0xffffffff))
                        )
                    )
                )
            }
        }
        // an odd last variable, after the whole pairs
        // forge-lint: disable-next-line(divide-before-multiply)
        if (variables & 1 != 0) cache[5 * pairs] = point[offset + variables - 1];
    }

    function evaluateBaseEq(uint256[] memory cache, uint256 variables, uint256 x)
        internal
        pure
        returns (uint256 out)
    {
        return evaluateBaseEqFrom(cache, 0, variables, x);
    }

    /// @dev evaluateBaseEq for the point suffix that starts `2 * pairs` coordinates into the
    /// point `cache` was prepared for: its pair forms are the cache's from pair `pairs` on, and
    /// the two points have the same last coordinate (the odd one, if `variables` is odd).
    function evaluateBaseEqFrom(uint256[] memory cache, uint256 pairs, uint256 variables, uint256 x)
        internal
        pure
        returns (uint256 out)
    {
        // Checked: with pairs = 0 it reverts exactly as evaluateBaseEq's formula did.
        require(x < MODULUS && cache.length == 5 * (pairs + variables / 2) + 1, "EQ_CACHE");
        uint256 current = x;
        uint256 start;
        // The pair forms used start at pair `pairs`; the odd coordinate, if any, follows them.
        assembly ("memory-safe") { start := add(add(cache, 32), mul(pairs, 160)) }
        uint256 r;
        // evaluatePair for every pair and mulForms of the running product; the first pair's
        // forms start the product. No pairs leaves the forms of one.
        // Canonical coefficients and x keep every cubic lane below 4*(p-1)^2 < 2^64; the
        // product uses the same canonical 64-bit-lane convolution bounds.
        assembly ("memory-safe") {
            // Returns the forms (bLow, bRev) of the pair at ptr evaluated at x = cur, and cur^4.
            function evaluatePair(ptr, cur) -> bLow, bRev, next {
                let M := 0x7f000001
                let x2 := mulmod(cur, cur, M)
                let x3 := mulmod(x2, cur, M)
                let pairLow :=
                    add(
                        add(mload(ptr), mul(mload(add(ptr, 32)), cur)),
                        add(mul(mload(add(ptr, 64)), x2), mul(mload(add(ptr, 96)), x3))
                    )
                let last :=
                    shr(
                        192,
                        mul(
                            mload(add(ptr, 128)),
                            or(or(x3, shl(64, x2)), or(shl(128, cur), shl(192, 1)))
                        )
                    )
                next := mulmod(x2, x2, M)
                let p1 := mod(and(shr(64, pairLow), 0xffffffffffffffff), M)
                let p2 := mod(and(shr(128, pairLow), 0xffffffffffffffff), M)
                let p3 := mod(shr(192, pairLow), M)
                bLow := or(
                    or(mod(and(pairLow, 0xffffffffffffffff), M), shl(64, p1)),
                    or(shl(128, p2), shl(192, p3))
                )
                bRev := or(or(mod(last, M), shl(64, p3)), or(shl(128, p2), shl(192, p1)))
            }
            let low := 1
            let rev := 0
            let ptr := start
            let end := add(ptr, mul(shr(1, variables), 160))
            if lt(ptr, end) {
                {
                    let M := 0x7f000001
                    let x2 := mulmod(current, current, M)
                    let x3 := mulmod(x2, current, M)
                    let pairLow :=
                        add(
                            add(mload(ptr), mul(mload(add(ptr, 32)), current)),
                            add(mul(mload(add(ptr, 64)), x2), mul(mload(add(ptr, 96)), x3))
                        )
                    let last :=
                        shr(
                            192,
                            mul(
                                mload(add(ptr, 128)),
                                or(or(x3, shl(64, x2)), or(shl(128, current), shl(192, 1)))
                            )
                        )
                    current := mulmod(x2, x2, M)
                    let p1 := mod(and(shr(64, pairLow), 0xffffffffffffffff), M)
                    let p2 := mod(and(shr(128, pairLow), 0xffffffffffffffff), M)
                    let p3 := mod(shr(192, pairLow), M)
                    low := or(
                        or(mod(and(pairLow, 0xffffffffffffffff), M), shl(64, p1)),
                        or(shl(128, p2), shl(192, p3))
                    )
                    rev := or(or(mod(last, M), shl(64, p3)), or(shl(128, p2), shl(192, p1)))
                }
                for { ptr := add(ptr, 160) } lt(ptr, end) { ptr := add(ptr, 160) } {
                    let bLow, bRev
                    bLow, bRev, current := evaluatePair(ptr, current)
                    // mulForms(low, rev, bLow, bRev).
                    let M := 0x7f000001
                    let c4 :=
                        add(
                            shr(192, mul(low, or(shr(64, bLow), shl(192, and(bRev, 0xffffffff))))),
                            mul(and(rev, 0xffffffff), and(bLow, 0xffffffff))
                        )
                    let lowProduct := mul(low, bLow)
                    let highProduct := mul(rev, bRev)
                    let c5 := shr(192, highProduct)
                    let c6 := and(shr(128, highProduct), 0xffffffffffffffff)
                    let c7 := and(shr(64, highProduct), 0xffffffffffffffff)
                    let c8 := and(highProduct, 0xffffffffffffffff)
                    let bias := shl(40, M)
                    let o1 := mod(add(and(shr(64, lowProduct), 0xffffffffffffffff), c6), M)
                    let o2 :=
                        mod(
                            add(
                                add(
                                    add(
                                        and(shr(128, lowProduct), 0xffffffffffffffff),
                                        sub(bias, c5)
                                    ),
                                    c7
                                ),
                                c8
                            ),
                            M
                        )
                    let o3 := mod(add(add(shr(192, lowProduct), sub(bias, c6)), c8), M)
                    low := or(
                        or(
                            mod(
                                add(add(and(lowProduct, 0xffffffffffffffff), c5), sub(bias, c8)),
                                M
                            ),
                            shl(64, o1)
                        ),
                        or(shl(128, o2), shl(192, o3))
                    )
                    rev := or(
                        or(mod(add(c4, sub(bias, c7)), M), shl(64, o3)),
                        or(shl(128, o2), shl(192, o1))
                    )
                }
            }
            // packForms(low, rev).
            out := or(
                or(
                    or(shl(224, and(low, 0xffffffff)), shl(192, and(shr(64, low), 0xffffffff))),
                    or(shl(160, and(shr(128, low), 0xffffffff)), shl(128, shr(192, low)))
                ),
                shl(96, and(rev, 0xffffffff))
            )
            r := mload(end)
        }
        if (variables & 1 != 0) {
            uint256 term = EF.add(EF.sub(ONE, r), EF.mulBase(EF.sub(EF.add(r, r), ONE), current));
            out = variables == 1 ? term : Packed.mul(out, term);
        }
    }

    function storeForm(uint256 ptr, uint256 b) private pure {
        assembly ("memory-safe") {
            mstore(
                ptr,
                or(
                    or(shr(224, b), shl(64, and(shr(192, b), 0xffffffff))),
                    or(
                        shl(128, and(shr(160, b), 0xffffffff)),
                        shl(192, and(shr(128, b), 0xffffffff))
                    )
                )
            )
        }
    }
}
