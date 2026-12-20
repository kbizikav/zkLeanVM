// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { KoalaBearPackedField as Packed } from "../field/KoalaBearPackedField.sol";
import { LeanVmTranscript as Transcript } from "./LeanVmTranscript.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";

library LeanVmPolynomial {
    using Transcript for Transcript.State;
    uint256 internal constant ONE = uint256(1) << 224;

    function slice(uint256[] memory values, uint256 start, uint256 length)
        internal
        pure
        returns (uint256[] memory out)
    {
        require(start + length <= values.length, "SLICE");
        out = new uint256[](length);
        assembly ("memory-safe") {
            mcopy(add(out, 32), add(add(values, 32), shl(5, start)), shl(5, length))
        }
    }

    function reverse(uint256[] memory values) internal pure returns (uint256[] memory out) {
        out = new uint256[](values.length);
        // i < values.length = out.length, so values.length - 1 - i is in [0, length).
        unchecked {
            for (uint256 i; i < values.length; ++i) {
                U.put(out, i, U.get(values, values.length - 1 - i));
            }
        }
    }

    function expand(uint256 value, uint256 count) internal pure returns (uint256[] memory point) {
        point = new uint256[](count);
        unchecked {
            for (uint256 i; i < count; ++i) {
                U.put(point, i, value); // i < count = point.length
                value = EF.square(value);
            }
        }
    }

    function horner(uint256[] memory coefficients, uint256 value) internal pure returns (uint256) {
        return hornerFrom(coefficients, value, 0);
    }

    /// @dev Horner's rule continued from `acc`:
    /// values[0] + x (values[1] + ... + x (values[n-1] + x acc)).
    /// The loop walks pointers: no bounds checks, and the early return keeps it out of line.
    /// The step is KoalaBearExt5.mulAdd(acc, x, value), copied into the loop as a Yul function
    /// (solc inlines it: one call site) so no call/return or argument shuffling per step; the
    /// test r3mul/R3MulDiff.t.sol checks it against the library function.
    function hornerFrom(uint256[] memory values, uint256 x, uint256 acc)
        internal
        pure
        returns (uint256)
    {
        assembly ("memory-safe") {
            function mulAdd(a, b, c) -> out {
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
                                mod(
                                    add(c7, add(c8, add(c2, sub(0x3f800000800000000, c5)))),
                                    0x7f000001
                                )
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
            let first := add(values, 32)
            let at := add(first, shl(5, mload(values)))
            if iszero(eq(at, first)) {
                if iszero(acc) {
                    at := sub(at, 32)
                    acc := mload(at)
                }
                for { } iszero(eq(at, first)) { } {
                    at := sub(at, 32)
                    acc := mulAdd(acc, x, mload(at))
                }
            }
        }
        return acc;
    }

    function hornerBase(uint256[] memory coefficients, uint256 value)
        internal
        pure
        returns (uint256 out)
    {
        require(value < 2_130_706_433, "BASE_HORNER");
        if (coefficients.length == 0) return 0;
        out = coefficients[coefficients.length - 1];
        for (uint256 i = coefficients.length - 1; i != 0; --i) {
            out = EF.add(coefficients[i - 1], EF.mulBase(out, value));
        }
    }

    /// @dev Checks coefficients(points[k]) == expected[k] for base-field points.
    /// Coefficient lanes are spread to radix 2^80 once; each point then costs two
    /// integer multiplications per coefficient and one reduction per lane at the end.
    /// Lanes stay below n * (p-1)^2 < 2^10 * 2^62 < 2^80, so they never carry.
    function hornerBaseAllEqual(
        uint256[] memory coefficients,
        uint256[] memory points,
        uint256[] memory expected
    ) internal pure returns (bool ok) {
        require(coefficients.length <= 1024 && points.length == expected.length, "BASE_HORNER");
        assembly ("memory-safe") {
            let p := 0x7f000001
            let mask := 0xffffffff
            let lane := 0xffffffffffffffffffff
            let n := mload(coefficients)
            // Temporary memory past the free pointer; nothing here outlives the block.
            let spread := mload(0x40)
            let end := add(spread, shl(6, n))
            for {
                let src := add(coefficients, 32)
                let dst := spread
            } lt(dst, end) {
                src := add(src, 32)
                dst := add(dst, 64)
            } {
                let c := mload(src)
                mstore(
                    dst,
                    or(
                        or(shr(224, c), shl(80, and(shr(192, c), mask))),
                        shl(160, and(shr(160, c), mask))
                    )
                )
                mstore(add(dst, 32), or(and(shr(128, c), mask), shl(80, and(shr(96, c), mask))))
            }
            // Zero coefficients up to a multiple of eight (fresh memory may hold anything), so the
            // loop below takes eight per step; they add nothing to the lanes, and n rounded up
            // stays <= 1024, so the lane bound above still holds.
            for { } and(shl(6, 7), sub(end, spread)) { end := add(end, 64) } {
                mstore(end, 0)
                mstore(add(end, 32), 0)
            }
            ok := 1
            let count := mload(points)
            for { let k := 0 } lt(k, count) { k := add(k, 1) } {
                let z := mload(add(add(points, 32), shl(5, k)))
                if iszero(lt(z, p)) { ok := 0 }
                let lo := 0
                let hi := 0
                let power := 1
                for { let at := spread } lt(at, end) { at := add(at, 512) } {
                    lo := add(lo, mul(mload(at), power))
                    hi := add(hi, mul(mload(add(at, 32)), power))
                    power := mulmod(power, z, p)
                    lo := add(lo, mul(mload(add(at, 64)), power))
                    hi := add(hi, mul(mload(add(at, 96)), power))
                    power := mulmod(power, z, p)
                    lo := add(lo, mul(mload(add(at, 128)), power))
                    hi := add(hi, mul(mload(add(at, 160)), power))
                    power := mulmod(power, z, p)
                    lo := add(lo, mul(mload(add(at, 192)), power))
                    hi := add(hi, mul(mload(add(at, 224)), power))
                    power := mulmod(power, z, p)
                    lo := add(lo, mul(mload(add(at, 256)), power))
                    hi := add(hi, mul(mload(add(at, 288)), power))
                    power := mulmod(power, z, p)
                    lo := add(lo, mul(mload(add(at, 320)), power))
                    hi := add(hi, mul(mload(add(at, 352)), power))
                    power := mulmod(power, z, p)
                    lo := add(lo, mul(mload(add(at, 384)), power))
                    hi := add(hi, mul(mload(add(at, 416)), power))
                    power := mulmod(power, z, p)
                    lo := add(lo, mul(mload(add(at, 448)), power))
                    hi := add(hi, mul(mload(add(at, 480)), power))
                    power := mulmod(power, z, p)
                }
                let value :=
                    or(
                        or(
                            or(
                                shl(224, mod(and(lo, lane), p)),
                                shl(192, mod(and(shr(80, lo), lane), p))
                            ),
                            or(shl(160, mod(shr(160, lo), p)), shl(128, mod(and(hi, lane), p)))
                        ),
                        shl(96, mod(shr(80, hi), p))
                    )
                if iszero(eq(value, mload(add(add(expected, 32), shl(5, k))))) {
                    ok := 0
                }
            }
        }
    }

    function sumcheck(
        Transcript.State memory state,
        bytes calldata transcript,
        uint256 target,
        uint256 rounds,
        uint256 degree,
        uint256 powBits
    ) internal pure returns (uint256[] memory point, uint256 finalValue) {
        point = new uint256[](rounds);
        // Nothing to reduce. The early return also keeps this loop out of line.
        if (rounds == 0) return (point, target);
        // Every caller passes a constant degree (2 or 11), so degree + 1 cannot wrap; i < rounds
        // = point.length.
        for (uint256 i; i < rounds; ++i) {
            uint256[] memory coefficients;
            unchecked {
                coefficients = state.readExtension(transcript, degree + 1);
            }
            // readExtension returned degree + 1 >= 1 values; j < coefficients.length.
            uint256 sum = U.get(coefficients, 0);
            unchecked {
                for (uint256 j; j < coefficients.length; ++j) {
                    sum = EF.add(sum, U.get(coefficients, j));
                }
            }
            require(sum == target, "SUMCHECK_IDENTITY");
            state.checkPow(transcript, powBits);
            uint256 challenge = state.sample();
            U.put(point, i, challenge);
            target = horner(coefficients, challenge);
        }
        finalValue = target;
    }

    function eqIndex(uint256[] memory point, uint256 index, uint256 count)
        internal
        pure
        returns (uint256 out)
    {
        require(count <= point.length && index < (uint256(1) << count), "SELECTOR");
        out = ONE;
        for (uint256 i; i < count; ++i) {
            out = Packed.mul(
                out, (index >> (count - 1 - i)) & 1 == 0 ? EF.sub(ONE, point[i]) : point[i]
            );
        }
    }

    function next(uint256[] memory x, uint256[] memory y) internal pure returns (uint256 out) {
        require(x.length == y.length, "NEXT_DIM");
        uint256 prefix = ONE;
        uint256 product = ONE;
        for (uint256 i; i < x.length; ++i) {
            uint256 xy = Packed.mul(x[i], y[i]);
            uint256 xOnly = EF.sub(x[i], xy);
            uint256 yOnly = EF.sub(y[i], xy);
            out = EF.mulAdd(prefix, yOnly, Packed.mul(xOnly, out));
            prefix = Packed.mul(prefix, EF.sub(ONE, EF.add(xOnly, yOnly)));
            product = Packed.mul(product, xy);
        }
        out = EF.add(out, product);
    }

    /// @dev The successor recurrence also computes the ordinary equality product.
    function nextAndEq(uint256[] memory x, uint256[] memory y, uint256 offset)
        internal
        pure
        returns (uint256 out, uint256 equality)
    {
        unchecked {
            // The subtraction runs only when offset <= y.length.
            require(offset <= y.length && x.length == y.length - offset, "NEXT_DIM");
        }
        // Per coordinate, with a = x(1-y), b = y(1-x), e = 1 - a - b:
        //   out' = a*out + eq*b, eq' = eq*e, product' = product*xy.
        // Since eq*b = eq - eq*a - eq', out' = a*(out - eq) + (eq - eq'): four products
        // instead of five. Coordinate 0 starts from out = 0, eq = product = ONE, so
        // out = b, eq = e, product = xy. All operands are canonical (sampled points).
        equality = ONE;
        uint256 product = ONE;
        // offset + i < offset + x.length = y.length (required above).
        if (x.length != 0) {
            uint256 x0 = U.get(x, 0);
            uint256 y0 = U.get(y, offset);
            product = Packed.mul(x0, y0);
            out = EF.sub(y0, product);
            equality = Packed.eq(x0, y0);
        }
        for (uint256 i = 1; i < x.length;) {
            uint256 xi = U.get(x, i);
            uint256 yi;
            unchecked {
                yi = U.get(y, offset + i);
            }
            uint256 xy = Packed.mul(xi, yi);
            uint256 xOnly = EF.sub(xi, xy);
            uint256 nextEquality = Packed.mul(equality, EF.sub(ONE, EF.add(xOnly, EF.sub(yi, xy))));
            out = EF.mulAdd(xOnly, EF.sub(out, equality), EF.sub(equality, nextEquality));
            equality = nextEquality;
            product = Packed.mul(product, xy);
            unchecked {
                ++i;
            }
        }
        out = EF.add(out, product);
    }

    function evaluateCoefficients(uint256[] memory values, uint256[] memory point)
        internal
        pure
        returns (uint256 out)
    {
        require(values.length == (uint256(1) << point.length), "COEFF_DIM");
        // Coefficient-form multilinear evaluation has no (1-r) terms.
        uint256[] memory work = slice(values, 0, values.length);
        uint256 half = values.length * 32;
        for (uint256 i; i < point.length; ++i) {
            half >>= 1;
            uint256 x = U.get(point, i); // i < point.length
            uint256 pos;
            uint256 end;
            assembly ("memory-safe") {
                pos := add(work, 32)
                end := add(pos, half)
            }
            while (pos != end) {
                uint256 low;
                uint256 high;
                assembly ("memory-safe") {
                    low := mload(pos)
                    high := mload(add(pos, half))
                }
                low = EF.mulAdd(high, x, low);
                assembly ("memory-safe") {
                    mstore(pos, low)
                    pos := add(pos, 32)
                }
            }
        }
        out = work[0];
    }

    function log2(uint256 value) internal pure returns (uint256 out) {
        require(value != 0 && (value & (value - 1)) == 0, "POWER_OF_TWO");
        // out < 256: value has one set bit.
        unchecked {
            while (value > 1) {
                value >>= 1;
                ++out;
            }
        }
    }
}
