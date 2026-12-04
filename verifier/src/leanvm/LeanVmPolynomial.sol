// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;
import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { KoalaBearPackedField as Packed } from "../field/KoalaBearPackedField.sol";
import { LeanVmTranscript as Transcript } from "./LeanVmTranscript.sol";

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
        for (uint256 i; i < values.length; ++i) {
            out[i] = values[values.length - 1 - i];
        }
    }

    function expand(uint256 value, uint256 count) internal pure returns (uint256[] memory point) {
        point = new uint256[](count);
        for (uint256 i; i < count; ++i) {
            point[i] = value;
            value = EF.square(value);
        }
    }

    function horner(uint256[] memory coefficients, uint256 value) internal pure returns (uint256) {
        return hornerFrom(coefficients, value, 0);
    }

    /// @dev Horner's rule continued from `acc`:
    /// values[0] + x (values[1] + ... + x (values[n-1] + x acc)).
    /// The loop walks pointers: no bounds checks, and the early return keeps it out of line.
    function hornerFrom(uint256[] memory values, uint256 x, uint256 acc)
        internal
        pure
        returns (uint256)
    {
        if (values.length == 0) return acc;
        uint256 first;
        uint256 at;
        assembly ("memory-safe") {
            first := add(values, 32)
            at := add(first, shl(5, mload(values)))
            if iszero(acc) {
                at := sub(at, 32)
                acc := mload(at)
            }
        }
        while (at != first) {
            uint256 value;
            assembly ("memory-safe") {
                at := sub(at, 32)
                value := mload(at)
            }
            acc = EF.add(value, Packed.mul(acc, x));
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
            for { let src := add(coefficients, 32) let dst := spread } lt(dst, end) { src := add(src, 32) dst := add(dst, 64) } {
                let c := mload(src)
                mstore(dst, or(or(shr(224, c), shl(80, and(shr(192, c), mask))), shl(160, and(shr(160, c), mask))))
                mstore(add(dst, 32), or(and(shr(128, c), mask), shl(80, and(shr(96, c), mask))))
            }
            ok := 1
            let count := mload(points)
            for { let k := 0 } lt(k, count) { k := add(k, 1) } {
                let z := mload(add(add(points, 32), shl(5, k)))
                if iszero(lt(z, p)) { ok := 0 }
                let lo := 0
                let hi := 0
                let power := 1
                for { let at := spread } lt(at, end) { at := add(at, 64) } {
                    lo := add(lo, mul(mload(at), power))
                    hi := add(hi, mul(mload(add(at, 32)), power))
                    power := mulmod(power, z, p)
                }
                let value := or(
                    or(
                        or(shl(224, mod(and(lo, lane), p)), shl(192, mod(and(shr(80, lo), lane), p))),
                        or(shl(160, mod(shr(160, lo), p)), shl(128, mod(and(hi, lane), p)))
                    ),
                    shl(96, mod(shr(80, hi), p))
                )
                if iszero(eq(value, mload(add(add(expected, 32), shl(5, k))))) { ok := 0 }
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
        for (uint256 i; i < rounds; ++i) {
            uint256[] memory coefficients = state.readExtension(transcript, degree + 1);
            uint256 sum = coefficients[0];
            for (uint256 j; j < coefficients.length; ++j) {
                sum = EF.add(sum, coefficients[j]);
            }
            require(sum == target, "SUMCHECK_IDENTITY");
            state.checkPow(transcript, powBits);
            point[i] = state.sample();
            target = horner(coefficients, point[i]);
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
            out = EF.add(Packed.mul(xOnly, out), Packed.mul(prefix, yOnly));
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
        require(offset <= y.length && x.length == y.length - offset, "NEXT_DIM");
        equality = ONE;
        uint256 product = ONE;
        for (uint256 i; i < x.length; ++i) {
            uint256 xy = Packed.mul(x[i], y[offset + i]);
            uint256 xOnly = EF.sub(x[i], xy);
            uint256 yOnly = EF.sub(y[offset + i], xy);
            out = EF.add(Packed.mul(xOnly, out), Packed.mul(equality, yOnly));
            equality = Packed.mul(equality, EF.sub(ONE, EF.add(xOnly, yOnly)));
            product = Packed.mul(product, xy);
        }
        out = EF.add(out, product);
    }

    function coefficients(uint256[] memory values, uint256[] memory point)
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
            uint256 x = point[i];
            uint256 at;
            uint256 end;
            assembly ("memory-safe") {
                at := add(work, 32)
                end := add(at, half)
            }
            while (at != end) {
                uint256 low;
                uint256 high;
                assembly ("memory-safe") {
                    low := mload(at)
                    high := mload(add(at, half))
                }
                low = EF.add(low, Packed.mul(high, x));
                assembly ("memory-safe") {
                    mstore(at, low)
                    at := add(at, 32)
                }
            }
        }
        out = work[0];
    }

    function log2(uint256 value) internal pure returns (uint256 out) {
        require(value != 0 && (value & (value - 1)) == 0, "POWER_OF_TWO");
        while (value > 1) {
            value >>= 1;
            out += 1;
        }
    }
}
