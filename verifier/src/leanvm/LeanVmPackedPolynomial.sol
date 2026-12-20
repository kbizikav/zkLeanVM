// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { KoalaBearPackedField as Packed } from "../field/KoalaBearPackedField.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";

/// @dev Callers validate all inputs as canonical packed quintic elements.
library LeanVmPackedPolynomial {
    uint256 internal constant ONE = uint256(1) << 224;

    function eqPolynomial(uint256[] memory p, uint256[] memory q)
        internal
        pure
        returns (uint256 acc)
    {
        require(p.length == q.length, "LEN");
        acc = ONE;
        uint256 pos;
        uint256 end;
        uint256 toQ;
        assembly ("memory-safe") {
            pos := add(p, 32)
            end := add(pos, shl(5, mload(p)))
            toQ := sub(q, p)
        }
        while (pos != end) {
            uint256 a;
            uint256 b;
            assembly ("memory-safe") {
                a := mload(pos)
                b := mload(add(pos, toQ))
                pos := add(pos, 32)
            }
            a = Packed.eq(a, b);
            acc = acc == ONE ? a : Packed.mul(acc, a);
        }
    }

    /// @dev Mutates the working evaluation array, in most-significant-coordinate order.
    function evaluateHypercube(uint256[] memory evaluations, uint256[] memory point)
        internal
        pure
        returns (uint256)
    {
        uint256 size = evaluations.length;
        require(size != 0 && (size & (size - 1)) == 0, "BAD_EVALS");
        require(size == (uint256(1) << point.length), "DIM");
        for (uint256 i; i < point.length; ++i) {
            size >>= 1;
            for (uint256 j; j < size; ++j) {
                evaluations[j] = EF.mulAdd(
                    point[i], EF.sub(evaluations[j + size], evaluations[j]), evaluations[j]
                );
            }
        }
        return evaluations[0];
    }

    /// @dev eq(point[start .. start + count), b) for every count-bit index b, with
    /// point[start] as the most significant bit.
    function eqTable(uint256[] memory point, uint256 start, uint256 count)
        internal
        pure
        returns (uint256[] memory out)
    {
        require(count < 32 && start + count <= point.length, "SELECTOR");
        out = new uint256[](uint256(1) << count);
        out[0] = ONE;
        uint256 size = 1;
        // start + i < start + count <= point.length (required above, count < 32 so no wrap);
        // at step i, size = 2^i and 2 * j - 1 < 2^(i + 1) <= 2^count = out.length.
        unchecked {
            for (uint256 i; i < count; ++i) {
                uint256 coordinate = U.get(point, start + i);
                for (uint256 j = size; j != 0; --j) {
                    uint256 left = U.get(out, j - 1);
                    uint256 right = Packed.mul(left, coordinate);
                    U.put(out, 2 * j - 2, EF.sub(left, right));
                    U.put(out, 2 * j - 1, right);
                }
                size <<= 1;
            }
        }
    }

    /// @dev Multilinear evaluation of base-field values, in most-significant-coordinate
    /// order. The index splits into a high and a low half: each block of low indices is a
    /// dot product of extension weights with base scalars, accumulated without reduction
    /// in 80-bit lanes (below 2^16 * (p-1)^2 < 2^78), then combined with the high weights.
    function evaluateBaseHypercube(uint256[] memory evaluations, uint256[] memory point)
        internal
        pure
        returns (uint256 out)
    {
        uint256 size = evaluations.length;
        require(size != 0 && (size & (size - 1)) == 0, "BAD_EVALS");
        require(size == (uint256(1) << point.length), "DIM");
        uint256 highVars = (point.length + 1) / 2;
        require(point.length - highVars <= 16, "DIM");
        uint256[] memory high = eqTable(point, 0, highVars);
        uint256[] memory low = eqTable(point, highVars, point.length - highVars);
        uint256[] memory inner = new uint256[](high.length);
        uint256 outOfRange;
        assembly ("memory-safe") {
            let p := 0x7f000001
            let m := 0xffffffff
            let lane := 0xffffffffffffffffffff
            // Temporary memory past the free pointer; nothing here outlives the block.
            let spread := mload(0x40)
            let spreadEnd := add(spread, shl(6, mload(low)))
            for {
                let src := add(low, 32)
                let dst := spread
            } lt(dst, spreadEnd) {
                src := add(src, 32)
                dst := add(dst, 64)
            } {
                let c := mload(src)
                mstore(
                    dst,
                    or(or(shr(224, c), shl(80, and(shr(192, c), m))), shl(160, and(shr(160, c), m)))
                )
                mstore(add(dst, 32), or(and(shr(128, c), m), shl(80, and(shr(96, c), m))))
            }
            let src := add(evaluations, 32)
            let innerEnd := add(add(inner, 32), shl(5, mload(inner)))
            for { let dst := add(inner, 32) } lt(dst, innerEnd) { dst := add(dst, 32) } {
                let lo := 0
                let hi := 0
                for { let w := spread } lt(w, spreadEnd) { w := add(w, 64) } {
                    let v := mload(src)
                    src := add(src, 32)
                    outOfRange := or(outOfRange, iszero(lt(v, p)))
                    lo := add(lo, mul(mload(w), v))
                    hi := add(hi, mul(mload(add(w, 32)), v))
                }
                mstore(
                    dst,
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
                )
            }
        }
        if (outOfRange != 0) {
            // Unreduced lanes may have wrapped; report the offending scalar instead.
            for (uint256 i; i < size; ++i) {
                EF.fromBase(evaluations[i]);
            }
        }
        unchecked {
            for (uint256 i; i < high.length; ++i) {
                // inner.length == high.length
                out = EF.mulAdd(U.get(high, i), U.get(inner, i), out);
            }
        }
    }

    /// @dev Evaluate consecutive Boolean prefix selectors at one immutable point.
    /// Binary increment preserves the prefix before the changed bit. The new
    /// right child is parent minus the preceding left child, including at zero.
    function eqIndexRange(uint256[] memory point, uint256 first, uint256 count, uint256 depth)
        internal
        pure
        returns (uint256[] memory weights)
    {
        require(depth <= point.length && depth < 256, "SELECTOR");
        uint256 limit = uint256(1) << depth;
        require(first <= limit && count <= limit - first, "SELECTOR");
        weights = new uint256[](count);
        if (count == 0) return weights;
        uint256[] memory prefixes = new uint256[](depth + 1);
        prefixes[0] = ONE;
        for (uint256 d; d < depth; ++d) {
            uint256 factor = (first >> (depth - 1 - d)) & 1 == 0 ? EF.sub(ONE, point[d]) : point[d];
            prefixes[d + 1] = Packed.mul(prefixes[d], factor);
        }
        weights[0] = prefixes[depth];
        for (uint256 i = 1; i < count; ++i) {
            uint256 index = first + i;
            uint256 d = depth;
            while ((index & 1) == 0) {
                --d;
                index >>= 1;
            }
            --d;
            prefixes[d + 1] = EF.sub(prefixes[d], prefixes[d + 1]);
            for (uint256 j = d + 1; j < depth; ++j) {
                prefixes[j + 1] = Packed.mul(prefixes[j], EF.sub(ONE, point[j]));
            }
            weights[i] = prefixes[depth];
        }
    }
}
