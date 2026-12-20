// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { KoalaBearPackedField as Packed } from "../field/KoalaBearPackedField.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";

/// @dev One cache belongs to one immutable evaluation point. Canonical packed
/// quintic elements have zero low bits, so bit zero records computed zero values.
library LeanVmWhirWeight {
    uint256 internal constant ONE = uint256(1) << 224;
    uint256 internal constant MAX_CACHE_DEPTH = 10;

    struct Cache {
        uint256 depth;
        uint256[] nodes;
    }

    function initialize(uint256 depth) internal pure returns (Cache memory cache) {
        require(depth <= MAX_CACHE_DEPTH, "WEIGHT_CACHE_DEPTH");
        cache.depth = depth;
        if (depth == 0) {
            cache.nodes = new uint256[](0);
        } else {
            cache.nodes = new uint256[](uint256(1) << (depth + 1));
            cache.nodes[1] = ONE | 1;
        }
    }

    /// @dev The binary heap node (1 << depth) + index stores the product of the
    /// selected first depth coordinates. Descendants share these exact factors.
    /// Heap keys stay below the node count by construction, so reads and the
    /// descent writes skip the array bounds checks.
    function selector(Cache memory cache, uint256[] memory point, uint256 index, uint256 count)
        internal
        pure
        returns (uint256 out)
    {
        require(count <= point.length && index < (uint256(1) << count), "SELECTOR");
        uint256 cached = count < cache.depth ? count : cache.depth;
        uint256 depth;
        out = ONE;
        if (cached != 0) {
            uint256 nodesPtr;
            {
                uint256[] memory nodes = cache.nodes;
                assembly ("memory-safe") { nodesPtr := add(nodes, 32) }
            }
            // 1 <= cached <= count and index < 2^count (required above), so index >> (count -
            // cached) < 2^cached and the key is below 2^(cached + 1) <= nodes.length.
            uint256 key;
            unchecked {
                key = (uint256(1) << cached) + (index >> (count - cached));
            }
            uint256 node;
            assembly ("memory-safe") { node := mload(add(nodesPtr, shl(5, key))) }
            depth = cached;
            // key has its top bit at position depth, so depth reaches 0 only at key 1, and node 1
            // (ONE | 1, set by initialize) is never zero: stores below use keys >= 2. So the
            // loop stops with depth >= 0 and --depth never wraps.
            while (node == 0) {
                key >>= 1;
                unchecked {
                    --depth;
                }
                assembly ("memory-safe") { node := mload(add(nodesPtr, shl(5, key))) }
            }
            out = node & ~uint256(1);
            // depth < cached <= count <= point.length (required above).
            while (depth < cached) {
                uint256 bit;
                uint256 coordinate;
                unchecked {
                    bit = (index >> (count - depth - 1)) & 1;
                    coordinate = U.get(point, depth);
                }
                key = (key << 1) | bit;
                uint256 factor = bit == 0 ? EF.sub(ONE, coordinate) : coordinate;
                out = Packed.mul(out, factor);
                uint256 stored = out | 1;
                assembly ("memory-safe") { mstore(add(nodesPtr, shl(5, key)), stored) }
                unchecked {
                    ++depth;
                }
            }
        }
        // Large boundary selectors share the cached prefix and evaluate only
        // their remaining suffix. No exponential allocation follows count.
        // depth < count <= point.length (required above).
        unchecked {
            for (; depth < count; ++depth) {
                uint256 coordinate = U.get(point, depth);
                uint256 factor =
                    (index >> (count - depth - 1)) & 1 == 0 ? EF.sub(ONE, coordinate) : coordinate;
                out = Packed.mul(out, factor);
            }
        }
    }

    /// @dev Sum gamma^i times selector(first+i), using aligned binary intervals.
    /// A full k-bit interval factors into k linear terms; no field division is used.
    function rangeSum(
        Cache memory cache,
        uint256[] memory point,
        uint256 first,
        uint256 count,
        uint256 depth,
        uint256[8] memory gammaSquares
    ) internal pure returns (uint256 sum) {
        require(depth <= point.length && depth < 256 && count < 256, "SELECTOR");
        uint256 limit = uint256(1) << depth;
        require(first <= limit && count <= limit - first, "SELECTOR");
        uint256[8] memory suffixWeights;
        suffixWeights[0] = ONE;
        // Invariant: first + count <= limit = 2^depth and count < 256. Every k used below has
        // 2^k <= count, so k <= 7 indexes the [8] arrays and k <= depth; with depth <=
        // point.length, depth - k never wraps and point[depth - k] (k >= 1) is in range.
        unchecked {
            for (uint256 k = 1; (uint256(1) << k) <= count; ++k) {
                _set8(
                    suffixWeights,
                    k,
                    Packed.mul(
                        _get8(suffixWeights, k - 1),
                        EF.mulAdd(
                            U.get(point, depth - k), EF.sub(_get8(gammaSquares, k - 1), ONE), ONE
                        )
                    )
                );
            }
            uint256 gammaPower = ONE;
            while (count != 0) {
                uint256 k;
                uint256 width = 1;
                while ((width << 1) <= count && (first & ((width << 1) - 1)) == 0) {
                    width <<= 1;
                    ++k;
                }
                uint256 weight = Packed.mul(
                    selector(cache, point, first >> k, depth - k), _get8(suffixWeights, k)
                );
                sum = EF.mulAdd(gammaPower, weight, sum);
                gammaPower = Packed.mul(gammaPower, _get8(gammaSquares, k));
                first += width; // width <= count, so first stays <= limit
                count -= width;
            }
        }
    }

    /// @dev rangeSum with its gamma power started at `gammaPower` instead of ONE:
    /// sum = sum_i gammaPower * gamma^i * selector(first+i) * suffix, and the returned power
    /// is gammaPower * gamma^count (the product of gammaSquares[k] over the blocks, whose
    /// widths 2^k sum to count). `table` holds the suffix weights of this depth:
    /// table[0] = filled, the largest k computed so far, and table[1 + k] = suffixWeights[k]
    /// of rangeSum for k <= filled (table[1] = ONE). suffixWeights[k] is a function of
    /// (point, depth, k, gammaSquares) only, so one table serves every call with the same
    /// point, depth and gammaSquares; the caller guarantees that.
    function rangeSumFrom(
        Cache memory cache,
        uint256[] memory point,
        uint256 first,
        uint256 count,
        uint256 depth,
        uint256[8] memory gammaSquares,
        uint256[9] memory table,
        uint256 gammaPower
    ) internal pure returns (uint256 sum, uint256) {
        require(depth <= point.length && depth < 256 && count < 256, "SELECTOR");
        uint256 limit = uint256(1) << depth;
        require(first <= limit && count <= limit - first, "SELECTOR");
        // Invariant as in rangeSum: every k computed or read below has 2^k <= count < 256 and
        // 2^k <= count <= limit - first <= 2^depth, so k <= 7 (table index 1 + k <= 8) and
        // k <= depth <= point.length (point[depth - k] in range for k >= 1). Entries left by
        // earlier calls of the same depth satisfy the same bound.
        unchecked {
            uint256 filled = _get9(table, 0);
            for (uint256 k = filled + 1; (uint256(1) << k) <= count; ++k) {
                _set9(
                    table,
                    1 + k,
                    Packed.mul(
                        _get9(table, k),
                        EF.mulAdd(
                            U.get(point, depth - k), EF.sub(_get8(gammaSquares, k - 1), ONE), ONE
                        )
                    )
                );
                filled = k;
            }
            _set9(table, 0, filled);
            while (count != 0) {
                uint256 k;
                uint256 width = 1;
                while ((width << 1) <= count && (first & ((width << 1) - 1)) == 0) {
                    width <<= 1;
                    ++k;
                }
                uint256 weight = selector(cache, point, first >> k, depth - k);
                // suffixWeights[0] = ONE and selector values are canonical: mul by ONE is the identity.
                if (k != 0) weight = Packed.mul(weight, _get9(table, 1 + k));
                sum = EF.mulAdd(gammaPower, weight, sum);
                gammaPower = Packed.mul(gammaPower, _get8(gammaSquares, k));
                first += width; // width <= count, so first stays <= limit
                count -= width;
            }
        }
        return (sum, gammaPower);
    }

    function _get9(uint256[9] memory values, uint256 index) private pure returns (uint256 value) {
        assembly ("memory-safe") { value := mload(add(values, shl(5, index))) }
    }

    function _set9(uint256[9] memory values, uint256 index, uint256 value) private pure {
        assembly ("memory-safe") { mstore(add(values, shl(5, index)), value) }
    }

    function _get8(uint256[8] memory values, uint256 index) private pure returns (uint256 value) {
        assembly ("memory-safe") { value := mload(add(values, shl(5, index))) }
    }

    function _set8(uint256[8] memory values, uint256 index, uint256 value) private pure {
        assembly ("memory-safe") { mstore(add(values, shl(5, index)), value) }
    }
}
