// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { LeanVmGroupedLogUp as Grouped } from "./LeanVmGroupedLogUp.sol";
import { ILeanVmConstraints } from "./ILeanVmCallees.sol";

/// @dev The AIR and LogUp constraint polynomial of the leanVM tables, deployed apart from the
/// terminal verifier so that each contract fits the code size limit. Pure; the values must be
/// canonical packed quintic elements, which the caller's transcript reader guarantees.
contract LeanVmConstraints is ILeanVmConstraints {
    /// @dev The arguments are decoded in place: the calldata is copied to memory once and each
    /// ABI offset becomes a pointer where it lies, as the ABI form of every array is its memory
    /// form. Every array must lie inside the calldata; only the `Layout` head is allocated.
    function evaluate(
        Grouped.Layout calldata layout,
        Grouped.Claims calldata claims,
        Grouped.Challenges calldata challenges,
        uint256[] calldata point
    ) external pure returns (uint256) {
        Grouped.Layout memory l;
        Grouped.Claims memory c;
        Grouped.Challenges memory h;
        uint256[] memory p;
        assembly ("memory-safe") {
            // A dynamic array `relative` bytes past `base`, inside [.., end).
            function array(base, relative, end) -> pointer {
                if gt(relative, 0xffffffffffffffff) { revert(0, 0) }
                pointer := add(base, relative)
                if gt(add(pointer, 0x20), end) { revert(0, 0) }
                let length := mload(pointer)
                if gt(length, 0xffffffffffffffff) { revert(0, 0) }
                if gt(add(add(pointer, 0x20), shl(5, length)), end) { revert(0, 0) }
            }
            // A tuple head of `words` words `relative` bytes past `base`, inside [.., end).
            function head(base, relative, words, end) -> pointer {
                if gt(relative, 0xffffffffffffffff) { revert(0, 0) }
                pointer := add(base, relative)
                if gt(add(pointer, shl(5, words)), end) { revert(0, 0) }
            }
            let m := mload(0x40)
            let size := sub(calldatasize(), 4)
            calldatacopy(m, 4, size)
            let end := add(m, size)
            // Heads of l (8 words), c (2), its two groups (5 + 5) and h (5) lie past the copy,
            // which is never written: what an array reads depends only on the calldata.
            l := and(add(end, 31), not(31))
            mstore(0x40, add(l, 0x320))
            let base := add(m, sub(layout, 4))
            mstore(l, base)
            mstore(add(l, 0x20), add(base, 0xa0))
            mstore(add(l, 0x40), add(base, 0x140))
            mstore(add(l, 0x60), add(base, 0x1e0))
            mstore(add(l, 0x80), mload(add(base, 0x240)))
            mstore(add(l, 0xa0), mload(add(base, 0x260)))
            mstore(add(l, 0xc0), mload(add(base, 0x280)))
            mstore(add(l, 0xe0), mload(add(base, 0x2a0)))
            // Claims {uint256[][5] values, uint256[][5] points}
            let source := head(m, sub(claims, 4), 2, end)
            c := add(l, 0x100)
            for { let k := 0 } lt(k, 0x40) { k := add(k, 0x20) } {
                let group := head(source, mload(add(source, k)), 5, end)
                let table := add(add(c, 0x40), mul(k, 5))
                mstore(add(c, k), table)
                for { let i := 0 } lt(i, 0xa0) { i := add(i, 0x20) } {
                    mstore(add(table, i), array(group, mload(add(group, i)), end))
                }
            }
            // Challenges {gamma, betaEq, equality, alpha, balance}
            source := head(m, sub(challenges, 4), 5, end)
            h := add(c, 0x180)
            mstore(h, mload(source))
            mstore(add(h, 0x20), array(source, mload(add(source, 0x20)), end))
            mstore(add(h, 0x40), array(source, mload(add(source, 0x40)), end))
            mstore(add(h, 0x60), mload(add(source, 0x60)))
            mstore(add(h, 0x80), mload(add(source, 0x80)))
            p := sub(add(m, sub(point.offset, 4)), 0x20)
        }
        return Grouped.evaluate(l, c, h, p);
    }
}
