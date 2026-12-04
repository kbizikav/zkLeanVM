// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @dev Each opening contains BE-u32 leaf scalars followed by full 32-byte sibling
/// encodings. Keccak digests retain their first 30 bytes and zero the last two.
library LeanVmMerkle {
    uint256 internal constant MODULUS = 2_130_706_433;
    uint256 internal constant DIGEST_MASK = type(uint256).max << 16;

    /// @dev The batch contains full rows at sorted unique query indices, followed
    /// by 30-byte sibling digests in bottom-up, left-to-right frontier order.
    /// Query indices come from Fiat-Shamir; duplicate queries reuse one row.
    /// Returned row offsets follow the original query order. No transcript bytes
    /// are consumed or observed by this transport decoder.
    function openBatch(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 height,
        uint256[] memory indices,
        bytes32 expectedRoot
    ) internal pure returns (uint256[] memory leafOffsets, uint256 nextOffset) {
        require(height < 31, "MERKLE_INDEX");
        require(indices.length != 0, "MERKLE_EMPTY");
        require((uint256(expectedRoot) & 0xffff) == 0, "ROOT_DIGEST");
        leafOffsets = new uint256[](indices.length);
        uint256 scratchStart;
        assembly ("memory-safe") { scratchStart := mload(0x40) }
        (uint256[] memory sorted, uint256 unique) = _sortedUnique(height, indices, leafOffsets);
        uint256 rowBytes = leafScalars * 4;
        for (uint256 i; i < indices.length; ++i) {
            leafOffsets[i] = offset + leafOffsets[i] * rowBytes;
        }
        bytes32[] memory hashes = new bytes32[](unique);
        nextOffset = _openCanonicalBatch(
            proof, offset, leafScalars, height, sorted, hashes, unique, expectedRoot
        );
        // Only row offsets escape. They were allocated before the temporary
        // sorting, hashing, and frontier buffers.
        assembly ("memory-safe") { mstore(0x40, scratchStart) }
    }

    /// @dev The two C1 roots open the same sorted, deduplicated query set. This
    /// keeps its row-number map and frontier buffers across both authentications.
    function openTwoBatches(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 height,
        uint256[] memory indices,
        bytes32 primaryRoot,
        bytes32 secondaryRoot
    )
        internal
        pure
        returns (uint256[] memory rowNumbers, uint256 secondaryOffset, uint256 nextOffset)
    {
        require(height < 31, "MERKLE_INDEX");
        require(indices.length != 0, "MERKLE_EMPTY");
        require((uint256(primaryRoot) & 0xffff) == 0, "ROOT_DIGEST");
        rowNumbers = new uint256[](indices.length);
        uint256 scratchStart;
        assembly ("memory-safe") { scratchStart := mload(0x40) }
        (uint256[] memory sorted, uint256 unique) = _sortedUnique(height, indices, rowNumbers);

        // The single-root path may use `sorted` as its in-place node frontier.
        // Keep it intact here so the second root can reuse the same geometry.
        uint256[] memory nodes = new uint256[](unique);
        bytes32[] memory hashes = new bytes32[](unique);
        assembly ("memory-safe") {
            mcopy(add(nodes, 32), add(sorted, 32), shl(5, unique))
        }
        secondaryOffset = _openCanonicalBatch(
            proof, offset, leafScalars, height, nodes, hashes, unique, primaryRoot
        );

        require((uint256(secondaryRoot) & 0xffff) == 0, "ROOT_DIGEST");
        assembly ("memory-safe") {
            mcopy(add(nodes, 32), add(sorted, 32), shl(5, unique))
        }
        nextOffset = _openCanonicalBatch(
            proof, secondaryOffset, leafScalars, height, nodes, hashes, unique, secondaryRoot
        );
        assembly ("memory-safe") { mstore(0x40, scratchStart) }
    }

    /// @dev Three roots share one sorted query set and one node frontier.
    /// Batch bytes preserve the existing bottom-up sibling order exactly.
    function openThreeBatches(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 height,
        uint256[] memory indices,
        bytes32[3] memory roots
    ) internal pure returns (uint256[] memory rowNumbers, uint256 batchBytes, uint256 nextOffset) {
        require(height < 31, "MERKLE_INDEX");
        require(indices.length != 0, "MERKLE_EMPTY");
        require(
            ((uint256(roots[0]) | uint256(roots[1]) | uint256(roots[2])) & 0xffff) == 0,
            "ROOT_DIGEST"
        );
        rowNumbers = new uint256[](indices.length);
        uint256 scratchStart;
        assembly ("memory-safe") { scratchStart := mload(0x40) }
        (uint256[] memory nodes, uint256 unique) = _sortedUnique(height, indices, rowNumbers);
        uint256 internalNodes = height;
        assembly ("memory-safe") {
            // Neighbours stay separate for floor(log2(a ^ b)) levels above their own.
            for {
                let at := add(nodes, 64)
                let end := add(add(nodes, 32), shl(5, unique))
            } lt(at, end) { at := add(at, 32) } {
                let x := xor(mload(at), mload(sub(at, 32)))
                let highest := shl(4, gt(x, 0xffff))
                highest := or(highest, shl(3, gt(shr(highest, x), 0xff)))
                highest := or(highest, shl(2, gt(shr(highest, x), 0xf)))
                highest := or(highest, shl(1, gt(shr(highest, x), 3)))
                internalNodes := add(internalNodes, or(highest, gt(shr(highest, x), 1)))
            }
        }
        uint256 rowBytes = leafScalars * 4;
        batchBytes = unique * rowBytes + (internalNodes + 1 - unique) * 30;
        nextOffset = offset + 3 * batchBytes;
        require(nextOffset <= proof.length, "MERKLE_END");
        _openCanonicalThree(proof, offset, leafScalars, height, nodes, unique, batchBytes, roots);
        assembly ("memory-safe") { mstore(0x40, scratchStart) }
    }

    function _openCanonicalThree(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 height,
        uint256[] memory nodes,
        uint256 unique,
        uint256 batchBytes,
        bytes32[3] memory roots
    ) private pure {
        uint256 rowBytes = leafScalars * 4;
        bytes memory scratch = new bytes(rowBytes > 64 ? rowBytes + 1 : 65);
        bytes32[] memory hashes = new bytes32[](3 * unique);
        uint256 invalidFields;
        for (uint256 tree; tree < 3; ++tree) {
            invalidFields |= _hashRows(
                proof, offset + tree * batchBytes, leafScalars, unique, scratch, hashes, tree, 96
            );
        }
        require(invalidFields == 0, "LEAF_SCALAR");
        uint256 proofCursor;
        uint256 live;
        assembly ("memory-safe") {
            // Kept out of line by its `leave`; see _openCanonicalBatch.
            function walk3(first, end, digests, buffer, cursor, treeBytes, levels)
                -> lastEnd, lastCursor
            {
                lastEnd := end
                lastCursor := cursor
                if iszero(levels) { leave }
                mstore8(buffer, 1)
                for { } levels { levels := sub(levels, 1) } {
                    let write := first
                    // Three digests per node. Outputs never pass the inputs still to be read.
                    let input := digests
                    let output := digests
                    for { let read := first } lt(read, lastEnd) { } {
                        let node := mload(read)
                        let side := shl(5, and(node, 1))
                        read := add(read, 32)
                        switch and(
                            and(iszero(side), lt(read, lastEnd)), eq(mload(read), add(node, 1))
                        )
                        case 0 {
                            let currentSlot := add(add(buffer, 1), side)
                            let siblingSlot := sub(add(buffer, 33), side)
                            let sibling := lastCursor
                            mstore(currentSlot, mload(input))
                            mstore(siblingSlot, and(calldataload(sibling), not(0xffff)))
                            mstore(output, and(keccak256(buffer, 65), not(0xffff)))
                            sibling := add(sibling, treeBytes)
                            mstore(currentSlot, mload(add(input, 32)))
                            mstore(siblingSlot, and(calldataload(sibling), not(0xffff)))
                            mstore(add(output, 32), and(keccak256(buffer, 65), not(0xffff)))
                            sibling := add(sibling, treeBytes)
                            mstore(currentSlot, mload(add(input, 64)))
                            mstore(siblingSlot, and(calldataload(sibling), not(0xffff)))
                            mstore(add(output, 64), and(keccak256(buffer, 65), not(0xffff)))
                            lastCursor := add(lastCursor, 30)
                            input := add(input, 96)
                        }
                        default {
                            // The next live node is the right sibling; its digests follow.
                            mstore(add(buffer, 1), mload(input))
                            mstore(add(buffer, 33), mload(add(input, 96)))
                            mstore(output, and(keccak256(buffer, 65), not(0xffff)))
                            mstore(add(buffer, 1), mload(add(input, 32)))
                            mstore(add(buffer, 33), mload(add(input, 128)))
                            mstore(add(output, 32), and(keccak256(buffer, 65), not(0xffff)))
                            mstore(add(buffer, 1), mload(add(input, 64)))
                            mstore(add(buffer, 33), mload(add(input, 160)))
                            mstore(add(output, 64), and(keccak256(buffer, 65), not(0xffff)))
                            read := add(read, 32)
                            input := add(input, 192)
                        }
                        mstore(write, shr(1, node))
                        write := add(write, 32)
                        output := add(output, 96)
                    }
                    lastEnd := write
                }
            }
            let first := add(nodes, 32)
            let end, cursor := walk3(
                first,
                add(first, shl(5, unique)),
                add(hashes, 32),
                add(scratch, 32),
                add(add(proof.offset, offset), mul(unique, rowBytes)),
                batchBytes,
                height
            )
            proofCursor := sub(cursor, proof.offset)
            live := shr(5, sub(end, first))
        }
        require(proofCursor == offset + batchBytes, "MERKLE_END");
        require(
            live == 1 && nodes[0] == 0 && hashes[0] == roots[0] && hashes[1] == roots[1]
                && hashes[2] == roots[2],
            "MERKLE_ROOT"
        );
    }

    /// @dev Sorts the query indices and removes duplicates. rows[i] becomes the position of
    /// indices[i] in the sorted unique list; rows must be as long as indices. Sort keys
    /// carry the query number in their low 16 bits.
    function _sortedUnique(uint256 height, uint256[] memory indices, uint256[] memory rows)
        private
        pure
        returns (uint256[] memory sorted, uint256 unique)
    {
        uint256 count = indices.length;
        require(count < 65536, "MERKLE_INDEX");
        sorted = new uint256[](count);
        uint256 inRange = 1;
        assembly ("memory-safe") {
            let limit := shl(height, 1)
            let base := add(sorted, 32)
            for { let i := 0 } lt(i, count) { i := add(i, 1) } {
                let value := mload(add(add(indices, 32), shl(5, i)))
                inRange := and(inRange, lt(value, limit))
                let key := or(shl(16, value), i)
                let slot := add(base, shl(5, i))
                for { } gt(slot, base) { slot := sub(slot, 32) } {
                    let previous := mload(sub(slot, 32))
                    if lt(previous, key) { break }
                    mstore(slot, previous)
                }
                mstore(slot, key)
            }
            let last := not(0)
            for { let i := 0 } lt(i, count) { i := add(i, 1) } {
                let key := mload(add(base, shl(5, i)))
                if iszero(eq(shr(16, key), last)) {
                    last := shr(16, key)
                    mstore(add(base, shl(5, unique)), last)
                    unique := add(unique, 1)
                }
                mstore(add(add(rows, 32), shl(5, and(key, 0xffff))), sub(unique, 1))
            }
        }
        require(inRange != 0, "MERKLE_INDEX");
    }

    /// @dev Checks that every scalar of `count` consecutive rows is canonical and stores the
    /// row digests at hashes[first], hashes[first + stride / 32], ... The result is zero
    /// exactly when all scalars are below the modulus.
    function _hashRows(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 count,
        bytes memory scratch,
        bytes32[] memory hashes,
        uint256 first,
        uint256 stride
    ) private pure returns (uint256 invalidFields) {
        assembly ("memory-safe") {
            // Kept out of line by its `leave`; see _openCanonicalBatch.
            function hashRows(rowPointer, leafScalars_, buffer, out, end, stride_) -> invalid_ {
                if iszero(lt(out, end)) { leave }
                let rowBytes := shl(2, leafScalars_)
                let high := 0x8000000080000000800000008000000080000000800000008000000080000000
                mstore8(buffer, 0)
                for { } lt(out, end) { out := add(out, stride_) } {
                    let j := 0
                    for { } iszero(gt(add(j, 8), leafScalars_)) { j := add(j, 8) } {
                        let word := calldataload(add(rowPointer, shl(2, j)))
                        // Masking each lane to 31 bits prevents carries into an
                        // adjacent lane. The bias tests every coefficient against p.
                        invalid_ := or(
                            invalid_,
                            or(
                                and(word, high),
                                and(
                                    add(
                                        and(word, not(high)),
                                        0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                    ),
                                    high
                                )
                            )
                        )
                    }
                    for { } lt(j, leafScalars_) { j := add(j, 1) } {
                        invalid_ := or(
                            invalid_,
                            iszero(
                                lt(shr(224, calldataload(add(rowPointer, shl(2, j)))), 0x7f000001)
                            )
                        )
                    }
                    calldatacopy(add(buffer, 1), rowPointer, rowBytes)
                    mstore(out, and(keccak256(buffer, add(rowBytes, 1)), not(0xffff)))
                    rowPointer := add(rowPointer, rowBytes)
                }
            }
            let out := add(add(hashes, 32), shl(5, first))
            invalidFields := hashRows(
                add(proof.offset, offset),
                leafScalars,
                add(scratch, 32),
                out,
                add(out, mul(count, stride)),
                stride
            )
        }
    }

    function _openCanonicalBatch(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 height,
        uint256[] memory nodes,
        bytes32[] memory hashes,
        uint256 unique,
        bytes32 expectedRoot
    ) private pure returns (uint256 nextOffset) {
        uint256 rowBytes = leafScalars * 4;
        nextOffset = offset + unique * rowBytes;
        require(nextOffset <= proof.length, "MERKLE_END");
        uint256 scratchStart;
        assembly ("memory-safe") { scratchStart := mload(0x40) }
        bytes memory scratch = new bytes(rowBytes > 64 ? rowBytes + 1 : 65);
        require(
            _hashRows(proof, offset, leafScalars, unique, scratch, hashes, 0, 32) == 0,
            "LEAF_SCALAR"
        );
        // In-place reduction writes only entries already consumed. A paired
        // sibling is read before its parent overwrites an earlier frontier slot.
        uint256 live;
        assembly ("memory-safe") {
            // solc never inlines a function containing `leave`. Out of line, the loop
            // variables stay on the stack instead of in the caller's memory-spilled frame.
            function walk(first, end, toDigest, buffer, cursor, levels) -> lastEnd, lastCursor {
                lastEnd := end
                lastCursor := cursor
                if iszero(levels) { leave }
                mstore8(buffer, 1)
                for { } levels { levels := sub(levels, 1) } {
                    let write := first
                    for { let read := first } lt(read, lastEnd) { } {
                        let node := mload(read)
                        let side := shl(5, and(node, 1))
                        mstore(add(add(buffer, 1), side), mload(add(read, toDigest)))
                        read := add(read, 32)
                        switch and(
                            and(iszero(side), lt(read, lastEnd)), eq(mload(read), add(node, 1))
                        )
                        case 0 {
                            mstore(
                                sub(add(buffer, 33), side),
                                and(calldataload(lastCursor), not(0xffff))
                            )
                            lastCursor := add(lastCursor, 30)
                        }
                        default {
                            mstore(add(buffer, 33), mload(add(read, toDigest)))
                            read := add(read, 32)
                        }
                        mstore(write, shr(1, node))
                        mstore(add(write, toDigest), and(keccak256(buffer, 65), not(0xffff)))
                        write := add(write, 32)
                    }
                    lastEnd := write
                }
            }
            let first := add(nodes, 32)
            let end, cursor := walk(
                first,
                add(first, shl(5, unique)),
                sub(hashes, nodes),
                add(scratch, 32),
                add(proof.offset, nextOffset),
                height
            )
            nextOffset := sub(cursor, proof.offset)
            live := shr(5, sub(end, first))
        }
        // The frontier geometry determines the sibling count. Reads beyond
        // this calldata slice cannot be accepted, including at the final node.
        require(nextOffset <= proof.length, "MERKLE_END");
        require(live == 1 && nodes[0] == 0 && hashes[0] == expectedRoot, "MERKLE_ROOT");
        assembly ("memory-safe") { mstore(0x40, scratchStart) }
    }

    function open(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 height,
        uint256 index,
        bytes32 expectedRoot
    ) internal pure returns (uint256[] memory leaf, uint256 nextOffset) {
        require(height < 31 && index < (1 << height), "MERKLE_INDEX");
        require((uint256(expectedRoot) & 0xffff) == 0, "ROOT_DIGEST");
        nextOffset = offset + leafScalars * 4 + height * 32;
        require(nextOffset <= proof.length, "MERKLE_END");
        leaf = new uint256[](leafScalars);
        bytes memory encoded = new bytes(1 + leafScalars * 4);
        for (uint256 i; i < leafScalars; ++i) {
            uint256 value = uint32(bytes4(proof[offset + 4 * i:offset + 4 * i + 4]));
            require(value < MODULUS, "LEAF_SCALAR");
            leaf[i] = value;
        }
        assembly ("memory-safe") {
            calldatacopy(add(encoded, 33), add(proof.offset, offset), mul(leafScalars, 4))
        }
        bytes32 current = bytes32(uint256(keccak256(encoded)) & DIGEST_MASK);
        offset += leafScalars * 4;
        for (uint256 i; i < height; ++i) {
            bytes32 sibling = bytes32(proof[offset:offset + 32]);
            require((uint256(sibling) & 0xffff) == 0, "SIBLING_DIGEST");
            current = bytes32(
                uint256(
                    keccak256(
                        (index & 1) == 0
                            ? abi.encodePacked(bytes1(0x01), current, sibling)
                            : abi.encodePacked(bytes1(0x01), sibling, current)
                    )
                ) & DIGEST_MASK
            );
            offset += 32;
            index >>= 1;
        }
        require(current == expectedRoot, "MERKLE_ROOT");
    }
}
