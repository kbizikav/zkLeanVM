// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

/// @dev Each opening contains BE-u32 leaf scalars followed by full 32-byte sibling
/// encodings. Keccak digests retain their first 30 bytes and zero the last two.
///
/// Batch openings keep their frontier interleaved: entry k holds the node number
/// followed by its digest(s), at a fixed stride (64 bytes for one tree, 128 for
/// three). Node hashes use a 65-byte buffer in unallocated memory 32 bytes above the
/// free memory pointer (which is never written by a walk): its first byte holds the
/// 0x01 domain byte, followed by the left and the right digest slot. Both digest slots
/// only ever receive masked digests or 30-byte calldata copies, so their last two
/// bytes stay zero. Each level stores an all-ones sentinel in the node word just past
/// its live entries (at most at the free memory pointer, below the hash buffer). Node
/// numbers are below 2^30, so no node + 1 equals the sentinel, and the sibling test
/// needs no bounds comparison.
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
        // Row offsets are written with wrapping arithmetic. Whenever any of them
        // wraps, offset + unique * rowBytes wraps as well and the checked sum in
        // _openCanonicalBatch panics before anything is returned.
        uint256 rowScale;
        assembly ("memory-safe") { rowScale := shl(2, leafScalars) }
        (uint256 frontier, uint256 unique) =
            _sortedUnique(height, indices, leafOffsets, offset, rowScale, 64);
        nextOffset =
            _openCanonicalBatch(proof, offset, leafScalars, height, frontier, unique, expectedRoot);
        // Only row offsets escape. They were allocated before the temporary
        // sorting, hashing, and frontier buffers.
        assembly ("memory-safe") { mstore(0x40, scratchStart) }
    }

    /// @dev The two C1 roots open the same sorted, deduplicated query set. This
    /// keeps its row-number map and sorted node list across both authentications.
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
        (uint256 sorted, uint256 unique) = _sortedUnique(height, indices, rowNumbers, 0, 1, 32);

        // The walk reduces its frontier in place; refill the node numbers per root.
        uint256 frontier;
        assembly ("memory-safe") {
            frontier := mload(0x40)
            mstore(0x40, add(frontier, shl(6, unique)))
            for { let i := 0 } lt(i, unique) { i := add(i, 1) } {
                mstore(add(frontier, shl(6, i)), mload(add(sorted, shl(5, i))))
            }
        }
        secondaryOffset =
            _openCanonicalBatch(proof, offset, leafScalars, height, frontier, unique, primaryRoot);

        require((uint256(secondaryRoot) & 0xffff) == 0, "ROOT_DIGEST");
        assembly ("memory-safe") {
            for { let i := 0 } lt(i, unique) { i := add(i, 1) } {
                mstore(add(frontier, shl(6, i)), mload(add(sorted, shl(5, i))))
            }
        }
        nextOffset = _openCanonicalBatch(
            proof, secondaryOffset, leafScalars, height, frontier, unique, secondaryRoot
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
        (uint256 frontier, uint256 unique) = _sortedUnique(height, indices, rowNumbers, 0, 1, 128);
        uint256 internalNodes = height;
        assembly ("memory-safe") {
            // Neighbours stay separate for floor(log2(a ^ b)) levels above their own.
            for {
                let at := add(frontier, 128)
                let end := add(frontier, shl(7, unique))
            } lt(at, end) { at := add(at, 128) } {
                let x := xor(mload(at), mload(sub(at, 128)))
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
        _openCanonicalThree(proof, offset, leafScalars, height, frontier, unique, batchBytes, roots);
        assembly ("memory-safe") { mstore(0x40, scratchStart) }
    }

    function _openCanonicalThree(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 height,
        uint256 frontier,
        uint256 unique,
        uint256 batchBytes,
        bytes32[3] memory roots
    ) private pure {
        uint256 rowBytes = leafScalars * 4;
        uint256 invalidFields;
        for (uint256 tree; tree < 3; ++tree) {
            invalidFields |= _hashRows(
                proof,
                offset + tree * batchBytes,
                leafScalars,
                unique,
                frontier + 32 * (tree + 1),
                128
            );
        }
        require(invalidFields == 0, "LEAF_SCALAR");
        uint256 proofCursor;
        uint256 live;
        assembly ("memory-safe") {
            // solc never inlines a function containing `leave`. Out of line, the loop
            // variables stay on the stack instead of in the caller's memory-spilled frame.
            function walk3(first, end, cursor, treeBytes, levels, hS) -> lastEnd, lastCursor {
                let hL := add(hS, 1)
                let hR := add(hS, 33)
                lastEnd := end
                lastCursor := cursor
                if iszero(levels) { leave }
                let treeBytes2 := add(treeBytes, treeBytes)
                for { } levels { levels := sub(levels, 1) } {
                    mstore(lastEnd, not(0))
                    let write := first
                    // Outputs never pass the inputs still to be read.
                    for { let read := first } lt(read, lastEnd) { write := add(write, 128) } {
                        let node := mload(read)
                        mstore(write, shr(1, node))
                        if and(node, 1) {
                            mstore(hR, mload(add(read, 32)))
                            calldatacopy(hL, lastCursor, 30)
                            mstore(add(write, 32), and(keccak256(hS, 65), not(0xffff)))
                            mstore(hR, mload(add(read, 64)))
                            calldatacopy(hL, add(lastCursor, treeBytes), 30)
                            mstore(add(write, 64), and(keccak256(hS, 65), not(0xffff)))
                            mstore(hR, mload(add(read, 96)))
                            calldatacopy(hL, add(lastCursor, treeBytes2), 30)
                            mstore(add(write, 96), and(keccak256(hS, 65), not(0xffff)))
                            lastCursor := add(lastCursor, 30)
                            read := add(read, 128)
                            continue
                        }
                        switch eq(mload(add(read, 128)), add(node, 1))
                        case 0 {
                            mstore(hL, mload(add(read, 32)))
                            calldatacopy(hR, lastCursor, 30)
                            mstore(add(write, 32), and(keccak256(hS, 65), not(0xffff)))
                            mstore(hL, mload(add(read, 64)))
                            calldatacopy(hR, add(lastCursor, treeBytes), 30)
                            mstore(add(write, 64), and(keccak256(hS, 65), not(0xffff)))
                            mstore(hL, mload(add(read, 96)))
                            calldatacopy(hR, add(lastCursor, treeBytes2), 30)
                            mstore(add(write, 96), and(keccak256(hS, 65), not(0xffff)))
                            lastCursor := add(lastCursor, 30)
                            read := add(read, 128)
                        }
                        default {
                            mstore(hL, mload(add(read, 32)))
                            mstore(hR, mload(add(read, 160)))
                            mstore(add(write, 32), and(keccak256(hS, 65), not(0xffff)))
                            mstore(hL, mload(add(read, 64)))
                            mstore(hR, mload(add(read, 192)))
                            mstore(add(write, 64), and(keccak256(hS, 65), not(0xffff)))
                            mstore(hL, mload(add(read, 96)))
                            mstore(hR, mload(add(read, 224)))
                            mstore(add(write, 96), and(keccak256(hS, 65), not(0xffff)))
                            read := add(read, 256)
                        }
                    }
                    lastEnd := write
                }
            }
            // Node hashes use 65 bytes of unallocated memory 32 bytes above the free pointer;
            // the word at the free pointer may receive the first level's sentinel.
            let buffer := add(mload(0x40), 32)
            mstore(buffer, 1)
            mstore(add(buffer, 32), 0)
            mstore(add(buffer, 64), 0)
            let end, cursor :=
                walk3(
                    frontier,
                    add(frontier, shl(7, unique)),
                    add(add(proof.offset, offset), mul(unique, rowBytes)),
                    batchBytes,
                    height,
                    add(buffer, 31)
                )
            proofCursor := sub(cursor, proof.offset)
            live := shr(7, sub(end, frontier))
        }
        require(proofCursor == offset + batchBytes, "MERKLE_END");
        bytes32 root0;
        bytes32 root1;
        bytes32 root2;
        uint256 node;
        assembly ("memory-safe") {
            node := mload(frontier)
            root0 := mload(add(frontier, 32))
            root1 := mload(add(frontier, 64))
            root2 := mload(add(frontier, 96))
        }
        require(
            live == 1 && node == 0 && root0 == roots[0] && root1 == roots[1] && root2 == roots[2],
            "MERKLE_ROOT"
        );
    }

    /// @dev Sorts the query indices and removes duplicates. The sorted unique values are
    /// written to a fresh buffer at `frontier`, one every `stride` bytes. rows[i] becomes
    /// rowBase + rowScale * (position of indices[i] in the sorted unique list); rows must
    /// be as long as indices. Sort keys carry the query number in their low 16 bits.
    function _sortedUnique(
        uint256 height,
        uint256[] memory indices,
        uint256[] memory rows,
        uint256 rowBase,
        uint256 rowScale,
        uint256 stride
    ) private pure returns (uint256 frontier, uint256 unique) {
        uint256 count = indices.length;
        require(count < 65_536, "MERKLE_INDEX");
        uint256 inRange;
        assembly ("memory-safe") {
            // Both phases run in out-of-line functions (solc never inlines a function
            // containing `leave`; here `leave` is the loop exit), so their loop state stays
            // off the stack frame of the opening functions this function is inlined into.
            function sortKeys(base, source, count_, limit) -> inRange_ {
                let value := mload(source)
                inRange_ := lt(value, limit)
                mstore(base, shl(16, value))
                for { let i := 1 } 1 { i := add(i, 1) } {
                    if iszero(lt(i, count_)) { leave }
                    value := mload(add(source, shl(5, i)))
                    inRange_ := and(inRange_, lt(value, limit))
                    let key := or(shl(16, value), i)
                    // Keys are distinct (their low 16 bits are the query number): binary search
                    // for the first slot holding a larger key, then shift the tail up by one word.
                    let end := add(base, shl(5, i))
                    let lo := base
                    for { let hi := end } lt(lo, hi) { } {
                        let mid := add(lo, shl(5, shr(6, sub(hi, lo))))
                        switch lt(mload(mid), key)
                        case 0 { hi := mid }
                        default { lo := add(mid, 32) }
                    }
                    mcopy(add(lo, 32), lo, sub(end, lo))
                    mstore(lo, key)
                }
            }
            function writeUnique(at, keysEnd, out, stride_, rowsData, row, rowScale_) -> unique_ {
                let last := not(0)
                for { } 1 { at := add(at, 32) } {
                    if iszero(lt(at, keysEnd)) { leave }
                    let key := mload(at)
                    if iszero(eq(shr(16, key), last)) {
                        last := shr(16, key)
                        out := add(out, stride_)
                        mstore(out, last)
                        row := add(row, rowScale_)
                        unique_ := add(unique_, 1)
                    }
                    mstore(add(rowsData, shl(5, and(key, 0xffff))), row)
                }
            }
            // Insertion sort of the keys in temporary memory; sorted unique values are
            // then written to the frontier, which stays allocated for the caller.
            let base := mload(0x40)
            let keysEnd := add(base, shl(5, count))
            frontier := keysEnd
            mstore(0x40, add(frontier, mul(count, stride)))
            inRange := sortKeys(base, add(indices, 32), count, shl(height, 1))
            unique := writeUnique(
                base,
                keysEnd,
                sub(frontier, stride),
                stride,
                add(rows, 32),
                sub(rowBase, rowScale),
                rowScale
            )
        }
        require(inRange != 0, "MERKLE_INDEX");
    }

    /// @dev Checks that every scalar of `count` consecutive rows is canonical and stores the
    /// row digests at out, out + stride, ... The result is zero exactly when all scalars
    /// are below the modulus. The caller has checked that the rows lie inside the proof.
    function _hashRows(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 count,
        uint256 out,
        uint256 stride
    ) private pure returns (uint256 invalidFields) {
        assembly ("memory-safe") {
            // Kept out of line by its `leave`; see _openCanonicalThree.
            function hashRows(rowPointer, leafScalars_, out_, count_, stride_) -> invalid_ {
                if iszero(count_) { leave }
                // The rows are count_ * leafScalars_ consecutive BE-u32 scalars. Masking
                // each lane to 31 bits prevents carries into an adjacent lane; the bias
                // then carries into a lane's top bit exactly when its low 31 bits are at
                // least p. Lanes with the top bit set are also >= p.
                // Literal constants keep the loop state to three stack slots; 16 words per block.
                let total := mul(count_, leafScalars_)
                let at := rowPointer
                let acc := 0
                for { let blockEnd := add(at, shl(9, shr(7, total))) } lt(at, blockEnd) {
                    at := add(at, 512)
                } {
                    acc := or(
                        acc,
                        or(
                            or(
                                or(
                                    or(
                                        or(
                                            or(
                                                or(
                                                    or(
                                                        or(
                                                            or(
                                                                or(
                                                                    or(
                                                                        or(
                                                                            or(
                                                                                or(
                                                                                    or(
                                                                                        calldataload(at),
                                                                                        add(
                                                                                            and(
                                                                                                calldataload(at),
                                                                                                0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                                                            ),
                                                                                            0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                                                        )
                                                                                    ),
                                                                                    or(
                                                                                        calldataload(add(at, 32)),
                                                                                        add(
                                                                                            and(
                                                                                                calldataload(add(at, 32)),
                                                                                                0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                                                            ),
                                                                                            0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                                                        )
                                                                                    )
                                                                                ),
                                                                                or(
                                                                                    calldataload(add(at, 64)),
                                                                                    add(
                                                                                        and(
                                                                                            calldataload(add(at, 64)),
                                                                                            0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                                                        ),
                                                                                        0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                                                    )
                                                                                )
                                                                            ),
                                                                            or(
                                                                                calldataload(add(at, 96)),
                                                                                add(
                                                                                    and(
                                                                                        calldataload(add(at, 96)),
                                                                                        0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                                                    ),
                                                                                    0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                                                )
                                                                            )
                                                                        ),
                                                                        or(
                                                                            calldataload(add(at, 128)),
                                                                            add(
                                                                                and(
                                                                                    calldataload(add(at, 128)),
                                                                                    0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                                                ),
                                                                                0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                                            )
                                                                        )
                                                                    ),
                                                                    or(
                                                                        calldataload(add(at, 160)),
                                                                        add(
                                                                            and(
                                                                                calldataload(add(at, 160)),
                                                                                0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                                            ),
                                                                            0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                                        )
                                                                    )
                                                                ),
                                                                or(
                                                                    calldataload(add(at, 192)),
                                                                    add(
                                                                        and(
                                                                            calldataload(add(at, 192)),
                                                                            0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                                        ),
                                                                        0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                                    )
                                                                )
                                                            ),
                                                            or(
                                                                calldataload(add(at, 224)),
                                                                add(
                                                                    and(
                                                                        calldataload(add(at, 224)),
                                                                        0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                                    ),
                                                                    0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                                )
                                                            )
                                                        ),
                                                        or(
                                                            calldataload(add(at, 256)),
                                                            add(
                                                                and(
                                                                    calldataload(add(at, 256)),
                                                                    0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                                ),
                                                                0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                            )
                                                        )
                                                    ),
                                                    or(
                                                        calldataload(add(at, 288)),
                                                        add(
                                                            and(
                                                                calldataload(add(at, 288)),
                                                                0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                            ),
                                                            0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                        )
                                                    )
                                                ),
                                                or(
                                                    calldataload(add(at, 320)),
                                                    add(
                                                        and(
                                                            calldataload(add(at, 320)),
                                                            0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                        ),
                                                        0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                    )
                                                )
                                            ),
                                            or(
                                                calldataload(add(at, 352)),
                                                add(
                                                    and(
                                                        calldataload(add(at, 352)),
                                                        0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                    ),
                                                    0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                                )
                                            )
                                        ),
                                        or(
                                            calldataload(add(at, 384)),
                                            add(
                                                and(
                                                    calldataload(add(at, 384)),
                                                    0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                                ),
                                                0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                            )
                                        )
                                    ),
                                    or(
                                        calldataload(add(at, 416)),
                                        add(
                                            and(
                                                calldataload(add(at, 416)),
                                                0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                            ),
                                            0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                        )
                                    )
                                ),
                                or(
                                    calldataload(add(at, 448)),
                                    add(
                                        and(
                                            calldataload(add(at, 448)),
                                            0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                        ),
                                        0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                    )
                                )
                            ),
                            or(
                                calldataload(add(at, 480)),
                                add(
                                    and(
                                        calldataload(add(at, 480)),
                                        0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                    ),
                                    0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                                )
                            )
                        )
                    )
                }
                for { let wordsEnd := add(at, shl(5, and(shr(3, total), 15))) } lt(at, wordsEnd) {
                    at := add(at, 32)
                } {
                    let word := calldataload(at)
                    acc := or(
                        acc,
                        or(
                            word,
                            add(
                                and(
                                    word,
                                    0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                ),
                                0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                            )
                        )
                    )
                }
                {
                    // The remaining (total mod 8) scalars; zero lanes are canonical.
                    let word := and(calldataload(at), not(shr(shl(5, and(total, 7)), not(0))))
                    acc := or(
                        acc,
                        or(
                            word,
                            add(
                                and(
                                    word,
                                    0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                                ),
                                0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                            )
                        )
                    )
                }
                invalid_ := and(
                    acc,
                    0x8000000080000000800000008000000080000000800000008000000080000000
                )

                let rowBytes := shl(2, leafScalars_)
                let length := add(rowBytes, 1)
                let buffer := mload(0x40)
                let dataStart := add(buffer, 1)
                mstore8(buffer, 0)
                for { let end := add(out_, mul(count_, stride_)) } lt(out_, end) {
                    out_ := add(out_, stride_)
                } {
                    calldatacopy(dataStart, rowPointer, rowBytes)
                    mstore(out_, and(keccak256(buffer, length), not(0xffff)))
                    rowPointer := add(rowPointer, rowBytes)
                }
            }
            invalidFields := hashRows(add(proof.offset, offset), leafScalars, out, count, stride)
        }
    }

    /// @dev `frontier` holds `unique` entries of 64 bytes whose node numbers are set.
    function _openCanonicalBatch(
        bytes calldata proof,
        uint256 offset,
        uint256 leafScalars,
        uint256 height,
        uint256 frontier,
        uint256 unique,
        bytes32 expectedRoot
    ) private pure returns (uint256 nextOffset) {
        uint256 rowBytes = leafScalars * 4;
        nextOffset = offset + unique * rowBytes;
        require(nextOffset <= proof.length, "MERKLE_END");
        require(
            _hashRows(proof, offset, leafScalars, unique, frontier + 32, 64) == 0, "LEAF_SCALAR"
        );
        // In-place reduction writes only entries already consumed. A paired
        // sibling is read before its parent overwrites an earlier frontier slot.
        uint256 live;
        uint256 node;
        bytes32 root;
        assembly ("memory-safe") {
            // Kept out of line by its `leave`; see _openCanonicalThree.
            function walk(first, end, cursor, levels, hS) -> lastEnd, lastCursor {
                let hL := add(hS, 1)
                let hR := add(hS, 33)
                lastEnd := end
                lastCursor := cursor
                if iszero(levels) { leave }
                for { } levels { levels := sub(levels, 1) } {
                    mstore(lastEnd, not(0))
                    let write := first
                    for { let read := first } lt(read, lastEnd) { write := add(write, 64) } {
                        let node_ := mload(read)
                        mstore(write, shr(1, node_))
                        if and(node_, 1) {
                            mstore(hR, mload(add(read, 32)))
                            calldatacopy(hL, lastCursor, 30)
                            lastCursor := add(lastCursor, 30)
                            read := add(read, 64)
                            mstore(add(write, 32), and(keccak256(hS, 65), not(0xffff)))
                            continue
                        }
                        mstore(hL, mload(add(read, 32)))
                        switch sub(mload(add(read, 64)), add(node_, 1))
                        case 0 {
                            mstore(hR, mload(add(read, 96)))
                            read := add(read, 128)
                        }
                        default {
                            calldatacopy(hR, lastCursor, 30)
                            lastCursor := add(lastCursor, 30)
                            read := add(read, 64)
                        }
                        mstore(add(write, 32), and(keccak256(hS, 65), not(0xffff)))
                    }
                    lastEnd := write
                }
            }
            // Node hashes use 65 bytes of unallocated memory 32 bytes above the free pointer;
            // the word at the free pointer may receive the first level's sentinel.
            let buffer := add(mload(0x40), 32)
            mstore(buffer, 1)
            mstore(add(buffer, 32), 0)
            mstore(add(buffer, 64), 0)
            let end, cursor :=
                walk(
                    frontier,
                    add(frontier, shl(6, unique)),
                    add(proof.offset, nextOffset),
                    height,
                    add(buffer, 31)
                )
            nextOffset := sub(cursor, proof.offset)
            live := shr(6, sub(end, frontier))
            node := mload(frontier)
            root := mload(add(frontier, 32))
        }
        // The frontier geometry determines the sibling count. Reads beyond
        // this calldata slice cannot be accepted, including at the final node.
        require(nextOffset <= proof.length, "MERKLE_END");
        require(live == 1 && node == 0 && root == expectedRoot, "MERKLE_ROOT");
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
