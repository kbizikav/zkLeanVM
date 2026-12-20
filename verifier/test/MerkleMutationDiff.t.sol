// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { Test } from "forge-std/Test.sol";
import { LeanVmMerkle as New } from "../src/leanvm/LeanVmMerkle.sol";
import { LeanVmMerkle as Ref } from "./ref/src/leanvm/LeanVmMerkle.sol";

/// Differential fuzzing of the batch Merkle openings against test/ref on the fixture
/// shapes (3-tree: 25 or 42 queries, 32 scalars; fold openings: 15/12/10 and 18/13/10
/// queries, 80 scalars) and on small trees, with mutated proofs, indices and roots.
/// Each case compares success flag and the complete return or revert data.
contract MerkleMutationDiffTest is Test {
    uint256 constant P = 2_130_706_433;
    bytes32 constant MASK = bytes32(type(uint256).max << 16);

    // ---- entry points -------------------------------------------------------------

    function newOpen(
        bytes calldata proof,
        uint256 offset,
        uint256 scalars,
        uint256 height,
        uint256[] memory indices,
        bytes32 root
    ) external pure returns (uint256[] memory, uint256) {
        return New.openBatch(proof, offset, scalars, height, indices, root);
    }

    function refOpen(
        bytes calldata proof,
        uint256 offset,
        uint256 scalars,
        uint256 height,
        uint256[] memory indices,
        bytes32 root
    ) external pure returns (uint256[] memory, uint256) {
        return Ref.openBatch(proof, offset, scalars, height, indices, root);
    }

    function newOpen2(
        bytes calldata proof,
        uint256[3] memory shape,
        uint256[] memory indices,
        bytes32[2] memory roots
    ) external pure returns (uint256[] memory, uint256, uint256) {
        return New.openTwoBatches(proof, shape[0], shape[1], shape[2], indices, roots[0], roots[1]);
    }

    function refOpen2(
        bytes calldata proof,
        uint256[3] memory shape,
        uint256[] memory indices,
        bytes32[2] memory roots
    ) external pure returns (uint256[] memory rows, uint256 secondaryOffset, uint256 nextOffset) {
        // Literal offset, as for refOpen3; the slice reads the same absolute bytes.
        (rows, secondaryOffset, nextOffset) = Ref.openTwoBatches(
            proof[shape[0]:], 0, shape[1], shape[2], indices, roots[0], roots[1]
        );
        secondaryOffset += shape[0];
        nextOffset += shape[0];
    }

    function newOpen3(
        bytes calldata proof,
        uint256 offset,
        uint256 scalars,
        uint256 height,
        uint256[] memory indices,
        bytes32[3] memory roots
    ) external pure returns (uint256[] memory, uint256, uint256) {
        return New.openThreeBatches(proof, offset, scalars, height, indices, roots);
    }

    function refOpen3(
        bytes calldata proof,
        uint256 offset,
        uint256 scalars,
        uint256 height,
        uint256[] memory indices,
        bytes32[3] memory roots
    ) external pure returns (uint256[] memory, uint256, uint256) {
        // The reference only compiles here with a literal offset (stack too deep under the
        // deploy profile). A calldata slice reads the same absolute bytes with the same bound.
        (uint256[] memory rows, uint256 batchBytes, uint256 end) =
            Ref.openThreeBatches(proof[offset:], 0, scalars, height, indices, roots);
        return (rows, batchBytes, end + offset);
    }

    // ---- proof construction (sparse: random siblings, root computed upwards) -------

    function rnd(uint256 seed, uint256 tag, uint256 i) private pure returns (uint256) {
        return uint256(keccak256(abi.encode(seed, tag, i)));
    }

    /// Rows at the sorted unique indices, then the missing siblings bottom-up, left to right.
    function build(uint256 seed, uint256 height, uint256 scalars, uint256[] memory sorted)
        private
        pure
        returns (bytes memory out, bytes32 root)
    {
        uint256 unique = sorted.length;
        uint256[] memory live = new uint256[](unique);
        bytes32[] memory digest = new bytes32[](unique);
        bytes memory rows;
        for (uint256 i; i < unique; ++i) {
            bytes memory row;
            for (uint256 j; j < scalars; ++j) {
                row = bytes.concat(row, bytes4(uint32(rnd(seed, sorted[i], j) % P)));
            }
            rows = bytes.concat(rows, row);
            live[i] = sorted[i];
            digest[i] = keccak256(bytes.concat(bytes1(0), row)) & MASK;
        }
        bytes memory siblings = new bytes(30 * unique * (height + 1));
        uint256 used;
        for (uint256 h; h < height; ++h) {
            uint256 written;
            for (uint256 r; r < unique;) {
                uint256 node = live[r];
                bytes32 d;
                if (node & 1 == 0 && r + 1 < unique && live[r + 1] == node + 1) {
                    d = keccak256(bytes.concat(bytes1(0x01), digest[r], digest[r + 1])) & MASK;
                    r += 2;
                } else {
                    bytes32 sibling = bytes32(rnd(seed, 1000 + h, node)) & MASK;
                    assembly ("memory-safe") { mstore(add(add(siblings, 32), used), sibling) }
                    used += 30;
                    d = node & 1 == 0
                        ? keccak256(bytes.concat(bytes1(0x01), digest[r], sibling)) & MASK
                        : keccak256(bytes.concat(bytes1(0x01), sibling, digest[r])) & MASK;
                    ++r;
                }
                live[written] = node >> 1;
                digest[written++] = d;
            }
            unique = written;
        }
        assembly ("memory-safe") { mstore(siblings, used) }
        out = bytes.concat(rows, siblings);
        root = digest[0];
    }

    /// Queries in Fiat-Shamir order (unsorted), with forced duplicates and adjacent pairs.
    function queries(uint256 seed, uint256 height, uint256 count)
        private
        pure
        returns (uint256[] memory indices, uint256[] memory sorted)
    {
        indices = new uint256[](count);
        uint256 span = 1 << height;
        for (uint256 i; i < count; ++i) {
            uint256 r = rnd(seed, 7, i);
            if (i != 0 && r % 7 == 0) indices[i] = indices[(r >> 8) % i];
            else if (i != 0 && r % 7 == 1) indices[i] = indices[(r >> 8) % i] ^ 1;
            else if (i != 0 && r % 11 == 2) indices[i] = (indices[(r >> 8) % i] + 2) % span;
            else indices[i] = (r >> 16) % span;
            if (height == 0) indices[i] = 0;
        }
        sorted = sortUnique(indices);
    }

    function sortUnique(uint256[] memory indices) private pure returns (uint256[] memory sorted) {
        sorted = new uint256[](indices.length);
        uint256 unique;
        for (uint256 i; i < indices.length; ++i) {
            uint256 value = indices[i];
            uint256 j = unique;
            while (j != 0 && sorted[j - 1] > value) --j;
            if (j != 0 && sorted[j - 1] == value) continue;
            for (uint256 k = unique++; k > j; --k) sorted[k] = sorted[k - 1];
            sorted[j] = value;
        }
        assembly ("memory-safe") { mstore(sorted, unique) }
    }

    // ---- mutations -----------------------------------------------------------------

    struct Case {
        bytes proof;
        uint256 offset;
        uint256 scalars;
        uint256 height;
        uint256[] indices;
        bytes32[3] roots;
        uint256 rowBytesTotal; // rows of one tree (first batch)
    }

    function mutate(Case memory c, uint256 seed, uint256 trees, uint256 batchLength)
        private
        pure
        returns (uint256 kind)
    {
        kind = seed % 16;
        uint256 r = seed >> 8;
        uint256 rowsEnd = c.offset + c.rowBytesTotal;
        uint256 end = c.offset + batchLength;
        if (kind == 1) {
            // corrupt a sibling byte (first batch)
            if (end > rowsEnd) {
                c.proof[rowsEnd + r % (end - rowsEnd)] ^= bytes1(uint8(1 + (r >> 64) % 255));
            }
        } else if (kind == 2) {
            // corrupt a leaf byte
            c.proof[c.offset + r % c.rowBytesTotal] ^= bytes1(uint8(1 + (r >> 64) % 255));
        } else if (kind == 3) {
            // non-canonical leaf scalar in some tree
            uint256 tree = (r >> 100) % trees;
            uint256 pos = c.offset + tree * batchLength + 4 * ((r >> 32) % (c.rowBytesTotal / 4));
            uint32[6] memory bad = [
                uint32(P),
                uint32(P + 1),
                type(uint32).max,
                uint32(1 << 31),
                uint32(P + (r >> 200) % (type(uint32).max - P)),
                uint32(0xff000000)
            ];
            bytes4 v = bytes4(bad[(r >> 16) % 6]);
            for (uint256 k; k < 4; ++k) c.proof[pos + k] = v[k];
        } else if (kind == 4) {
            // wrong index (in range)
            uint256 i = r % c.indices.length;
            uint256 span = 1 << c.height;
            c.indices[i] = span == 1 ? 1 : (c.indices[i] + 1 + (r >> 64) % (span - 1)) % span;
        } else if (kind == 5) {
            // index out of range
            c.indices[r % c.indices.length] = (1 << c.height) + (r >> 64) % 3;
        } else if (kind == 6) {
            // replace an index with a duplicate of another (changes the opened set)
            uint256 i = r % c.indices.length;
            c.indices[i] = c.indices[(r >> 64) % c.indices.length];
        } else if (kind == 7) {
            // too few bytes: truncate the proof inside the last batch
            uint256 cut = 1 + r % 61;
            // keep the prefix: the reference wrappers slice proof[offset:]
            if (cut > c.proof.length - c.offset) cut = c.proof.length - c.offset;
            bytes memory p = c.proof;
            assembly ("memory-safe") { mstore(p, sub(mload(p), cut)) }
        } else if (kind == 8) {
            // too many bytes: trailing data after the last batch
            c.proof = bytes.concat(c.proof, abi.encode(r), new bytes(r % 40));
        } else if (kind == 9) {
            // drop one 30-byte sibling from the first batch (later data shifts)
            if (end >= rowsEnd + 30) {
                uint256 pos = rowsEnd + 30 * ((r % (end - rowsEnd)) / 30);
                bytes memory p = c.proof;
                bytes memory q = new bytes(p.length - 30);
                for (uint256 k; k < pos; ++k) q[k] = p[k];
                for (uint256 k = pos; k < q.length; ++k) q[k] = p[k + 30];
                c.proof = q;
            }
        } else if (kind == 10) {
            // insert one extra 30-byte sibling into the first batch
            uint256 pos = rowsEnd + 30 * ((r % (end - rowsEnd + 30)) / 30);
            bytes memory p = c.proof;
            bytes memory q = new bytes(p.length + 30);
            for (uint256 k; k < pos; ++k) q[k] = p[k];
            for (uint256 k = pos; k < p.length; ++k) q[k + 30] = p[k];
            for (uint256 k; k < 30; ++k) q[pos + k] = bytes1(uint8(rnd(r, 3, k)));
            c.proof = q;
        } else if (kind == 11) {
            // root with nonzero truncated bytes, or a different root
            uint256 tree = (r >> 70) % trees;
            c.roots[tree] = r & 1 == 0
                ? c.roots[tree] | bytes32(uint256(1 + (r >> 8) % 0xffff))
                : bytes32(uint256(c.roots[tree]) ^ (1 << (16 + (r >> 8) % 240)));
        } else if (kind == 12) {
            // swap two indices (pure reordering: must still accept identically)
            uint256 i = r % c.indices.length;
            uint256 j = (r >> 64) % c.indices.length;
            (c.indices[i], c.indices[j]) = (c.indices[j], c.indices[i]);
        } else if (kind == 13) {
            // swap two adjacent sibling digests of the first batch
            if (end >= rowsEnd + 60) {
                uint256 pos = rowsEnd + 30 * ((r % (end - rowsEnd - 30)) / 30);
                for (uint256 k; k < 30; ++k) {
                    (c.proof[pos + k], c.proof[pos + 30 + k]) =
                    (c.proof[pos + 30 + k], c.proof[pos + k]);
                }
            }
        } else if (kind == 14) {
            // wrong height
            c.height = r & 1 == 0 ? c.height + 1 : (c.height == 0 ? 31 : c.height - 1);
        }
        // kind 0, 15: unmodified
    }

    // ---- comparison ----------------------------------------------------------------

    function same(bytes memory a, bytes memory b, bool compareRevertData) private view {
        (bool okA, bytes memory retA) = address(this).staticcall(a);
        (bool okB, bytes memory retB) = address(this).staticcall(b);
        require(okA == okB, okA ? "new accepts, ref rejects" : "new rejects, ref accepts");
        if (okA || compareRevertData) {
            require(
                keccak256(retA) == keccak256(retB),
                okA ? "return data differ" : "revert data differ"
            );
        }
    }

    function check(Case memory c, uint256 trees) private view returns (bool accepted) {
        bytes memory a;
        bytes memory b;
        if (trees == 1) {
            a = abi.encodeCall(
                this.newOpen, (c.proof, c.offset, c.scalars, c.height, c.indices, c.roots[0])
            );
            b = abi.encodeCall(
                this.refOpen, (c.proof, c.offset, c.scalars, c.height, c.indices, c.roots[0])
            );
        } else if (trees == 2) {
            a = abi.encodeCall(
                this.newOpen2,
                (c.proof, [c.offset, c.scalars, c.height], c.indices, [c.roots[0], c.roots[1]])
            );
            b = abi.encodeCall(
                this.refOpen2,
                (c.proof, [c.offset, c.scalars, c.height], c.indices, [c.roots[0], c.roots[1]])
            );
        } else {
            a = abi.encodeCall(
                this.newOpen3, (c.proof, c.offset, c.scalars, c.height, c.indices, c.roots)
            );
            b = abi.encodeCall(
                this.refOpen3, (c.proof, c.offset, c.scalars, c.height, c.indices, c.roots)
            );
        }
        same(a, b, true);
        (accepted,) = address(this).staticcall(a);
    }

    function run(uint256 seed, uint256 trees, uint256 height, uint256 scalars, uint256 count)
        private
        view
    {
        (uint256[] memory indices, uint256[] memory sorted) = queries(seed, height, count);
        Case memory c;
        c.offset = rnd(seed, 5, 0) % 3 == 0 ? 0 : rnd(seed, 5, 1) % 70;
        c.proof = new bytes(c.offset);
        for (uint256 k; k < c.offset; ++k) c.proof[k] = bytes1(uint8(rnd(seed, 6, k)));
        c.scalars = scalars;
        c.height = height;
        c.indices = indices;
        c.rowBytesTotal = sorted.length * scalars * 4;
        uint256 batchLength;
        for (uint256 tree; tree < trees; ++tree) {
            (bytes memory batch, bytes32 root) = build(rnd(seed, 9, tree), height, scalars, sorted);
            c.proof = bytes.concat(c.proof, batch);
            c.roots[tree] = root;
            batchLength = batch.length;
        }
        // The valid proof must be accepted by both.
        Case memory valid = c;
        uint256[] memory validIndices = new uint256[](indices.length);
        for (uint256 i; i < indices.length; ++i) validIndices[i] = indices[i];
        bytes memory validProof = bytes.concat(c.proof);
        require(check(c, trees), "valid proof rejected");
        valid.indices = validIndices;
        valid.proof = validProof;
        // Several independent mutations of the same valid case.
        for (uint256 m; m < 4; ++m) {
            Case memory d;
            d.offset = valid.offset;
            d.scalars = valid.scalars;
            d.height = valid.height;
            d.rowBytesTotal = valid.rowBytesTotal;
            d.proof = bytes.concat(validProof);
            d.indices = new uint256[](validIndices.length);
            for (uint256 i; i < validIndices.length; ++i) d.indices[i] = validIndices[i];
            d.roots = [valid.roots[0], valid.roots[1], valid.roots[2]];
            uint256 kind = mutate(d, rnd(seed, 77, m), trees, batchLength);
            bool ok = check(d, trees);
            if (kind == 0 || kind == 8 || kind == 12 || kind == 15) {
                require(ok, "benign mutation rejected");
            }
        }
    }

    /// Fixture shapes: leanvm (3-tree 24/32/25; fold 24/80/15, 23/80/12, 22/80/10) and
    /// xmss (3-tree 21/32/42; fold 21/80/18, 20/80/13, 19/80/10); two-root shapes too.
    function testFuzzFixtureShapes(uint256 seed) external view {
        uint256 s = seed % 10;
        if (s == 0) run(seed, 3, 24, 32, 25);
        else if (s == 1) run(seed, 3, 21, 32, 42);
        else if (s == 2) run(seed, 1, 24, 80, 15);
        else if (s == 3) run(seed, 1, 23, 80, 12);
        else if (s == 4) run(seed, 1, 22, 80, 10);
        else if (s == 5) run(seed, 1, 21, 80, 18);
        else if (s == 6) run(seed, 1, 20, 80, 13);
        else if (s == 7) run(seed, 1, 19, 80, 10);
        else if (s == 8) run(seed, 2, 22, 16, 12);
        else run(seed, 2, 19, 16, 18);
    }

    /// Small trees: dense duplicates and paired siblings, every scalar-count residue mod 8.
    function testFuzzSmallTrees(uint256 seed) external view {
        uint256 height = seed % 8;
        uint256 scalars = [uint256(1), 2, 3, 5, 7, 8, 9, 15, 16, 17, 32, 37, 80][(seed >> 8) % 13];
        uint256 count = 1 + (seed >> 16) % 45;
        run(seed, 1 + (seed >> 32) % 3, height, scalars, count);
    }

    /// Non-canonical scalar in every lane position of a row (tail lanes included).
    function testNonCanonicalEveryLane() external view {
        for (uint256 scalars = 1; scalars <= 17; ++scalars) {
            uint256[] memory indices = new uint256[](3);
            indices[0] = 5;
            indices[1] = 2;
            indices[2] = 5;
            uint256[] memory sorted = sortUnique(indices);
            (bytes memory proof, bytes32 root) = build(scalars, 3, scalars, sorted);
            for (uint256 lane; lane < scalars * sorted.length; ++lane) {
                for (uint256 v; v < 3; ++v) {
                    Case memory c;
                    c.proof = bytes.concat(proof);
                    c.scalars = scalars;
                    c.height = 3;
                    c.indices = indices;
                    c.roots[0] = root;
                    bytes4 bad = bytes4([uint32(P), uint32(P - 1), uint32(0x80000000)][v]);
                    for (uint256 k; k < 4; ++k) c.proof[4 * lane + k] = bad[k];
                    bool ok = check(c, 1);
                    if (v != 1) require(!ok, "non-canonical accepted");
                }
            }
        }
    }

    function testEmptyAndHugeQuerySets() external view {
        Case memory c;
        c.proof = new bytes(64);
        c.scalars = 1;
        c.height = 2;
        c.indices = new uint256[](0);
        check(c, 1);
        check(c, 2);
        check(c, 3);
        c.indices = new uint256[](1);
        c.height = 31;
        check(c, 1);
        check(c, 3);
        c.height = 30;
        check(c, 1);
        check(c, 2);
        check(c, 3);
    }
}
