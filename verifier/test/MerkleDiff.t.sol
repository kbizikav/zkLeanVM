// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { Test } from "forge-std/Test.sol";
import { LeanVmMerkle as New } from "../src/leanvm/LeanVmMerkle.sol";
import { LeanVmMerkle as Ref } from "./ref/src/leanvm/LeanVmMerkle.sol";

/// Differential checks against the pristine upstream copy in test/ref, on small trees so
/// that duplicate queries and paired siblings occur.
contract MerkleDiffTest is Test {
    uint256 constant P = 2_130_706_433;
    bytes32 constant MASK = bytes32(type(uint256).max << 16);

    function newOpen(
        bytes calldata proof,
        uint256 scalars,
        uint256 height,
        uint256[] memory indices,
        bytes32 root
    ) external pure returns (uint256[] memory, uint256) {
        return New.openBatch(proof, 0, scalars, height, indices, root);
    }

    function refOpen(
        bytes calldata proof,
        uint256 scalars,
        uint256 height,
        uint256[] memory indices,
        bytes32 root
    ) external pure returns (uint256[] memory, uint256) {
        return Ref.openBatch(proof, 0, scalars, height, indices, root);
    }

    function newOpen3(
        bytes calldata proof,
        uint256 scalars,
        uint256 height,
        uint256[] memory indices,
        bytes32[3] memory roots
    ) external pure returns (uint256[] memory, uint256, uint256) {
        return New.openThreeBatches(proof, 0, scalars, height, indices, roots);
    }

    function refOpen3(
        bytes calldata proof,
        uint256 scalars,
        uint256 height,
        uint256[] memory indices,
        bytes32[3] memory roots
    ) external pure returns (uint256[] memory, uint256, uint256) {
        return Ref.openThreeBatches(proof, 0, scalars, height, indices, roots);
    }

    function row(uint256 seed, uint256 index, uint256 scalars)
        private
        pure
        returns (bytes memory out)
    {
        for (uint256 i; i < scalars; ++i) {
            out = bytes.concat(
                out, bytes4(uint32(uint256(keccak256(abi.encode(seed, index, i))) % P))
            );
        }
    }

    /// One tree's batch: rows at the sorted unique indices, then the missing siblings bottom-up.
    function batch(
        uint256 seed,
        uint256 height,
        uint256 scalars,
        uint256[] memory sorted,
        uint256 unique
    ) private pure returns (bytes memory out, bytes32 root) {
        bytes32[] memory level = new bytes32[](1 << height);
        for (uint256 i; i < level.length; ++i) {
            level[i] = keccak256(bytes.concat(bytes1(0), row(seed, i, scalars))) & MASK;
        }
        uint256[] memory live = new uint256[](unique);
        for (uint256 i; i < unique; ++i) {
            live[i] = sorted[i];
            out = bytes.concat(out, row(seed, sorted[i], scalars));
        }
        for (uint256 h; h < height; ++h) {
            uint256 written;
            for (uint256 r; r < unique;) {
                uint256 node = live[r];
                if (node & 1 == 0 && r + 1 < unique && live[r + 1] == node + 1) {
                    r += 2;
                } else {
                    out = bytes.concat(out, bytes30(level[node ^ 1]));
                    ++r;
                }
                live[written++] = node >> 1;
            }
            unique = written;
            bytes32[] memory next = new bytes32[](level.length / 2);
            for (uint256 i; i < next.length; ++i) {
                next[i] =
                    keccak256(bytes.concat(bytes1(0x01), level[2 * i], level[2 * i + 1])) & MASK;
            }
            level = next;
        }
        root = level[0];
    }

    function testFuzzOpeningsMatchReference(uint256 seed) external {
        uint256 height = seed % 7;
        uint256 scalars = [uint256(1), 8, 16, 37, 80][(seed >> 8) % 5];
        uint256[] memory indices = new uint256[](1 + (seed >> 16) % 12);
        uint256[] memory sorted = new uint256[](indices.length);
        uint256 unique;
        for (uint256 i; i < indices.length; ++i) {
            uint256 value = uint256(keccak256(abi.encode(seed, "q", i))) % (1 << height);
            indices[i] = value;
            uint256 j = unique;
            while (j != 0 && sorted[j - 1] > value) --j;
            if (j != 0 && sorted[j - 1] == value) continue;
            for (uint256 k = unique++; k > j; --k) sorted[k] = sorted[k - 1];
            sorted[j] = value;
        }

        bytes memory three;
        bytes32[3] memory roots;
        for (uint256 tree; tree < 3; ++tree) {
            (bytes memory proof, bytes32 root) =
                batch(uint256(keccak256(abi.encode(seed, tree))), height, scalars, sorted, unique);
            three = bytes.concat(three, proof);
            roots[tree] = root;
            if (tree != 0) continue;
            (uint256[] memory offsets, uint256 next) =
                this.newOpen(proof, scalars, height, indices, root);
            (uint256[] memory refOffsets, uint256 refNext) =
                this.refOpen(proof, scalars, height, indices, root);
            assertEq(offsets, refOffsets);
            assertEq(next, refNext);
            assertEq(next, proof.length);
            proof[(seed >> 32) % proof.length] ^= 0x01;
            vm.expectRevert();
            this.newOpen(proof, scalars, height, indices, root);
        }
        (uint256[] memory rows, uint256 batchBytes, uint256 end) =
            this.newOpen3(three, scalars, height, indices, roots);
        (uint256[] memory refRows, uint256 refBatchBytes, uint256 refEnd) =
            this.refOpen3(three, scalars, height, indices, roots);
        assertEq(rows, refRows);
        assertEq(batchBytes, refBatchBytes);
        assertEq(end, refEnd);
        assertEq(end, three.length);
        three[(seed >> 32) % three.length] ^= 0x80;
        vm.expectRevert();
        this.newOpen3(three, scalars, height, indices, roots);
    }

    function testRejectsIndexOutsideTree() external {
        uint256[] memory indices = new uint256[](1);
        indices[0] = 4;
        vm.expectRevert();
        this.newOpen(new bytes(200), 1, 2, indices, bytes32(0));
    }
}
