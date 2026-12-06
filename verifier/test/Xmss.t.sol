// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { Test, console2 } from "forge-std/Test.sol";
import { Xmss } from "../src/zerc20/Xmss.sol";

/// Signs what `Xmss.recover` checks: the signer of the tests. It makes the whole tree anew at
/// every call.
library XmssSigner {
    /// The tree's seed with the leaf: the one-time key's own.
    function seedOf(bytes32 secret, uint256 leaf) internal pure returns (uint256) {
        uint256 seed = uint256(keccak256(abi.encode("seed", secret))) & ~(type(uint256).max >> 104);
        return seed | (leaf << 144);
    }

    function start(bytes32 secret, uint256 leaf, uint256 i) private pure returns (uint256) {
        return uint256(keccak256(abi.encode("chain", secret, leaf, i))) >> 128;
    }

    function walk(uint256 seed, uint256 i, uint256 from, uint256 to, uint256 x)
        private
        pure
        returns (uint256)
    {
        for (uint256 j = from; j < to; ++j) {
            x = uint256(keccak256(abi.encodePacked(seed | (i << 136) | (j << 128) | x))) >> 128;
        }
        return x;
    }

    /// The one-time key at `leaf`.
    function leafOf(bytes32 secret, uint256 leaf, uint256 bits, uint256 chains)
        private
        pure
        returns (uint256)
    {
        uint256 seed = seedOf(secret, leaf);
        bytes memory ends = abi.encodePacked(seed);
        for (uint256 i; i < chains; ++i) {
            ends = bytes.concat(
                ends, bytes16(uint128(walk(seed, i, 0, (1 << bits) - 1, start(secret, leaf, i))))
            );
        }
        return uint256(keccak256(ends)) >> 128;
    }

    /// The key, and the siblings on the way up from `leaf`.
    function tree(bytes32 secret, uint256 bits, uint256 chains, uint256 height, uint256 leaf)
        private
        pure
        returns (bytes32 key, bytes memory path)
    {
        uint256[] memory nodes = new uint256[](1 << height);
        for (uint256 i; i < nodes.length; ++i) {
            nodes[i] = leafOf(secret, i, bits, chains);
        }
        uint256 seed = seedOf(secret, 0);
        for (uint256 level; level < height; ++level) {
            path = bytes.concat(path, bytes16(uint128(nodes[(leaf >> level) ^ 1])));
            for (uint256 i; i < nodes.length >> (level + 1); ++i) {
                bytes32 tweak = bytes32(seed | (level << 144) | (i << 128) | nodes[2 * i]);
                bytes16 right = bytes16(uint128(nodes[2 * i + 1]));
                nodes[i] = uint256(keccak256(abi.encodePacked(tweak, right))) >> 128;
            }
        }
        key = keccak256(abi.encodePacked(bytes13(bytes32(seed)), bytes16(uint128(nodes[0]))));
    }

    function key(bytes32 secret, uint256 bits, uint256 chains, uint256 height)
        internal
        pure
        returns (bytes32 root)
    {
        (root,) = tree(secret, bits, chains, height, 0);
    }

    /// Signs with the one-time key at `leaf`.
    function sign(
        bytes32 secret,
        bytes32 message,
        uint256 bits,
        uint256 chains,
        uint256 target,
        uint256 height,
        uint256 leaf
    ) internal pure returns (bytes memory signature) {
        uint256 seed = seedOf(secret, leaf);
        uint256 head = seed;
        uint256 digits;
        // the nonce whose digits sum to the target
        assembly ("memory-safe") {
            mstore(0x20, message)
            for { let sum := 0 } iszero(eq(sum, target)) { } {
                head := add(head, 1)
                mstore(0x00, head)
                digits := keccak256(0x00, 0x40)
                sum := 0
                for { let i := 0 } lt(i, chains) { i := add(i, 1) } {
                    sum := add(sum, shr(sub(256, bits), shl(mul(i, bits), digits)))
                }
            }
        }
        signature = abi.encodePacked(head);
        for (uint256 i; i < chains; ++i) {
            uint256 digit = (digits << (i * bits)) >> (256 - bits);
            signature = bytes.concat(
                signature, bytes16(uint128(walk(seed, i, 0, digit, start(secret, leaf, i))))
            );
        }
        // a leaf the tree does not have is on the way of one it has: for the tests of that
        (, bytes memory path) = tree(secret, bits, chains, height, leaf & ((1 << height) - 1));
        signature = bytes.concat(signature, path);
    }
}

contract XmssHarness {
    function recover(
        bytes32 message,
        bytes calldata signature,
        uint256 bits,
        uint256 chains,
        uint256 target,
        uint256 height
    ) external view returns (bytes32 key, uint256 gas) {
        gas = gasleft();
        key = Xmss.recover(message, signature, bits, chains, target, height);
        gas -= gasleft();
    }
}

contract XmssTest is Test {
    XmssHarness private harness = new XmssHarness();
    bytes32 private constant SECRET = keccak256("secret");
    bytes32 private constant MESSAGE = keccak256("message");

    function calldataGas(bytes memory data) private pure returns (uint256 gas) {
        for (uint256 k; k < data.length; ++k) {
            gas += data[k] == 0 ? 4 : 16;
        }
    }

    function measure(uint256 bits, uint256 target, uint256 height) private view {
        uint256 chains = (128 + bits - 1) / bits;
        bytes memory signature =
            XmssSigner.sign(SECRET, MESSAGE, bits, chains, target, height, (1 << height) - 1);
        (bytes32 key, uint256 gas) =
            harness.recover(MESSAGE, signature, bits, chains, target, height);
        assertEq(key, XmssSigner.key(SECRET, bits, chains, height));
        uint256 data = calldataGas(signature);
        console2.log(
            string.concat(
                "bits ",
                vm.toString(bits),
                " chains ",
                vm.toString(chains),
                " target ",
                vm.toString(target),
                " height ",
                vm.toString(height),
                " bytes ",
                vm.toString(signature.length),
                " calldata ",
                vm.toString(data),
                " execution ",
                vm.toString(gas),
                " total ",
                vm.toString(data + gas)
            )
        );
    }

    /// What a signature of a one-time key (a tree of height 0) costs to check per width of a
    /// digit, at the highest target a signer reaches in 2^12 tries of a nonce on average, and
    /// in 2^16 (the mean sum is far lower).
    function testCostsNarrow() external view {
        measure(2, 124, 0);
        measure(2, 131, 0);
        measure(3, 196, 0);
        measure(3, 207, 0);
    }

    function testCostsWide() external view {
        measure(4, 314, 0);
        measure(4, 335, 0);
        measure(5, 528, 0);
    }

    /// What the tree adds, at the width the contract uses.
    function testCostsOfHeights() external view {
        measure(3, 207, 2);
        measure(3, 207, 4);
        measure(3, 207, 6);
    }

    function testRejects() external {
        (uint256 bits, uint256 chains, uint256 target, uint256 height) = (4, 32, 314, 2);
        bytes32 key = XmssSigner.key(SECRET, bits, chains, height);
        bytes memory signature;
        // every one-time key of the tree signs for the one key
        for (uint256 leaf; leaf < 4; ++leaf) {
            bytes32 message = keccak256(abi.encode(leaf));
            signature = XmssSigner.sign(SECRET, message, bits, chains, target, height, leaf);
            (bytes32 signer,) = harness.recover(message, signature, bits, chains, target, height);
            assertEq(signer, key);
        }
        signature = XmssSigner.sign(SECRET, MESSAGE, bits, chains, target, height, 1);

        // another message: its digits sum to something else, or the chains end elsewhere
        try harness.recover(keccak256("other"), signature, bits, chains, target, height) returns (
            bytes32 other, uint256
        ) {
            assertTrue(other != key);
        } catch { }
        vm.expectRevert(Xmss.BadSignature.selector);
        harness.recover(MESSAGE, signature, bits, chains, target + 1, height);
        vm.expectRevert(Xmss.BadSignature.selector);
        harness.recover(MESSAGE, bytes.concat(signature, hex"00"), bits, chains, target, height);
        // a place the tree does not have: one-time key 5 of 4, on the way of key 1
        bytes memory outside = XmssSigner.sign(SECRET, MESSAGE, bits, chains, target, height, 5);
        vm.expectRevert(Xmss.BadSignature.selector);
        harness.recover(MESSAGE, outside, bits, chains, target, height);
        bytes32 recovered;
        signature[40] ^= 0x01; // a chain's value
        (recovered,) = harness.recover(MESSAGE, signature, bits, chains, target, height);
        assertTrue(recovered != key);
        signature[40] ^= 0x01;
        signature[signature.length - 1] ^= 0x01; // a sibling
        (recovered,) = harness.recover(MESSAGE, signature, bits, chains, target, height);
        assertTrue(recovered != key);
    }
}
