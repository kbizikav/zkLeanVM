// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { Test, console2 } from "forge-std/Test.sol";
import { Wots } from "../src/zerc20/Wots.sol";

/// Signs what `Wots.recover` checks: the signer of the tests.
library WotsSigner {
    function seedOf(bytes32 secret) internal pure returns (bytes32) {
        return keccak256(abi.encode("seed", secret)) & ~bytes32(type(uint256).max >> 112);
    }

    function start(bytes32 secret, uint256 i) private pure returns (uint256) {
        return uint256(keccak256(abi.encode("chain", secret, i))) >> 128;
    }

    function walk(bytes32 seed, uint256 i, uint256 from, uint256 to, uint256 x)
        private
        pure
        returns (uint256)
    {
        for (uint256 j = from; j < to; ++j) {
            x = uint256(keccak256(abi.encodePacked(uint256(seed) | (i << 136) | (j << 128) | x)))
                >> 128;
        }
        return x;
    }

    function key(bytes32 secret, uint256 bits, uint256 chains) internal pure returns (bytes32) {
        bytes memory ends = abi.encodePacked(seedOf(secret));
        for (uint256 i; i < chains; ++i) {
            ends = bytes.concat(
                ends,
                bytes16(uint128(walk(seedOf(secret), i, 0, (1 << bits) - 1, start(secret, i))))
            );
        }
        return keccak256(ends);
    }

    function sign(bytes32 secret, bytes32 message, uint256 bits, uint256 chains, uint256 target)
        internal
        pure
        returns (bytes memory signature)
    {
        bytes32 seed = seedOf(secret);
        uint256 head = uint256(seed);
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
                signature, bytes16(uint128(walk(seed, i, 0, digit, start(secret, i))))
            );
        }
    }
}

contract WotsHarness {
    function recover(
        bytes32 message,
        bytes calldata signature,
        uint256 bits,
        uint256 chains,
        uint256 target
    ) external view returns (bytes32 key, uint256 gas) {
        gas = gasleft();
        key = Wots.recover(message, signature, bits, chains, target);
        gas -= gasleft();
    }
}

contract WotsTest is Test {
    WotsHarness private harness = new WotsHarness();
    bytes32 private constant SECRET = keccak256("secret");
    bytes32 private constant MESSAGE = keccak256("message");

    function calldataGas(bytes memory data) private pure returns (uint256 gas) {
        for (uint256 k; k < data.length; ++k) {
            gas += data[k] == 0 ? 4 : 16;
        }
    }

    function measure(uint256 bits, uint256 target) private view {
        uint256 chains = (128 + bits - 1) / bits;
        bytes memory signature = WotsSigner.sign(SECRET, MESSAGE, bits, chains, target);
        (bytes32 key, uint256 gas) = harness.recover(MESSAGE, signature, bits, chains, target);
        assertEq(key, WotsSigner.key(SECRET, bits, chains));
        uint256 data = calldataGas(signature);
        console2.log(
            string.concat(
                "bits ",
                vm.toString(bits),
                " chains ",
                vm.toString(chains),
                " target ",
                vm.toString(target),
                " steps ",
                vm.toString(chains * ((1 << bits) - 1) - target),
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

    /// What a signature costs to check per width of a digit, at the highest target a signer
    /// reaches in 2^12 tries of a nonce on average, and in 2^16 (the mean sum is far lower).
    function testCostsNarrow() external view {
        measure(2, 124);
        measure(2, 131);
        measure(3, 196);
        measure(3, 207);
    }

    function testCostsWide() external view {
        measure(4, 314);
        measure(4, 335);
        measure(5, 528);
    }

    function testRejects() external {
        (uint256 bits, uint256 chains, uint256 target) = (4, 32, 314);
        bytes memory signature = WotsSigner.sign(SECRET, MESSAGE, bits, chains, target);
        bytes32 key = WotsSigner.key(SECRET, bits, chains);
        (bytes32 recovered,) = harness.recover(MESSAGE, signature, bits, chains, target);
        assertEq(recovered, key);

        // another message: its digits sum to something else, or the chains end elsewhere
        try harness.recover(keccak256("other"), signature, bits, chains, target) returns (
            bytes32 other, uint256
        ) {
            assertTrue(other != key);
        } catch { }
        vm.expectRevert(Wots.BadSignature.selector);
        harness.recover(MESSAGE, signature, bits, chains, target + 1);
        vm.expectRevert(Wots.BadSignature.selector);
        harness.recover(MESSAGE, bytes.concat(signature, hex"00"), bits, chains, target);
        signature[40] ^= 0x01;
        (recovered,) = harness.recover(MESSAGE, signature, bits, chains, target);
        assertTrue(recovered != key);
    }
}
