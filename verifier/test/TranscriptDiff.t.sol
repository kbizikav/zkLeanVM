// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { Test } from "forge-std/Test.sol";
import { LeanVmTranscript as New } from "../src/leanvm/LeanVmTranscript.sol";
import { LeanVmTranscript as Ref } from "./ref/src/leanvm/LeanVmTranscript.sol";

/// Differential checks of the transcript readers against the pristine upstream copy in
/// test/ref: same values, same offset and same next challenge, or both reject.
contract TranscriptDiffTest is Test {
    uint256 constant P = 2_130_706_433;

    function runNew(bytes calldata data, bool extension, uint256 count, uint256[] memory extra)
        external
        pure
        returns (uint256[] memory values, uint256 offset, uint256 challenge)
    {
        uint256[8] memory capacity;
        New.State memory state = New.initialize(capacity);
        values =
            extension ? New.readExtension(state, data, count) : New.readBase(state, data, count);
        New.observe(state, extra);
        return (values, state.offset, New.sample(state));
    }

    function runRef(bytes calldata data, bool extension, uint256 count, uint256[] memory extra)
        external
        pure
        returns (uint256[] memory values, uint256 offset, uint256 challenge)
    {
        uint256[8] memory capacity;
        Ref.State memory state = Ref.initialize(capacity);
        values =
            extension ? Ref.readExtension(state, data, count) : Ref.readBase(state, data, count);
        Ref.observe(state, extra);
        return (values, state.offset, Ref.sample(state));
    }

    function testRejectionsBetweenPackedLanes() external pure {
        New.State memory state;
        // Lanes are consumed from the low end. P and the two masked values above P are skipped.
        bytes32 blockWord = 0x000000058000000400000003ff0000027f00000000000001ffffffff7f000001;
        state.challenger.outputBlock = blockWord;
        state.challenger.outputIndex = 32;
        uint256 expected = 0x000000017f000000000000030000000400000005000000000000000000000000;
        assertEq(New.sample(state), expected);
        assertEq(state.challenger.outputIndex, 0);
    }

    function testRejectionsAcrossDigestBoundary() external pure {
        uint256[8] memory capacity;
        New.State memory current = New.initialize(capacity);
        Ref.State memory referenceState = Ref.initialize(capacity);
        current.challenger.outputIndex = 32;
        referenceState.challenger.outputIndex = 32;
        current.challenger.outputBlock = bytes32(type(uint256).max);
        referenceState.challenger.outputBlock = current.challenger.outputBlock;
        assertEq(New.sample(current), Ref.sample(referenceState));
        assertEq(current.challenger.outputIndex, referenceState.challenger.outputIndex);
        assertEq(current.challenger.outputBlock, referenceState.challenger.outputBlock);
    }

    function testFuzzReadersMatchReference(uint256 seed) external view {
        bool extension = seed & 1 == 1;
        uint256 count = (seed >> 1) % 14;
        uint256 scalars = (((extension ? 5 : 1) * count + 7) / 8) * 8;
        bytes memory data = new bytes(scalars * 4 + 8);
        for (uint256 i; i < (extension ? 5 : 1) * count; ++i) {
            uint256 value = uint256(keccak256(abi.encode(seed, i))) % P;
            for (uint256 k; k < 4; ++k) data[4 * i + k] = bytes1(uint8(value >> (8 * k)));
        }
        uint256[] memory extra = new uint256[]((seed >> 8) % 5);
        for (uint256 i; i < extra.length; ++i) {
            extra[i] = uint256(keccak256(abi.encode(seed, "x", i))) % P;
        }
        uint256 fault = (seed >> 16) % 4;
        if (fault == 1) {
            data[(seed >> 24) % (scalars * 4 + 1)] ^= bytes1(uint8(1 << ((seed >> 40) % 8)));
        }
        if (fault == 2 && extra.length != 0) extra[0] = P + (seed >> 24) % 3 * (1 << 40);
        if (fault == 3 && count != 0) {
            assembly ("memory-safe") { mstore(data, sub(mload(data), 9)) }
        }

        bool newOk;
        bool refOk;
        uint256[] memory a;
        uint256 aOffset;
        uint256 aChallenge;
        uint256[] memory b;
        uint256 bOffset;
        uint256 bChallenge;
        try this.runNew(data, extension, count, extra) returns (
            uint256[] memory v, uint256 o, uint256 c
        ) {
            (newOk, a, aOffset, aChallenge) = (true, v, o, c);
        } catch { }
        try this.runRef(data, extension, count, extra) returns (
            uint256[] memory v, uint256 o, uint256 c
        ) {
            (refOk, b, bOffset, bChallenge) = (true, v, o, c);
        } catch { }
        assertEq(newOk, refOk);
        assertEq(a, b);
        assertEq(aOffset, bOffset);
        assertEq(aChallenge, bChallenge);
        if (fault == 0) assertTrue(newOk);
    }
}
