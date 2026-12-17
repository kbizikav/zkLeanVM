// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { Test } from "forge-std/Test.sol";
import { KoalaBearExt5 as EF } from "../src/field/KoalaBearExt5.sol";
import { KoalaBearExt5Shared as Shared } from "../src/field/KoalaBearExt5Shared.sol";
import { LeanVmConstraints } from "../src/leanvm/LeanVmConstraints.sol";
import { LeanVmExecutionClaims } from "../src/leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "../src/leanvm/LeanVmWhirRounds.sol";
import { ILeanVmConstraints, ILeanVmWhirRounds } from "../src/leanvm/ILeanVmCallees.sol";
import { ILeanVmExecutionClaims } from "../src/leanvm/ILeanVmTerminal.sol";

/// Round 2 (code size): the AIR, LogUp and WHIR arithmetic now call KoalaBearExt5.add/sub
/// instead of the out-of-line KoalaBearExt5Shared copies, and the contracts call each other
/// through interfaces. Both must be invisible: the same value for every input, the same selectors.
contract Ext5InlineSitesTest is Test {
    /// Any 256-bit words, canonical or not: the replacement holds without a precondition.
    function testFuzzAddSame(uint256 a, uint256 b) external pure {
        assertEq(EF.add(a, b), Shared.add(a, b));
    }

    function testFuzzSubSame(uint256 a, uint256 b) external pure {
        assertEq(EF.sub(a, b), Shared.sub(a, b));
    }

    /// Lanes at and around the modulus and the borrow, where the two forms branch differently.
    function testEdgeLanes() external pure {
        uint256[6] memory lane = [uint256(0), 1, 0x7f000000, 0x7f000001, 0x7fffffff, 0xffffffff];
        for (uint256 i; i < 6; ++i) {
            for (uint256 j; j < 6; ++j) {
                uint256 a = (lane[i] << 224) | (lane[j] << 160) | (lane[i] << 128) | (lane[j] << 96)
                    | (lane[(i + j) % 6] << 64) | 0x1234;
                uint256 b = (lane[j] << 224) | (lane[i] << 160) | (lane[(i + 1) % 6] << 128)
                    | (lane[j] << 96) | (lane[i] << 64) | 0x5678;
                assertEq(EF.add(a, b), Shared.add(a, b));
                assertEq(EF.sub(a, b), Shared.sub(a, b));
            }
        }
    }

    function testInterfaceSelectors() external pure {
        assertEq(ILeanVmConstraints.evaluate.selector, LeanVmConstraints.evaluate.selector);
        assertEq(ILeanVmWhirRounds.verify.selector, LeanVmWhirRounds.verify.selector);
        assertEq(
            ILeanVmExecutionClaims.claimProof.selector, LeanVmExecutionClaims.claimProof.selector
        );
    }
}
