// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { Test } from "forge-std/Test.sol";
import { KoalaBearExt5 as E } from "../src/field/KoalaBearExt5.sol";
import { KoalaBearExt5Shared as S } from "../src/field/KoalaBearExt5Shared.sol";

/// Claim 6: the out-of-line add/sub LeanVmAir now uses equal KoalaBearExt5's for EVERY 256-bit input
/// (canonical, lanes in [p, 2^32), garbage low bits), and doubling equals mulBase(2) on canonical input.
contract Ext5SharedAddSubTest is Test {
    uint256 private constant P = 2_130_706_433;

    function shape(uint256 x, uint256 mode) internal pure returns (uint256 out) {
        if (mode % 4 == 3) return x; // arbitrary word
        for (uint256 k; k < 5; ++k) {
            uint256 lane = (x >> (32 * k)) & 0xffffffff;
            if (mode % 4 == 0) lane %= P;
            else if (mode % 4 == 1) lane = lane % 3 == 0 ? P - 1 : (lane % 3 == 1 ? 0 : lane % P);
            // mode 2: raw 32-bit lane (may be >= p)
            out = (out << 32) | lane;
        }
        out <<= 96;
    }

    function testFuzzAddSub(uint256 a, uint256 b, uint8 ma, uint8 mb) external pure {
        a = shape(a, ma);
        b = shape(b, mb);
        assertEq(S.add(a, b), E.add(a, b), "add");
        assertEq(S.sub(a, b), E.sub(a, b), "sub");
    }

    function testFuzzDoubleIsMulBase2(uint256 a) external pure {
        a = shape(a, 0);
        assertEq(S.add(a, a), E.mulBase(a, 2), "double");
        assertEq(S.add(S.add(a, a), S.add(a, a)), E.mulBase(a, 4), "4x");
        assertEq(S.add(S.add(S.add(a, a), S.add(a, a)), a), E.mulBase(a, 5), "5x");
    }
}
