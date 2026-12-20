// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { DecoderFixGen, UpstreamDecoding } from "./DecoderFixGen.sol";
import { UpstreamCode } from "./UpstreamCode.sol";
import { LeanVmConstraints as NewC } from "../../src/leanvm/LeanVmConstraints.sol";
import { LeanVmGroupedLogUp as G } from "../../src/leanvm/LeanVmGroupedLogUp.sol";

/// 1 iff every field element upstream's ABI decoder hands to Grouped.evaluate is canonical.
contract CanonicalProbe {
    function canon(uint256 x) internal pure returns (bool) {
        if (x & type(uint96).max != 0) return false;
        for (uint256 k; k < 5; ++k) {
            if ((x >> (96 + 32 * k)) & 0xffffffff >= 2_130_706_433) return false;
        }
        return true;
    }

    function all(uint256[] memory a) internal pure returns (bool) {
        for (uint256 i; i < a.length; ++i) if (!canon(a[i])) return false;
        return true;
    }

    function evaluate(G.Layout memory, G.Claims memory c, G.Challenges memory h, uint256[] memory p)
        external
        pure
        returns (uint256)
    {
        bool ok = canon(h.gamma) && canon(h.alpha) && canon(h.balance) && all(h.betaEq)
            && all(h.equality) && all(p);
        for (uint256 k; k < 5; ++k) ok = ok && all(c.values[k]) && all(c.points[k]);
        return ok ? 1 : 0;
    }
}

/// Regression tests for the LeanVmConstraints in-place decoder (commit 19fd6fd): src against
/// upstream's ABI decoding on the same Grouped library (exact: success, return word, revert data
/// up to one documented class) and, on canonical inputs, against upstream's deploy bytecode.
/// They pass on 19fd6fd and fail on its parent (the decoder that wrote pointers into the copy).
contract DecoderFixRegression is DecoderFixGen {
    NewC internal fix;
    UpstreamDecoding internal ref;
    address internal base;
    CanonicalProbe internal probe;

    function setUp() external {
        fix = new NewC();
        ref = new UpstreamDecoding();
        probe = new CanonicalProbe();
        bytes memory c = UpstreamCode.CREATION;
        address b;
        assembly ("memory-safe") { b := create(0, add(c, 32), mload(c)) }
        require(b != address(0));
        base = b;
    }

    /// Asserts src == upstream decoding; returns whether the call succeeded.
    function same(bytes memory d) internal returns (bool okF) {
        bytes memory oF;
        (okF, oF) = address(fix).call{ gas: 100_000_000 }(d);
        (bool okR, bytes memory oR) = address(ref).call{ gas: 100_000_000 }(d);
        assertEq(okF, okR, "accept/reject differs from upstream decoding");
        if (okF) {
            assertEq(oF, oR, "return word differs from upstream decoding");
        } else if (keccak256(oF) != keccak256(oR)) {
            // The one known revert-data difference (since 5618292): where solc's decoder panics
            // with 0x41 on an array allocation (length > 2^64 - 1, or the allocation passing
            // 2^64), the in-place decoder reverts without data. Both reject.
            assertEq(oF.length, 0, "revert data differs");
            assertEq(
                oR, abi.encodeWithSelector(bytes4(0x4e487b71), uint256(0x41)), "revert data differs"
            );
        }
        (bool pok, bytes memory po) = address(probe).staticcall(d);
        if (pok && abi.decode(po, (uint256)) == 1) {
            (bool okB, bytes memory oB) = base.call{ gas: 100_000_000 }(d);
            assertEq(okF, okB, "accept/reject differs from upstream bytecode");
            if (okF) assertEq(oF, oB, "return word differs from upstream bytecode");
        }
    }

    function encode(Input memory x) internal pure returns (bytes memory) {
        return abi.encodeCall(NewC.evaluate, (x.l, x.c, x.h, x.point));
    }

    // ---- (a) known inputs ------------------------------------------------------------------

    /// R3AuditE2E seed 654 (case 13), the input that exposed the defect.
    function testSeed654() external {
        uint256 s = rnd(654, 0x5eed + 13);
        Input memory x = valid(s);
        same(mutate(x, s, s % 5));
    }

    function e2eSeed(uint256 seed) internal {
        uint256 fmp;
        assembly ("memory-safe") { fmp := mload(0x40) }
        for (uint256 i; i < 50; ++i) {
            assembly ("memory-safe") { mstore(0x40, fmp) }
            uint256 s = rnd(seed, 0x5eed + i);
            Input memory x = valid(s);
            uint256 cat = s % 5;
            same(cat == 0 ? encode(x) : mutate(x, s, cat));
        }
    }

    /// The R3AuditE2E seeds that fail on 19fd6fd against that test's defective reference.
    function testE2ESeed1743() external {
        e2eSeed(1743);
    }

    function testE2ESeedGate() external {
        e2eSeed(5_440_638_018_232_271_337_435_742_926_321_333_304_961_747_061_970);
    }

    function testE2ESeedTriage() external {
        e2eSeed(709_027_405_950_743_450_606_735_383_613_324_382_088_399_782_302_799);
    }

    /// The diag654 crafted corpus cases where the defective decoder rejects what upstream accepts
    /// (22 of 4,096 in gas/decoderfix_audit/CraftSweep.t.sol, NIN=2, rel 0..255).
    function crafted(uint256 seed, uint256 j, uint256 rel, uint256 skipPad) internal {
        Input memory x = valid(rnd(seed, 778));
        uint256 fmp;
        assembly ("memory-safe") { fmp := mload(0x40) }
        for (uint256 pad; pad < 256; pad += 32) {
            if (pad == skipPad) continue;
            assembly ("memory-safe") { mstore(0x40, fmp) }
            assertTrue(same(craft(x, j, rel, pad)), "crafted case must accept");
        }
    }

    function testCraftedSeed1Rel0() external {
        crafted(1, 0, 0, 999);
    }

    function testCraftedSeed1Rel159() external {
        crafted(1, 0, 159, 96);
    }

    function testCraftedSeed3Rel159() external {
        crafted(3, 1, 159, 192);
    }

    // ---- (b) aliasing corpus (mostly ACCEPTING) -----------------------------------------------

    function claimsAt(bytes memory e) internal pure returns (uint256) {
        return word(e, 0x2c0);
    }

    function challengesAt(bytes memory e) internal pure returns (uint256) {
        return word(e, 0x2e0);
    }

    function groupAt(bytes memory e, uint256 g) internal pure returns (uint256) {
        uint256 c = claimsAt(e);
        return c + word(e, c + 32 * g);
    }

    function arrayAt(bytes memory e, uint256 g, uint256 k) internal pure returns (uint256) {
        uint256 gp = groupAt(e, g);
        return gp + word(e, gp + 32 * k);
    }

    function challengeArrayAt(bytes memory e, uint256 i) internal pure returns (uint256) {
        uint256 h = challengesAt(e);
        return h + word(e, h + 32 * i);
    }

    /// A valid input with heights[kind] == 0 for some kind < 4 (as the crafted corpus).
    function zeroHeightInput() internal pure returns (Input memory x, uint256 j) {
        for (uint256 seed = 1;; ++seed) {
            x = valid(rnd(seed, 778));
            for (j = 0; j < 4; ++j) if (x.l.heights[j] == 0) return (x, j);
        }
    }

    /// points[j] (height 0) re-pointed at its own offset word, read as a zero length. The
    /// defective decoder had already overwritten that word with a pointer.
    function testSelfReferentialEmptyArray() external {
        (Input memory x, uint256 j) = zeroHeightInput();
        bytes memory e = encode(x);
        uint256 gp = groupAt(e, 1);
        // Offset 0 makes points[0] the head itself, whose word 0 (now 0) is read as its length.
        assertEq(j, 0, "generator changed: the first zero height is no longer kind 0");
        setWord(e, gp, 0);
        assertTrue(same(e), "self-referential empty array must accept");
    }

    /// values[0] and values[1] (both 21 long) share one tail.
    function testSharedValuesTail() external {
        bytes memory e = encode(valid(rnd(11, 1)));
        uint256 gv = groupAt(e, 0);
        setWord(e, gv + 32, arrayAt(e, 0, 0) - gv);
        assertTrue(same(e), "shared tail must accept");
    }

    /// equality is point's tail, then betaEq too (point at least 16 long): three arrays, one tail.
    function testChallengesAliasPoint() external {
        Input memory x;
        for (uint256 s = 1;; ++s) {
            x = valid(rnd(s, 12));
            if (x.point.length >= 16) break;
        }
        bytes memory e = encode(x);
        uint256 h = challengesAt(e);
        setWord(e, h + 64, word(e, 0x300) - h);
        assertTrue(same(e), "equality aliasing point must accept");
        setWord(e, h + 32, word(e, 0x300) - h);
        same(e);
    }

    /// All five points arrays share one tail (all heights equal).
    function testAllPointsShareOneTail() external {
        Input memory x = valid(rnd(13, 1));
        uint256 m = x.l.maximum;
        for (uint256 k; k < 5; ++k) {
            x.l.heights[k] = m;
            x.l.order[k] = k;
            x.c.points[k] = x.c.points[0];
        }
        x.c.points[0] = elements(rnd(13, 2), m);
        for (uint256 k = 1; k < 5; ++k) x.c.points[k] = elements(rnd(13, 3 + k), m);
        bytes memory e = encode(x);
        uint256 gp = groupAt(e, 1);
        for (uint256 k = 1; k < 5; ++k) setWord(e, gp + 32 * k, word(e, gp));
        assertTrue(same(e), "shared points tail must accept");
    }

    /// The Challenges head relocated into values[4]'s elements, aligned and misaligned: an array
    /// overlaps the head whose offset words the defective decoder rewrote.
    function challengesHeadInside(uint256 pos) internal {
        bytes memory e = encode(valid(rnd(14, 1)));
        uint256 h = challengesAt(e);
        uint256 beta = challengeArrayAt(e, 1);
        uint256 eq = challengeArrayAt(e, 2);
        uint256[5] memory w = [word(e, h), 0, 0, word(e, h + 96), word(e, h + 128)];
        uint256 x = arrayAt(e, 0, 4) + 32 + pos;
        w[1] = beta - x;
        w[2] = eq - x;
        for (uint256 k; k < 5; ++k) setWord(e, x + 32 * k, w[k]);
        setWord(e, 0x2e0, x);
        assertTrue(same(e), "relocated challenges head must accept");
    }

    function testChallengesHeadInsideValuesAligned() external {
        challengesHeadInside(64);
    }

    function testChallengesHeadInsideValuesMisaligned() external {
        challengesHeadInside(64 + 7);
    }

    /// The Claims head inside the Layout (helperOffsets[0..1], which evaluate does not read).
    function testClaimsHeadInsideLayout() external {
        bytes memory e = encode(valid(rnd(15, 1)));
        uint256 x = 0x140;
        setWord(e, x, groupAt(e, 0) - x);
        setWord(e, x + 32, groupAt(e, 1) - x);
        setWord(e, 0x2c0, x);
        assertTrue(same(e), "claims head inside the layout must accept");
    }

    /// betaEq copied to the end with room after it, and points[k] placed 13 bytes into betaEq's
    /// elements, its length word written there: two arrays overlap at a misaligned position.
    function testMisalignedOverlappingArray() external {
        bytes memory e = encode(valid(rnd(16, 1)));
        uint256 k;
        for (; k < 5; ++k) if (word(e, arrayAt(e, 1, k)) != 0) break;
        if (k == 5) k = 0;
        uint256 len = word(e, arrayAt(e, 1, k));
        uint256 beta = challengeArrayAt(e, 1);
        uint256 b = e.length - 4;
        e = bytes.concat(e, new bytes(32 * (17 + len + 2)));
        for (uint256 i; i <= 16; ++i) setWord(e, b + 32 * i, word(e, beta + 32 * i));
        setWord(e, challengesAt(e) + 32, b - challengesAt(e));
        uint256 x = b + 32 + 13;
        for (uint256 i; i <= len; ++i) setWord(e, x + 32 * i, word(e, arrayAt(e, 1, k) + 32 * i));
        uint256 gp = groupAt(e, 1);
        setWord(e, gp + 32 * k, x - gp);
        assertTrue(same(e), "overlapping misaligned array must accept");
    }

    /// betaEq moved to the very end of the calldata (accepts), then cut by one byte, a zero byte
    /// of a canonical element (must reject: the array passes calldatasize).
    function testArrayEndingAtCalldataSize() external {
        bytes memory e = encode(valid(rnd(17, 1)));
        uint256 beta = challengeArrayAt(e, 1);
        uint256 x = e.length - 4;
        e = bytes.concat(e, new bytes(32 * 17));
        for (uint256 i; i <= 16; ++i) setWord(e, x + 32 * i, word(e, beta + 32 * i));
        setWord(e, challengesAt(e) + 32, x - challengesAt(e));
        assertTrue(same(e), "array ending at calldatasize must accept");
        assembly ("memory-safe") { mstore(e, sub(mload(e), 1)) }
        assertFalse(same(e), "array one byte past calldatasize must reject");
    }

    /// All heights 0 and a points head of five zero words at the very end (every points array is
    /// the empty array at the head's word 0): accepts; cut by one byte it must reject.
    function testGroupHeadEndingAtCalldataSize() external {
        Input memory x = valid(rnd(18, 1));
        for (uint256 k; k < 5; ++k) {
            x.l.heights[k] = 0;
            x.l.order[k] = k;
            x.c.points[k] = new uint256[](0);
        }
        x.l.maximum = 0;
        bytes memory e = encode(x);
        uint256 pos = e.length - 4;
        e = bytes.concat(e, new bytes(160));
        setWord(e, claimsAt(e) + 32, pos - claimsAt(e));
        assertTrue(same(e), "zero points head at the end must accept");
        assembly ("memory-safe") { mstore(e, sub(mload(e), 1)) }
        assertFalse(same(e), "head one byte past calldatasize must reject");
    }

    /// Trailing bytes and dirty bytes after the last array change nothing.
    function testTrailingBytes() external {
        bytes memory e = encode(valid(rnd(19, 1)));
        uint256 v = uint256(keccak256(e));
        assertTrue(
            same(bytes.concat(e, abi.encodePacked(v, uint8(v)))), "trailing bytes must accept"
        );
    }
}
