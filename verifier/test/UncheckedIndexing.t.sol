// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { Test } from "forge-std/Test.sol";
import { LeanVmPolynomial as Poly } from "../src/leanvm/LeanVmPolynomial.sol";
import { LeanVmPolynomial as RefPoly } from "./ref/src/leanvm/LeanVmPolynomial.sol";
import { LeanVmPackedPolynomial as PackedPoly } from "../src/leanvm/LeanVmPackedPolynomial.sol";
import { LeanVmWhirWeight as Weight } from "../src/leanvm/LeanVmWhirWeight.sol";
import { LeanVmWhirWeight as RefWeight } from "./ref/src/leanvm/LeanVmWhirWeight.sol";
import { LeanVmWhirFolding as Folding } from "../src/leanvm/LeanVmWhirFolding.sol";
import { LeanVmTranscript as Transcript } from "../src/leanvm/LeanVmTranscript.sol";
import { LeanVmTranscript as RefTranscript } from "./ref/src/leanvm/LeanVmTranscript.sol";
import {
    LeanVmTwoCommitmentExecution as Core
} from "../src/leanvm/LeanVmTwoCommitmentExecution.sol";
import {
    LeanVmTwoCommitmentExecution as RefCore
} from "./ref/src/leanvm/LeanVmTwoCommitmentExecution.sol";
import { LeanVmWhir as Whir } from "../src/leanvm/LeanVmWhir.sol";
import { LeanVmWhir as RefWhir } from "./ref/src/leanvm/LeanVmWhir.sol";
import { LeanVmAir as Air } from "../src/leanvm/LeanVmAir.sol";
import { KoalaBearPackedField as Packed } from "../src/field/KoalaBearPackedField.sol";

/// Sites whose compiler bounds/overflow checks were removed: each length/shape check that
/// now guards the unchecked indexing must still reject a malformed shape, and the results
/// must match the pristine reference copy (or a naive evaluation) on well-formed inputs.
contract UncheckedIndexingTest is Test {
    uint256 constant P = 2_130_706_433;

    function element(uint256 seed) private pure returns (uint256 out) {
        for (uint256 i; i < 5; ++i) {
            out = (out << 32) | (uint256(keccak256(abi.encode(seed, i))) % P);
        }
        out <<= 96;
    }

    function elements(uint256 seed, uint256 n) private pure returns (uint256[] memory out) {
        out = new uint256[](n);
        for (uint256 i; i < n; ++i) {
            out[i] = element(uint256(keccak256(abi.encode(seed, "e", i))));
        }
    }

    // ---- LeanVmPolynomial ----

    function testFuzzReverseExpandMatchReference(uint256 seed, uint8 n) external pure {
        uint256[] memory v = elements(seed, n % 40);
        assertEq(Poly.reverse(v), RefPoly.reverse(v));
        assertEq(Poly.expand(element(seed), n % 40), RefPoly.expand(element(seed), n % 40));
    }

    function testFuzzNextAndEqMatchesReference(uint256 seed, uint8 n, uint8 offset) external pure {
        uint256[] memory x = elements(seed, n % 24);
        uint256[] memory y = elements(seed ^ 1, x.length + offset % 8);
        (uint256 a, uint256 b) = Poly.nextAndEq(x, y, offset % 8);
        (uint256 ra, uint256 rb) = RefPoly.nextAndEq(x, y, offset % 8);
        assertEq(a, ra);
        assertEq(b, rb);
    }

    function nextAndEq(uint256[] memory x, uint256[] memory y, uint256 offset) external pure {
        Poly.nextAndEq(x, y, offset);
    }

    /// offset past y.length must not wrap y.length - offset into a passing comparison.
    function testNextAndEqRejectsBadShape() external {
        uint256[] memory x = elements(1, 3);
        vm.expectRevert(bytes("NEXT_DIM"));
        this.nextAndEq(x, elements(2, 3), 1);
        vm.expectRevert(bytes("NEXT_DIM"));
        this.nextAndEq(x, elements(2, 3), 4);
        vm.expectRevert(bytes("NEXT_DIM"));
        this.nextAndEq(new uint256[](0), elements(2, 3), type(uint256).max);
    }

    // ---- LeanVmPackedPolynomial.eqTable ----

    function testFuzzEqTableMatchesEqIndex(uint256 seed, uint8 count, uint8 start) external pure {
        count %= 7;
        start %= 4;
        uint256[] memory point = elements(seed, uint256(start) + count + 1);
        uint256[] memory table = PackedPoly.eqTable(point, start, count);
        uint256[] memory sub = new uint256[](count);
        for (uint256 i; i < count; ++i) {
            sub[i] = point[start + i];
        }
        assertEq(table.length, uint256(1) << count);
        for (uint256 b; b < table.length; ++b) {
            assertEq(table[b], Poly.eqIndex(sub, b, count));
        }
    }

    function eqTable(uint256[] memory point, uint256 start, uint256 count) external pure {
        PackedPoly.eqTable(point, start, count);
    }

    function testEqTableRejectsBadShape() external {
        uint256[] memory point = elements(3, 4);
        vm.expectRevert(bytes("SELECTOR"));
        this.eqTable(point, 1, 4);
        vm.expectRevert(bytes("SELECTOR"));
        this.eqTable(point, 5, 0);
        vm.expectRevert(bytes("SELECTOR"));
        this.eqTable(elements(3, 40), 0, 32);
        vm.expectRevert(); // start + count wraps: checked addition panics
        this.eqTable(point, type(uint256).max, 2);
    }

    // ---- LeanVmWhirWeight.selector / rangeSum ----

    function squares(uint256 gamma) private pure returns (uint256[8] memory g) {
        g[0] = gamma;
        for (uint256 k = 1; k < 8; ++k) {
            g[k] = Packed.mul(g[k - 1], g[k - 1]);
        }
    }

    function testFuzzRangeSumMatchesReference(
        uint256 seed,
        uint8 depth,
        uint16 first,
        uint8 count,
        uint8 cacheDepth
    ) external pure {
        uint256 d = depth % 12;
        uint256 limit = uint256(1) << d;
        uint256 f = first % (limit + 1);
        uint256 c = count % (limit - f + 1);
        if (c > 255) c = 255;
        uint256[] memory point = elements(seed, d + (seed % 3));
        uint256[8] memory g = squares(element(seed ^ 7));
        uint256 cd = cacheDepth % 7;
        Weight.Cache memory cache = Weight.initialize(cd);
        RefWeight.Cache memory refCache = RefWeight.initialize(cd);
        assertEq(
            Weight.rangeSum(cache, point, f, c, d, g),
            RefWeight.rangeSum(refCache, point, f, c, d, g)
        );
        if (c != 0 && f < limit) {
            assertEq(Weight.selector(cache, point, f, d), RefWeight.selector(refCache, point, f, d));
        }
    }

    function rangeSum(uint256 pointLength, uint256 first, uint256 count, uint256 depth)
        external
        pure
    {
        Weight.Cache memory cache = Weight.initialize(3);
        Weight.rangeSum(cache, elements(9, pointLength), first, count, depth, squares(element(9)));
    }

    function selector(uint256 pointLength, uint256 index, uint256 count) external pure {
        Weight.Cache memory cache = Weight.initialize(3);
        Weight.selector(cache, elements(9, pointLength), index, count);
    }

    /// depth > point.length, first + count > 2^depth and count >= 256 would index past
    /// point / the [8] arrays without these checks.
    function testRangeSumAndSelectorRejectBadShape() external {
        vm.expectRevert(bytes("SELECTOR"));
        this.rangeSum(4, 0, 1, 5);
        vm.expectRevert(bytes("SELECTOR"));
        this.rangeSum(4, 9, 8, 4);
        vm.expectRevert(bytes("SELECTOR"));
        this.rangeSum(4, 17, 0, 4);
        vm.expectRevert(bytes("SELECTOR"));
        this.rangeSum(10, 0, 256, 10);
        vm.expectRevert(bytes("SELECTOR"));
        this.selector(4, 0, 5);
        vm.expectRevert(bytes("SELECTOR"));
        this.selector(4, 16, 4);
    }

    // ---- LeanVmWhirFolding.fold16 ----

    function fold16(bytes calldata row, uint256 offset, bool baseLeaf) external pure {
        uint256[] memory weights = new uint256[](80);
        uint256 ptr;
        assembly ("memory-safe") { ptr := add(weights, 32) }
        Folding.fold16(row, offset, ptr, baseLeaf);
    }

    /// offset > row.length must not wrap row.length - offset into a passing comparison.
    function testFold16RejectsShortRow() external {
        vm.expectRevert(bytes("FOLD_ROW"));
        this.fold16(new bytes(64), 65, true);
        vm.expectRevert(bytes("FOLD_ROW"));
        this.fold16(new bytes(63), 0, true);
        vm.expectRevert(bytes("FOLD_ROW"));
        this.fold16(new bytes(320), 1, false);
        vm.expectRevert(bytes("FOLD_ROW"));
        this.fold16(new bytes(320), type(uint256).max, false);
        this.fold16(new bytes(64), 0, true);
    }

    // ---- LeanVmTranscript.digest ----

    function digest(uint256[] memory limbs) external pure returns (bytes32) {
        return Transcript.digest(limbs);
    }

    function testDigestShapeAndRange() external {
        uint256[] memory limbs = new uint256[](8);
        for (uint256 i; i < 8; ++i) {
            limbs[i] = uint256(keccak256(abi.encode(i))) % (1 << 30);
        }
        assertEq(this.digest(limbs), RefTranscript.digest(limbs));
        vm.expectRevert(bytes("DIGEST_LENGTH"));
        this.digest(new uint256[](7));
        limbs[7] = 1 << 30;
        vm.expectRevert(bytes("DIGEST_LIMB"));
        this.digest(limbs);
    }

    // ---- LeanVmTwoCommitmentExecution.prefixedPoint ----

    function prefixedPoint(uint256 prefixLength, uint256 start, uint256 length)
        external
        pure
        returns (uint256[] memory)
    {
        return Core.prefixedPoint(elements(5, prefixLength), start, length, elements(6, 3));
    }

    function testPrefixedPoint() external {
        uint256[] memory out = this.prefixedPoint(10, 3, 5);
        assertEq(out, RefCore.prefixedPoint(elements(5, 10), 3, 5, elements(6, 3)));
        vm.expectRevert(bytes("FIXED_PROGRAM_PREFIX"));
        this.prefixedPoint(10, 6, 5);
        vm.expectRevert(); // start + length wraps: checked addition panics
        this.prefixedPoint(10, type(uint256).max, 2);
    }

    // ---- LeanVmWhir.evaluateContinuationWeights (statementCommon, basePoints loop) ----

    function continuation(uint256 claimLength, uint256 pointLength)
        external
        pure
        returns (uint256)
    {
        Whir.Constraints memory c;
        c.gamma = element(11);
        c.basePoints = new uint256[](3);
        for (uint256 i; i < 3; ++i) {
            c.basePoints[i] = uint256(keccak256(abi.encode(i))) % P;
        }
        c.statements = new Whir.Statement[](2);
        for (uint256 i; i < 2; ++i) {
            c.statements[i].variables = pointLength;
            c.statements[i].point = elements(20 + i, claimLength);
        }
        return Whir.evaluateContinuationWeights(c, elements(30, pointLength));
    }

    function refContinuation(uint256 claimLength, uint256 pointLength)
        private
        pure
        returns (uint256)
    {
        RefWhir.Constraints memory c;
        c.gamma = element(11);
        c.basePoints = new uint256[](3);
        for (uint256 i; i < 3; ++i) {
            c.basePoints[i] = uint256(keccak256(abi.encode(i))) % P;
        }
        c.statements = new RefWhir.Statement[](2);
        for (uint256 i; i < 2; ++i) {
            c.statements[i].variables = pointLength;
            c.statements[i].point = elements(20 + i, claimLength);
        }
        return RefWhir.evaluateContinuationWeights(c, elements(30, pointLength));
    }

    /// A statement point longer than the evaluation point must still revert (the offset
    /// subtraction in statementCommon stays checked; the indexing after it is not).
    function testContinuationWeights() external {
        assertEq(this.continuation(4, 6), refContinuation(4, 6));
        assertEq(this.continuation(6, 6), refContinuation(6, 6));
        vm.expectRevert();
        this.continuation(7, 6);
    }

    // ---- LeanVmAir: the unchecked _zero writes rely on a data-independent count ----

    function testFuzzAirConstraintCounts(uint256 seed) external pure {
        uint256[] memory beta = elements(seed, 16);
        assertEq(
            Air.executionConstraints(elements(seed ^ 1, 20), elements(seed ^ 2, 2), beta).length, 14
        );
        assertEq(
            Air.extensionConstraints(elements(seed ^ 3, 29), elements(seed ^ 4, 13), beta).length,
            35
        );
        assertEq(Air.poseidonConstraints(elements(seed ^ 5, 110), beta).length, 96);
    }
}
