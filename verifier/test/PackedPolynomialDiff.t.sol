// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { Test } from "forge-std/Test.sol";
import { LeanVmPackedPolynomial as New } from "../src/leanvm/LeanVmPackedPolynomial.sol";
import { LeanVmPackedPolynomial as Ref } from "./ref/src/leanvm/LeanVmPackedPolynomial.sol";
import { LeanVmPolynomial as NewPoly } from "../src/leanvm/LeanVmPolynomial.sol";
import { LeanVmPolynomial as RefPoly } from "./ref/src/leanvm/LeanVmPolynomial.sol";
import { LeanVmWhir as Whir } from "../src/leanvm/LeanVmWhir.sol";

/// Differential checks against the pristine upstream copy in test/ref.
contract PackedPolynomialDiffTest is Test {
    uint256 constant P = 2_130_706_433;

    function element(uint256 seed) private pure returns (uint256 out) {
        for (uint256 i; i < 5; ++i) {
            uint256 c = uint256(keccak256(abi.encode(seed, i)));
            out = (out << 32) | (c % 11 == 0 ? P - 1 : (c % 13 == 0 ? 0 : c % P));
        }
        out <<= 96;
    }

    function check(uint256 seed, uint256 variables, bool maximal) private pure {
        uint256[] memory values = new uint256[](uint256(1) << variables);
        for (uint256 i; i < values.length; ++i) {
            values[i] = maximal ? P - 1 : uint256(keccak256(abi.encode(seed, "v", i))) % P;
        }
        uint256[] memory point = new uint256[](variables);
        for (uint256 i; i < variables; ++i) {
            point[i] = maximal
                ? ((P - 1) << 224) | ((P - 1) << 192) | ((P - 1) << 160) | ((P - 1) << 128)
                    | ((P - 1) << 96)
                : element(uint256(keccak256(abi.encode(seed, "p", i))));
        }
        assertEq(New.evaluateBaseHypercube(values, point), Ref.evaluateBaseHypercube(values, point));
    }

    function testFuzzEvaluateBaseHypercube(uint256 seed, uint8 rawVariables) external pure {
        check(seed, uint256(rawVariables) % 10, false);
    }

    function testEvaluateBaseHypercubeMaximalLanes() external pure {
        for (uint256 variables; variables < 10; ++variables) check(0, variables, true);
    }

    function rejectOutOfRange() external pure {
        uint256[] memory values = new uint256[](4);
        values[2] = P;
        uint256[] memory point = new uint256[](2);
        New.evaluateBaseHypercube(values, point);
    }

    function testEvaluateBaseHypercubeRejectsOutOfRangeScalar() external {
        vm.expectRevert();
        this.rejectOutOfRange();
    }

    function elements(uint256 seed, uint256 count) private pure returns (uint256[] memory out) {
        out = new uint256[](count);
        for (uint256 i; i < count; ++i) {
            out[i] = element(uint256(keccak256(abi.encode(seed, "e", i))));
        }
    }

    function testFuzzHornerMatchesReference(uint256 seed, uint8 rawCount) external pure {
        uint256[] memory values = elements(seed, uint256(rawCount) % 14);
        uint256 x = element(seed ^ 1);
        assertEq(NewPoly.horner(values, x), RefPoly.horner(values, x));
        // Continuing from acc is Horner with acc appended as the top coefficient.
        uint256[] memory extended = elements(seed, values.length + 1);
        assertEq(
            NewPoly.hornerFrom(values, x, extended[values.length]), RefPoly.horner(extended, x)
        );
        assertEq(NewPoly.hornerFrom(values, x, 0), RefPoly.horner(values, x));
    }

    function testEqMaximalSecondLane() external pure {
        // With only c1 nonzero the product contributes nothing to c1, and the sum exceeds 2p.
        uint256[] memory point = new uint256[](1);
        point[0] = uint256(0x7fffffff) << 192;
        assertEq(New.eqPolynomial(point, point), Ref.eqPolynomial(point, point));
    }

    function testFuzzCoefficientsAndEqMatchReference(uint256 seed, uint8 rawVariables)
        external
        pure
    {
        uint256 variables = uint256(rawVariables) % 7;
        uint256[] memory values = elements(seed, uint256(1) << variables);
        uint256[] memory point = elements(seed ^ 2, variables);
        uint256[] memory other = elements(seed ^ 3, variables);
        assertEq(NewPoly.evaluateCoefficients(values, point), RefPoly.coefficients(values, point));
        assertEq(New.eqPolynomial(point, other), Ref.eqPolynomial(point, other));
        assertEq(New.eqPolynomial(point, point), Ref.eqPolynomial(point, point));
    }

    function testFuzzPowBaseManyMatchesPowBase(uint256 seed, uint8 rawBits) external pure {
        uint256 bits = uint256(rawBits) % 31;
        uint256 base = uint256(keccak256(abi.encode(seed))) % P;
        uint256[] memory exponents = new uint256[](seed % 9);
        for (uint256 i; i < exponents.length; ++i) {
            exponents[i] = uint256(keccak256(abi.encode(seed, i))) % (uint256(1) << bits);
        }
        if (exponents.length > 1) exponents[1] = (uint256(1) << bits) - 1;
        uint256[] memory powers = Whir.powBaseMany(base, bits, exponents);
        assertEq(powers.length, exponents.length);
        for (uint256 i; i < exponents.length; ++i) {
            assertEq(powers[i], Whir.powBase(base, exponents[i]));
        }
    }

    function powOutsideTable() external pure {
        uint256[] memory exponents = new uint256[](1);
        exponents[0] = 1 << 8;
        Whir.powBaseMany(3, 8, exponents);
    }

    function testPowBaseManyRejectsExponentOutsideTable() external {
        vm.expectRevert();
        this.powOutsideTable();
    }
}
