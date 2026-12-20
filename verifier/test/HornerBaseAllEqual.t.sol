// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { Test } from "forge-std/Test.sol";
import { KoalaBearExt5 as EF } from "../src/field/KoalaBearExt5.sol";
import { LeanVmPolynomial as Poly } from "../src/leanvm/LeanVmPolynomial.sol";

// Differential check of the batched kernel against the reference Horner loop.
contract HornerBaseAllEqualTest is Test {
    uint256 constant P = 2_130_706_433;

    function element(uint256 seed) private pure returns (uint256 out) {
        for (uint256 i; i < 5; ++i) {
            // Mix in the extreme coefficients so the lane bound is exercised.
            uint256 c = uint256(keccak256(abi.encode(seed, i)));
            out = (out << 32) | (c % 7 == 0 ? P - 1 : c % P);
        }
        out <<= 96;
    }

    function testFuzzMatchesReference(uint256 seed, uint8 rawLength) external pure {
        uint256 n = uint256(rawLength) % 65 + 1;
        uint256[] memory coefficients = new uint256[](n);
        for (uint256 i; i < n; ++i) {
            coefficients[i] = element(uint256(keccak256(abi.encode(seed, i))));
        }
        uint256[] memory points = new uint256[](4);
        uint256[] memory expected = new uint256[](4);
        points[0] = 0;
        points[1] = 1;
        points[2] = P - 1;
        points[3] = uint256(keccak256(abi.encode(seed, "z"))) % P;
        for (uint256 k; k < 4; ++k) expected[k] = Poly.hornerBase(coefficients, points[k]);
        assertTrue(Poly.hornerBaseAllEqual(coefficients, points, expected));
        expected[seed % 4] ^= uint256(1) << (96 + 32 * (seed % 5));
        assertFalse(Poly.hornerBaseAllEqual(coefficients, points, expected));
        expected[seed % 4] ^= uint256(1) << (96 + 32 * (seed % 5));
        points[seed % 4] = P;
        assertFalse(Poly.hornerBaseAllEqual(coefficients, points, expected));
    }

    function testGasTenPointsSixtyFourCoefficients() external {
        uint256[] memory coefficients = new uint256[](64);
        for (uint256 i; i < 64; ++i) coefficients[i] = element(i);
        uint256[] memory points = new uint256[](10);
        uint256[] memory expected = new uint256[](10);
        for (uint256 k; k < 10; ++k) points[k] = uint256(keccak256(abi.encode(k))) % P;
        uint256 g = gasleft();
        for (uint256 k; k < 10; ++k) expected[k] = Poly.hornerBase(coefficients, points[k]);
        uint256 loopGas = g - gasleft();
        g = gasleft();
        bool ok = Poly.hornerBaseAllEqual(coefficients, points, expected);
        uint256 batched = g - gasleft();
        assertTrue(ok);
        emit log_named_uint("reference loop gas", loopGas);
        emit log_named_uint("batched kernel gas", batched);
    }

    function testMaximalLanes() external pure {
        uint256 top = ((P - 1) << 224) | ((P - 1) << 192) | ((P - 1) << 160) | ((P - 1) << 128)
            | ((P - 1) << 96);
        uint256[] memory coefficients = new uint256[](1024);
        for (uint256 i; i < 1024; ++i) coefficients[i] = top;
        uint256[] memory points = new uint256[](1);
        uint256[] memory expected = new uint256[](1);
        points[0] = P - 1;
        expected[0] = Poly.hornerBase(coefficients, P - 1);
        assertTrue(Poly.hornerBaseAllEqual(coefficients, points, expected));
    }
}
