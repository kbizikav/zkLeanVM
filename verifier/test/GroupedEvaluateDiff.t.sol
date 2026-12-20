// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { Test } from "forge-std/Test.sol";
import { LeanVmGroupedLogUp as New } from "../src/leanvm/LeanVmGroupedLogUp.sol";
import { LeanVmGroupedLogUp as Ref } from "./ref/src/leanvm/LeanVmGroupedLogUp.sol";

/// Differential check of the AIR / LogUp evaluation against the pristine upstream copy in test/ref.
/// Both sides are polynomials in the inputs, so agreement on random canonical inputs is a strong check.
contract GroupedEvaluateDiffTest is Test {
    uint256 constant P = 2_130_706_433;

    function element(uint256 seed) private pure returns (uint256 out) {
        for (uint256 i; i < 5; ++i) {
            uint256 c = uint256(keccak256(abi.encode(seed, i)));
            out = (out << 32) | (c % 11 == 0 ? P - 1 : (c % 13 == 0 ? 0 : c % P));
        }
        out <<= 96;
    }

    function elements(uint256 seed, uint256 n) private pure returns (uint256[] memory out) {
        out = new uint256[](n);
        for (uint256 i; i < n; ++i) out[i] = element(uint256(keccak256(abi.encode(seed, n, i))));
    }

    function both(uint256 seed, uint256[5] memory heights)
        private
        pure
        returns (uint256 a, uint256 b)
    {
        New.Layout memory ln;
        Ref.Layout memory lr;
        uint256[5] memory order = [uint256(0), 1, 2, 3, 4];
        for (uint256 i; i < 5; ++i) {
            for (uint256 j = i + 1; j < 5; ++j) {
                uint256 x = order[i];
                uint256 y = order[j];
                if (heights[y] > heights[x] || (heights[x] == heights[y] && y < x)) {
                    order[i] = y;
                    order[j] = x;
                }
            }
        }
        ln.heights = heights;
        lr.heights = heights;
        ln.order = order;
        lr.order = order;
        ln.maximum = heights[order[0]];
        lr.maximum = ln.maximum;
        New.Claims memory cn;
        Ref.Claims memory cr;
        for (uint256 kind; kind < 5; ++kind) {
            cn.values[kind] = elements(seed ^ (kind + 1), Ref.claimCount(kind));
            cn.points[kind] = elements(seed ^ (kind + 101), heights[kind]);
            cr.values[kind] = cn.values[kind];
            cr.points[kind] = cn.points[kind];
        }
        New.Challenges memory hn;
        Ref.Challenges memory hr;
        hn.gamma = element(seed ^ 201);
        hr.gamma = hn.gamma;
        hn.betaEq = elements(seed ^ 202, 16);
        hr.betaEq = hn.betaEq;
        hn.equality = elements(seed ^ 203, ln.maximum);
        hr.equality = hn.equality;
        hn.alpha = element(seed ^ 204);
        hr.alpha = hn.alpha;
        hn.balance = element(seed ^ 205);
        hr.balance = hn.balance;
        uint256[] memory point = elements(seed ^ 206, ln.maximum);
        a = New.evaluate(ln, cn, hn, point);
        b = Ref.evaluate(lr, cr, hr, point);
    }

    function testFuzzEvaluateMatchesReference(uint256 seed) external pure {
        uint256[5] memory heights;
        for (uint256 i; i < 5; ++i) {
            heights[i] = 3 + uint256(keccak256(abi.encode(seed, "h", i))) % 9;
        }
        (uint256 a, uint256 b) = both(seed, heights);
        assertEq(a, b);
    }

    function testEvaluateMatchesReferenceEqualHeights() external pure {
        (uint256 a, uint256 b) = both(7, [uint256(6), 6, 6, 6, 6]);
        assertEq(a, b);
        (a, b) = both(8, [uint256(4), 9, 4, 9, 4]);
        assertEq(a, b);
    }
}
