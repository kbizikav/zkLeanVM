// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { Test } from "forge-std/Test.sol";
import { LeanVmConstraints as NewC } from "../../src/leanvm/LeanVmConstraints.sol";
import { LeanVmGroupedLogUp as G } from "../../src/leanvm/LeanVmGroupedLogUp.sol";
import { ILeanVmConstraints } from "../../src/leanvm/ILeanVmCallees.sol";

/// Upstream's LeanVmConstraints (e03a000): solc's ABI decoder copies every argument, here on the
/// same Grouped library as src, so the two differ in the decoder only.
contract UpstreamDecoding is ILeanVmConstraints {
    function evaluate(
        G.Layout calldata tables,
        G.Claims calldata claims,
        G.Challenges calldata challenges,
        uint256[] calldata point
    ) external pure returns (uint256) {
        return G.evaluate(tables, claims, challenges, point);
    }
}

/// Input generators, copied verbatim from test/r3audit/R3AuditE2E.t.sol (valid, mutate, ...) and
/// gas/known-issues/diag654-evidence/fixvsbase/Diag654Accept2.t.sol (craft), so these tests do not
/// inherit that suite's test functions.
abstract contract DecoderFixGen is Test {
    uint256 private constant P = 2_130_706_433;

    struct Input {
        G.Layout l;
        G.Claims c;
        G.Challenges h;
        uint256[] point;
    }

    function rnd(uint256 seed, uint256 salt) internal pure returns (uint256) {
        return uint256(keccak256(abi.encode(seed, salt)));
    }

    function element(uint256 seed) internal pure returns (uint256 out) {
        for (uint256 i; i < 5; ++i) {
            uint256 c = rnd(seed, i);
            out = (out << 32) | (c % 11 == 0 ? P - 1 : (c % 13 == 0 ? 0 : c % P));
        }
        out <<= 96;
    }

    function elements(uint256 seed, uint256 n) internal pure returns (uint256[] memory out) {
        out = new uint256[](n);
        for (uint256 i; i < n; ++i) out[i] = element(rnd(seed, 1000 + i));
    }

    function valid(uint256 seed) internal pure returns (Input memory x) {
        uint256[5] memory heights;
        for (uint256 i; i < 5; ++i) {
            heights[i] = rnd(seed, 50 + i) % (rnd(seed, 49) % 4 == 0 ? 27 : 8);
        }
        uint256[5] memory order = [uint256(0), 1, 2, 3, 4];
        for (uint256 i; i < 5; ++i) {
            for (uint256 j = i + 1; j < 5; ++j) {
                uint256 a = order[i];
                uint256 b = order[j];
                if (heights[b] > heights[a] || (heights[a] == heights[b] && b < a)) {
                    (order[i], order[j]) = (b, a);
                }
            }
        }
        x.l.heights = heights;
        x.l.order = order;
        x.l.maximum = heights[order[0]];
        for (uint256 kind; kind < 5; ++kind) {
            x.c.values[kind] = elements(rnd(seed, 60 + kind), G.claimCount(kind));
            x.c.points[kind] = elements(rnd(seed, 70 + kind), heights[kind]);
        }
        x.h.gamma = element(rnd(seed, 80));
        x.h.betaEq = elements(rnd(seed, 81), 16);
        x.h.equality = elements(rnd(seed, 82), x.l.maximum);
        x.h.alpha = element(rnd(seed, 83));
        x.h.balance = element(rnd(seed, 84));
        x.point = elements(rnd(seed, 85), x.l.maximum + rnd(seed, 86) % 3);
    }

    function resized(uint256[] memory a, uint256 n, uint256 seed)
        internal
        pure
        returns (uint256[] memory out)
    {
        out = new uint256[](n);
        for (uint256 i; i < n; ++i) out[i] = i < a.length ? a[i] : element(rnd(seed, i));
    }

    function boundary(uint256 seed, uint256 v) internal pure returns (uint256) {
        unchecked {
            uint256 r = seed % 16;
            if (r == 0) return 0;
            if (r == 1) return v + 1;
            if (r == 2) return v == 0 ? 0 : v - 1;
            if (r == 3) return 5;
            if (r == 4) return 28 + seed % 4;
            if (r == 5) return 255 + seed % 3;
            if (r == 6) return 300;
            if (r == 7) return type(uint256).max;
            if (r == 8) return uint256(1) << 255;
            if (r == 9) return uint256(1) << 64;
            if (r == 10) return v + 32;
            if (r == 11) return v == 0 ? 0 : v - 32 * (1 + seed % 3);
            if (r == 12) return seed >> 200;
            return (seed >> 8) % 600;
        }
    }

    /// 1: shape (one array's length), 2: layout fields, 3: raw ABI word, 4: combination of 1..3.
    function mutate(Input memory x, uint256 seed, uint256 cat)
        internal
        pure
        returns (bytes memory data)
    {
        if (cat == 1 || cat == 4) {
            uint256 which = rnd(seed, 1) % 14;
            uint256 len;
            if (which < 5) {
                len = boundary(rnd(seed, 2), x.c.values[which].length) % 160;
                x.c.values[which] = resized(x.c.values[which], len, seed);
            } else if (which < 10) {
                len = boundary(rnd(seed, 2), x.c.points[which - 5].length) % 280;
                x.c.points[which - 5] = resized(x.c.points[which - 5], len, seed);
            } else if (which == 10) {
                x.h.betaEq = resized(x.h.betaEq, rnd(seed, 2) % 20, seed);
            } else if (which == 11) {
                x.h.equality =
                    resized(x.h.equality, boundary(rnd(seed, 2), x.h.equality.length) % 40, seed);
            } else {
                x.point = resized(x.point, boundary(rnd(seed, 2), x.point.length) % 40, seed);
            }
        }
        if (cat == 2 || cat == 4) {
            uint256 f = rnd(seed, 3) % 12;
            uint256 v = rnd(seed, 4);
            if (f < 5) {
                x.l.heights[f] = boundary(v, x.l.heights[f]);
            } else if (f < 10) {
                x.l.order[f - 5] = v % 3 == 0 ? boundary(v, 0) : v % 5;
            } else if (f == 10) {
                x.l.maximum = boundary(v, x.l.maximum);
            } else {
                // a consistent re-layout with one height pushed to 29..31 or 256 (kinds 0/1 fromBase path)
                uint256 k = v % 2;
                uint256 h = [uint256(29), 30, 31, 256][(v >> 8) % 4];
                x.l.heights[k] = h;
                x.c.points[k] = elements(v, (v >> 16) % 2 == 0 ? 3 : 32 + (v >> 24) % 3);
            }
        }
        data = abi.encodeCall(NewC.evaluate, (x.l, x.c, x.h, x.point));
        if (cat == 3 || cat == 4) {
            uint256 words = (data.length - 4) / 32;
            uint256 n = 1 + rnd(seed, 5) % 3;
            for (uint256 t; t < n; ++t) {
                uint256 w = rnd(seed, 6 + t) % words;
                uint256 old;
                assembly ("memory-safe") { old := mload(add(add(data, 36), shl(5, w))) }
                uint256 nv = rnd(seed, 20 + t) % 4 == 0
                    ? (old ^ (uint256(1) << (rnd(seed, 30 + t) % 256)))
                    : boundary(rnd(seed, 40 + t), old);
                assembly ("memory-safe") { mstore(add(add(data, 36), shl(5, w)), nv) }
            }
            if (rnd(seed, 9) % 8 == 0) {
                uint256 cut = rnd(seed, 10) % data.length;
                assembly ("memory-safe") { mstore(data, cut) }
            }
        }
    }

    function word(bytes memory d, uint256 pos) internal pure returns (uint256 v) {
        assembly ("memory-safe") { v := mload(add(add(d, 36), pos)) }
    }

    function setWord(bytes memory d, uint256 pos, uint256 v) internal pure {
        assembly ("memory-safe") { mstore(add(add(d, 36), pos), v) }
    }

    /// The points group re-encoded past the canonical encoding after `pad` bytes, points[4] at a
    /// relative offset that is a multiple of 256, and points[j]'s offset set to `rel`.
    function craft(Input memory x, uint256 j, uint256 rel, uint256 pad)
        internal
        pure
        returns (bytes memory out)
    {
        bytes memory e = abi.encodeCall(NewC.evaluate, (x.l, x.c, x.h, x.point));
        uint256 claims = word(e, 22 * 32);
        uint256 size = 160;
        for (uint256 k; k < 4; ++k) size += 32 + 32 * x.c.points[k].length;
        size = (size + 255) / 256 * 256;
        uint256 off4 = size;
        size += 32 + 32 * x.c.points[4].length;
        uint256 pg = e.length - 4 + pad;
        out = new bytes(e.length + pad + size);
        for (uint256 i; i < e.length; ++i) out[i] = e[i];
        setWord(out, claims + 32, pg - claims);
        uint256 pos = 160;
        for (uint256 k; k < 5; ++k) {
            if (k == 4) pos = off4;
            setWord(out, pg + 32 * k, pos);
            uint256[] memory a = x.c.points[k];
            setWord(out, pg + pos, a.length);
            for (uint256 i; i < a.length; ++i) setWord(out, pg + pos + 32 + 32 * i, a[i]);
            pos += 32 + 32 * a.length;
        }
        if (rel != type(uint256).max) setWord(out, pg + 32 * j, rel);
    }
}
