// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { Test } from "forge-std/Test.sol";
import {
    LeanVmGroupedTerminalVerifier as Terminal
} from "../src/leanvm/LeanVmGroupedTerminalVerifier.sol";
import { LeanVmConstraints } from "../src/leanvm/LeanVmConstraints.sol";
import { LeanVmExecutionClaims } from "../src/leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "../src/leanvm/LeanVmWhirRounds.sol";
import { LeanVmGroupedExecution as Execution } from "../src/leanvm/LeanVmGroupedExecution.sol";
import { LeanVmGroupedLogUp as Grouped } from "../src/leanvm/LeanVmGroupedLogUp.sol";

/// Answers any call with the hash of its calldata, to observe an encoding.
contract CalldataHash {
    fallback(bytes calldata data) external returns (bytes memory) {
        return abi.encode(keccak256(data));
    }
}

/// The hand-written encoders and in-place decoders between the four contracts.
contract CrossContractCodecTest is Test {
    string private constant FIXTURE = "testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/";
    uint256 private constant P = 2_130_706_433;

    LeanVmConstraints private constraints;
    LeanVmExecutionClaims private claims;
    Terminal private verifier;

    function setUp() external {
        constraints = new LeanVmConstraints();
        claims = new LeanVmExecutionClaims(constraints);
        verifier = new Terminal(claims, new LeanVmWhirRounds());
    }

    function program() private view returns (bytes memory) {
        return vm.readFileBinary(string.concat(FIXTURE, "program.abi"));
    }

    function proof() private view returns (bytes memory) {
        return vm.readFileBinary(string.concat(FIXTURE, "proof.abi"));
    }

    /// `claimProof` returns exactly solc's canonical encoding of its `Claimed`.
    function testClaimedReturnIsCanonical() external view {
        Terminal.Program memory pinned = abi.decode(program(), (Terminal.Program));
        Terminal.Proof memory carried = abi.decode(proof(), (Terminal.Proof));
        (bool ok, bytes memory out) = address(claims)
            .staticcall(abi.encodeCall(LeanVmExecutionClaims.claimProof, (pinned, carried)));
        assertTrue(ok);
        Execution.Claimed memory decoded = abi.decode(out, (Execution.Claimed));
        assertEq(keccak256(abi.encode(decoded)), keccak256(out));
        // Only the pending input of the transcript buffer is returned.
        assertEq(
            decoded.state.challenger.inputBuffer.length,
            (decoded.state.challenger.inputLen + 31) & ~uint256(31)
        );
    }

    /// `verify` forwards its calldata as is: a non-canonical but valid encoding (tails swapped,
    /// trailing bytes) is accepted with the same identifier, a corrupted one rejected.
    function testNonCanonicalCalldataForwarded() external {
        bytes memory programTail = slice(program(), 32);
        bytes memory proofTail = slice(proof(), 32);
        bytes memory data = abi.encodePacked(
            Terminal.verify.selector,
            uint256(64 + proofTail.length),
            uint256(64),
            proofTail,
            programTail,
            bytes32(uint256(0xdead))
        );
        (bool ok, bytes memory out) = address(verifier).call(data);
        assertTrue(ok);
        assertEq(
            abi.decode(out, (bytes32)),
            verifier.verify(
                abi.decode(program(), (Terminal.Program)), abi.decode(proof(), (Terminal.Proof))
            )
        );
        // A flipped byte inside the transcript.
        uint256 transcript = abi.decode(proofTail, (uint256));
        data[4 + 64 + transcript + 32 + 40] ^= 0x01;
        (ok,) = address(verifier).call(data);
        assertFalse(ok);
    }

    function slice(bytes memory b, uint256 from) private pure returns (bytes memory out) {
        out = new bytes(b.length - from);
        for (uint256 i; i < out.length; ++i) out[i] = b[from + i];
    }

    function element(uint256 seed) private pure returns (uint256 out) {
        for (uint256 i; i < 5; ++i) {
            out = (out << 32) | (uint256(keccak256(abi.encode(seed, i))) % P);
        }
        out <<= 96;
    }

    function elements(uint256 seed, uint256 n) private pure returns (uint256[] memory out) {
        out = new uint256[](n);
        for (uint256 i; i < n; ++i) out[i] = element(uint256(keccak256(abi.encode(seed, n, i))));
    }

    function inputs(uint256 seed)
        private
        pure
        returns (
            Grouped.Layout memory l,
            Grouped.Claims memory c,
            Grouped.Challenges memory h,
            uint256[] memory point
        )
    {
        uint256 height = 4 + seed % 5;
        for (uint256 i; i < 5; ++i) {
            l.heights[i] = height;
            l.order[i] = i;
            l.helperOffsets[i] = uint256(keccak256(abi.encode(seed, "o", i))) % 1000;
        }
        l.tableOffsets = [uint256(7), 8, 9];
        l.maximum = height;
        l.memoryLog = 11;
        l.bytecodeLog = 12;
        l.variables = 23;
        for (uint256 kind; kind < 5; ++kind) {
            c.values[kind] = elements(seed ^ (kind + 1), Grouped.claimCount(kind));
            c.points[kind] = elements(seed ^ (kind + 101), height);
        }
        h.gamma = element(seed ^ 201);
        h.betaEq = elements(seed ^ 202, 16);
        h.equality = elements(seed ^ 203, height);
        h.alpha = element(seed ^ 204);
        h.balance = element(seed ^ 205);
        point = elements(seed ^ 206, height);
    }

    /// The hand-written encoder of the constraints call writes solc's canonical encoding.
    function testFuzzConstraintsCallEncoding(uint256 seed) external {
        (
            Grouped.Layout memory l,
            Grouped.Claims memory c,
            Grouped.Challenges memory h,
            uint256[] memory point
        ) = inputs(seed);
        CalldataHash recorder = new CalldataHash();
        uint256 seen = Execution.evaluate(LeanVmConstraints(address(recorder)), l, c, h, point);
        assertEq(
            bytes32(seen), keccak256(abi.encodeCall(LeanVmConstraints.evaluate, (l, c, h, point)))
        );
    }

    /// The in-place decoder of `LeanVmConstraints.evaluate` gives the library's value, also for
    /// a non-canonical encoding, and rejects an array that leaves the calldata.
    function testFuzzConstraintsDecoding(uint256 seed) external view {
        (
            Grouped.Layout memory l,
            Grouped.Claims memory c,
            Grouped.Challenges memory h,
            uint256[] memory point
        ) = inputs(seed);
        uint256 expected = Grouped.evaluate(l, c, h, point);
        assertEq(constraints.evaluate(l, c, h, point), expected);
        // Point first, then the challenges, then the claims: the offsets say where.
        bytes memory head = abi.encode(l);
        bytes memory pointTail = abi.encode(point);
        bytes memory challengeTail = abi.encode(h);
        bytes memory claimTail = abi.encode(c);
        uint256 start = head.length + 96;
        bytes memory data = abi.encodePacked(
            LeanVmConstraints.evaluate.selector,
            head,
            start + pointTail.length - 32 + challengeTail.length - 32,
            start + pointTail.length - 32,
            start,
            slice(pointTail, 32),
            slice(challengeTail, 32),
            slice(claimTail, 32)
        );
        (bool ok, bytes memory out) = address(constraints).staticcall(data);
        assertTrue(ok);
        assertEq(abi.decode(out, (uint256)), expected);
        // The point's length word claims one element more than the calldata holds.
        uint256 pos = 4 + start;
        uint256 length = point.length + 1 + (data.length - pos) / 32;
        assembly ("memory-safe") { mstore(add(add(data, 32), pos), length) }
        (ok,) = address(constraints).staticcall(data);
        assertFalse(ok);
    }
}
