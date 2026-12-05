// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { Test, console2 } from "forge-std/Test.sol";
import { TerminalDemo } from "../src/TerminalDemo.sol";
import {
    LeanVmGroupedTerminalVerifier as Verifier
} from "../src/leanvm/LeanVmGroupedTerminalVerifier.sol";
import { LeanVmConstraints } from "../src/leanvm/LeanVmConstraints.sol";
import { LeanVmExecutionClaims } from "../src/leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "../src/leanvm/LeanVmWhirRounds.sol";

/// One deployment against two unrelated programs: XMSS aggregation proved by prover/, and the
/// upstream fixture, which has other programs and another WHIR profile.
contract TerminalDemoTest is Test {
    string private constant UPSTREAM = "testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/";

    TerminalDemo private demo;
    /// What prover/ wrote: calldata of `verify(program, proof)`.
    bytes private xmssCalldata;
    Verifier.Program private xmss;
    Verifier.Program private upstream;

    function setUp() external {
        demo = new TerminalDemo(
            new LeanVmExecutionClaims(new LeanVmConstraints()), new LeanVmWhirRounds()
        );
        xmssCalldata = vm.readFileBinary("testdata/xmss_terminal/calldata.bin");
        (xmss,) = this.decode(xmssCalldata);
        upstream = abi.decode(
            vm.readFileBinary(string.concat(UPSTREAM, "program.abi")), (Verifier.Program)
        );
    }

    function decode(bytes calldata data)
        external
        pure
        returns (Verifier.Program memory, Verifier.Proof memory)
    {
        return abi.decode(data[4:], (Verifier.Program, Verifier.Proof));
    }

    function xmssProof() private view returns (Verifier.Proof memory proof) {
        (, proof) = this.decode(xmssCalldata);
    }

    function upstreamProof() private view returns (Verifier.Proof memory) {
        return abi.decode(
            vm.readFileBinary(string.concat(UPSTREAM, "proof.abi")), (Verifier.Proof)
        );
    }

    /// The prover's bytes as they are, and as the page sends them: with the selector of submit.
    function testProverCalldata() external {
        bytes memory data = xmssCalldata;
        assertEq(bytes4(data), demo.verify.selector);
        (bool ok, bytes memory out) = address(demo).staticcall(data);
        assertTrue(ok, "valid proof");
        assertEq(abi.decode(out, (bytes32)), keccak256(abi.encode(xmss)));
        console2.log("XMSS aggregation programId");
        console2.logBytes32(abi.decode(out, (bytes32)));
        assertEq(data, abi.encodeCall(demo.verify, (xmss, xmssProof())), "canonical encoding");

        for (uint256 i; i < 4; ++i) {
            data[i] = demo.submit.selector[i];
        }
        vm.recordLogs();
        (ok,) = address(demo).call(data);
        assertTrue(ok, "submit");
        bytes32[] memory topics = vm.getRecordedLogs()[0].topics;
        assertEq(topics[0], TerminalDemo.Verified.selector);
        assertEq(topics[2], keccak256(abi.encode(xmss)));
    }

    function testTwoPrograms() external {
        Verifier.Proof memory xmssProof_ = xmssProof();
        Verifier.Proof memory upstreamProof_ = upstreamProof();
        bytes32 xmssId = demo.verify(xmss, xmssProof_);
        bytes32 upstreamId = demo.verify(upstream, upstreamProof_);
        assertEq(xmssId, keccak256(abi.encode(xmss)));
        assertEq(upstreamId, keccak256(abi.encode(upstream)));
        assertTrue(xmssId != upstreamId);

        vm.expectRevert();
        demo.verify(upstream, xmssProof_);
        vm.expectRevert();
        demo.verify(xmss, upstreamProof_);
    }

    /// A proof holds for its program only: neither the programs nor the WHIR parameters give.
    function testProgramIsBound() external {
        Verifier.Proof memory proof = xmssProof();
        Verifier.Program memory other = xmss;
        other.fixedPrograms.expectedSecondaryRoot[0] ^= 1;
        vm.expectRevert("FIXED_PROGRAM_ROOT");
        demo.verify(other, proof);

        other = xmss;
        other.root.whir.rounds[0].queries -= 1;
        vm.expectRevert();
        demo.verify(other, proof);

        other = xmss;
        other.liftedCapacity[0] ^= 1;
        vm.expectRevert();
        demo.verify(other, proof);
    }

    function testRejectsCorruptedProof() external {
        Verifier.Proof memory proof = xmssProof();
        proof.transcript[152] ^= 0x01;
        vm.expectRevert();
        demo.submit(xmss, proof);
    }
}
