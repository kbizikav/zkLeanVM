// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { Test, console2 } from "forge-std/Test.sol";
import {
    LeanVmGroupedTerminalVerifier
} from "../src/leanvm/LeanVmGroupedTerminalVerifier.sol";
import { LeanVmConstraints } from "../src/leanvm/LeanVmConstraints.sol";
import { LeanVmExecutionClaims } from "../src/leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "../src/leanvm/LeanVmWhirRounds.sol";

contract LeanVmGroupedTerminal_KeccakPow28T6Test is Test {
    string private constant FIXTURE = "testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/";

    LeanVmGroupedTerminalVerifier private verifier;

    function setUp() external {
        verifier = new LeanVmGroupedTerminalVerifier(
            new LeanVmExecutionClaims(new LeanVmConstraints()), new LeanVmWhirRounds()
        );
    }

    /// The program upstream's generated contract LeanVmGroupedTerminal_KeccakPow28T6 pinned.
    function loadProgram() internal view returns (LeanVmGroupedTerminalVerifier.Program memory) {
        return abi.decode(
            vm.readFileBinary(string.concat(FIXTURE, "program.abi")),
            (LeanVmGroupedTerminalVerifier.Program)
        );
    }

    function loadProof() internal view returns (LeanVmGroupedTerminalVerifier.Proof memory) {
        return abi.decode(
            vm.readFileBinary(string.concat(FIXTURE, "proof.abi")),
            (LeanVmGroupedTerminalVerifier.Proof)
        );
    }

    function testCompleteGroupedTerminal() external view {
        uint256 beforeGas = gasleft();
        verifier.verify(loadProgram(), loadProof());
        console2.log("complete grouped terminal call gas", beforeGas - gasleft());
    }

    function testRejectApplicationRoot() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.applicationRoot[0] ^= 1;
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectSparkPoint() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.sparkPoint[0] ^= uint256(1) << 224;
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectSparkValue() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.sparkValue ^= uint256(1) << 224;
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectLiftPoint() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.liftPoint[0] ^= uint256(1) << 224;
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectLiftValue() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.liftValue ^= uint256(1) << 224;
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectRootValue() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.rootValue ^= uint256(1) << 224;
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectPrimaryCommitment() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.transcript[32] ^= bytes1(0x01);
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectSecondaryCommitment() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.transcript[64] ^= bytes1(0x01);
        vm.expectRevert("FIXED_PROGRAM_ROOT");
        verifier.verify(loadProgram(), proof);
    }

    function testRejectPrimaryInitialOpening() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.openings[3] ^= bytes1(uint8(1));
        vm.expectRevert("MERKLE_ROOT");
        verifier.verify(loadProgram(), proof);
    }

    function testRejectSecondaryInitialOpening() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.openings[17_153] ^= bytes1(uint8(1));
        vm.expectRevert("MERKLE_ROOT");
        verifier.verify(loadProgram(), proof);
    }

    function testRejectCrossValue() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.transcript[9696] ^= bytes1(uint8(1));
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectCombinedOodValue() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.transcript[9856] ^= bytes1(uint8(1));
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectWrongTrustedRoot() external {
        LeanVmGroupedTerminalVerifier.Program memory wrong = loadProgram();
        wrong.fixedPrograms.expectedSecondaryRoot[0] ^= 1;
        vm.expectRevert("FIXED_PROGRAM_ROOT");
        verifier.verify(wrong, loadProof());
    }

    function testRejectTrailingTranscript() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.transcript = bytes.concat(proof.transcript, new bytes(32));
        vm.expectRevert("UNUSED_TRANSCRIPT");
        verifier.verify(loadProgram(), proof);
    }

    function testRejectTrailingOpenings() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.openings = bytes.concat(proof.openings, new bytes(32));
        vm.expectRevert("UNUSED_OPENINGS");
        verifier.verify(loadProgram(), proof);
    }

    function testRejectHelperCommitment() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.transcript[96] ^= bytes1(0x01);
        vm.expectRevert();
        verifier.verify(loadProgram(), proof);
    }

    function testRejectHelperInitialOpening() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        proof.openings[34_303] ^= bytes1(uint8(1));
        vm.expectRevert("MERKLE_ROOT");
        verifier.verify(loadProgram(), proof);
    }

    function testCalldataMatchesExport() external view {
        assertEq(
            abi.encodeCall(verifier.verify, (loadProgram(), loadProof())),
            vm.readFileBinary("testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/calldata.bin")
        );
    }

    function testRejectEveryMemoryClaim() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        uint256[21] memory masks = [
            uint256(1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
        ];
        for (uint256 i; i < 21; ++i) {
            proof.transcript[5024 + 20 * i] ^= bytes1(uint8(masks[i]));
            vm.expectRevert();
            verifier.verify(loadProgram(), proof);
            proof.transcript[5024 + 20 * i] ^= bytes1(uint8(masks[i]));
        }
    }

    function testRejectEveryBytecodeClaim() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        uint256[21] memory masks = [
            uint256(1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
        ];
        for (uint256 i; i < 21; ++i) {
            proof.transcript[6528 + 20 * i] ^= bytes1(uint8(masks[i]));
            vm.expectRevert();
            verifier.verify(loadProgram(), proof);
            proof.transcript[6528 + 20 * i] ^= bytes1(uint8(masks[i]));
        }
    }

    function testRejectEveryExecutionClaim() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        uint256[27] memory masks = [
            uint256(1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
        ];
        for (uint256 i; i < 27; ++i) {
            proof.transcript[4480 + 20 * i] ^= bytes1(uint8(masks[i]));
            vm.expectRevert();
            verifier.verify(loadProgram(), proof);
            proof.transcript[4480 + 20 * i] ^= bytes1(uint8(masks[i]));
        }
    }

    function testRejectEveryExtensionClaim() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        uint256[52] memory masks = [
            uint256(1),
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1
        ];
        for (uint256 i; i < 52; ++i) {
            proof.transcript[5472 + 20 * i] ^= bytes1(uint8(masks[i]));
            vm.expectRevert();
            verifier.verify(loadProgram(), proof);
            proof.transcript[5472 + 20 * i] ^= bytes1(uint8(masks[i]));
        }
    }

    function testRejectEveryPoseidonClaim() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        uint256[135] memory masks = [
            uint256(1),
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1,
            1
        ];
        for (uint256 i; i < 135; ++i) {
            proof.transcript[6976 + 20 * i] ^= bytes1(uint8(masks[i]));
            vm.expectRevert();
            verifier.verify(loadProgram(), proof);
            proof.transcript[6976 + 20 * i] ^= bytes1(uint8(masks[i]));
        }
    }

    function testRejectEveryCrossClaim() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        uint256[6] memory masks = [uint256(1), 1, 1, 1, 1, 1];
        for (uint256 i; i < 6; ++i) {
            proof.transcript[9696 + 20 * i] ^= bytes1(uint8(masks[i]));
            vm.expectRevert();
            verifier.verify(loadProgram(), proof);
            proof.transcript[9696 + 20 * i] ^= bytes1(uint8(masks[i]));
        }
    }

    function testRejectEveryOpeningBatch() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        uint256[6] memory starts = [uint256(0), 17_150, 34_300, 51_450, 64_620, 75_180];
        uint256[6] memory masks = [uint256(1), 1, 1, 1, 1, 1];
        for (uint256 i; i < 6; ++i) {
            proof.openings[starts[i] + 3] ^= bytes1(uint8(masks[i]));
            vm.expectRevert("MERKLE_ROOT");
            verifier.verify(loadProgram(), proof);
            proof.openings[starts[i] + 3] ^= bytes1(uint8(masks[i]));
        }
    }

    function testRejectEveryOpeningFrontier() external {
        LeanVmGroupedTerminalVerifier.Proof memory proof = loadProof();
        uint256[6] memory ends = [uint256(17_150), 34_300, 51_450, 64_620, 75_180, 83_930];
        for (uint256 i; i < 6; ++i) {
            proof.openings[ends[i] - 1] ^= bytes1(0x01);
            vm.expectRevert();
            verifier.verify(loadProgram(), proof);
            proof.openings[ends[i] - 1] ^= bytes1(0x01);
        }
    }
}
