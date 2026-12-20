// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { Test } from "forge-std/Test.sol";
import {
    LeanVmGroupedTerminalVerifier as Verifier
} from "../src/leanvm/LeanVmGroupedTerminalVerifier.sol";
import { LeanVmConstraints } from "../src/leanvm/LeanVmConstraints.sol";
import { LeanVmExecutionClaims } from "../src/leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "../src/leanvm/LeanVmWhirRounds.sol";

/// A valid proof is accepted under one program only, apart from lower proof-of-work bits, and
/// only with proof offsets that both contracts read alike. Before these checks every change
/// below, of a value the verification does not otherwise read, returned a second program
/// identifier for the same proof.
contract ProgramCanonicalTest is Test {
    uint256 private constant MODULUS = 2_130_706_433;

    Verifier private verifier;
    bytes private data;
    Verifier.Program private program;
    Verifier.Proof private proof;

    function setUp() external {
        verifier = new Verifier(
            new LeanVmExecutionClaims(new LeanVmConstraints()), new LeanVmWhirRounds()
        );
        data = vm.readFileBinary("testdata/xmss_terminal/calldata.bin");
        (program, proof) = this.decode(data);
    }

    function decode(bytes calldata input)
        external
        pure
        returns (Verifier.Program memory, Verifier.Proof memory)
    {
        return abi.decode(input[4:], (Verifier.Program, Verifier.Proof));
    }

    function rejects(Verifier.Program memory changed, bytes memory reason) private {
        vm.expectRevert(reason);
        verifier.verify(changed, proof);
    }

    function testFixtureIsAccepted() external view {
        assertEq(verifier.verify(program, proof), keccak256(abi.encode(program)));
    }

    function testFinalRoundFields() external {
        Verifier.Program memory changed = program;
        changed.root.whir.finalRound.ood += 1;
        rejects(changed, "WHIR_CONFIG");
        changed = program;
        changed.root.whir.finalRound.foldingPow = 1;
        rejects(changed, "WHIR_CONFIG");
    }

    function testDomainSizeLowBits() external {
        Verifier.Program memory changed = program;
        changed.root.whir.finalRound.domainSize += 1;
        rejects(changed, "WHIR_CONFIG");
        for (uint256 i; i < program.root.whir.rounds.length; ++i) {
            changed = program;
            changed.root.whir
                .rounds[i].domainSize += (uint256(1) << changed.root.whir.rounds[i].fold) - 1;
            rejects(changed, "WHIR_CONFIG");
        }
    }

    function testGeneratorAboveModulus() external {
        Verifier.Program memory changed = program;
        changed.root.whir.finalRound.generator += MODULUS;
        rejects(changed, "WHIR_CONFIG");
        for (uint256 i; i < program.root.whir.rounds.length; ++i) {
            changed = program;
            changed.root.whir.rounds[i].generator += MODULUS;
            rejects(changed, "WHIR_CONFIG");
        }
    }

    function testBytecodeLog() external {
        Verifier.Program memory changed = program;
        changed.root.bytecodeLog -= 1;
        rejects(changed, "TWO_COMMITMENT_LAYOUT");
    }

    /// A negative offset of a proof member: each of the four is rejected before the call to
    /// the claims contract, which would decode it from other bytes than `verify` does.
    function testNegativeProofOffset() external view {
        bytes memory input = data;
        // Where the proof starts in the calldata, and that word's address in `input`.
        uint256 start;
        uint256 head;
        assembly ("memory-safe") {
            start := add(4, mload(add(input, 68)))
            head := add(add(input, 32), start)
        }
        uint256[4] memory slots = [uint256(0), 0x20, 0x140, 0x180];
        for (uint256 i; i < 4; ++i) {
            // 32, 64 and 96 bytes before the calldata.
            for (uint256 back = 32; back <= 96; back += 32) {
                uint256 slot = head + slots[i];
                uint256 saved;
                assembly ("memory-safe") {
                    saved := mload(slot)
                    mstore(slot, sub(0, add(start, back)))
                }
                (bool ok, bytes memory out) = address(verifier).staticcall(input);
                assertFalse(ok, "negative offset accepted");
                assertEq(out, abi.encodeWithSignature("Error(string)", "PROOF_OFFSET"));
                assembly ("memory-safe") {
                    mstore(slot, saved)
                }
            }
        }
        (bool valid,) = address(verifier).staticcall(input);
        assertTrue(valid, "restored calldata");
    }
}
