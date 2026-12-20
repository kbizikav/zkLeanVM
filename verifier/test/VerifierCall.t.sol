// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { Test } from "forge-std/Test.sol";
import {
    LeanVmGroupedTerminalVerifier as Verifier
} from "../src/leanvm/LeanVmGroupedTerminalVerifier.sol";
import { LeanVmConstraints } from "../src/leanvm/LeanVmConstraints.sol";
import { LeanVmExecutionClaims } from "../src/leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "../src/leanvm/LeanVmWhirRounds.sol";

contract WithContext is Verifier {
    constructor()
        Verifier(new LeanVmExecutionClaims(new LeanVmConstraints()), new LeanVmWhirRounds())
    { }

    function verifyFor(uint256 id, Program calldata program, Proof calldata proof)
        external
        view
        returns (bytes32)
    {
        require(id == 1);
        return verify(program, proof);
    }
}

contract VerifierCallTest is Test {
    function testVerifyWithContext() external {
        WithContext v = new WithContext();
        string memory fixture = "testdata/leanvm_terminal/GroupedLogupKeccakPow28T6/";
        Verifier.Program memory program = abi.decode(
            vm.readFileBinary(string.concat(fixture, "program.abi")), (Verifier.Program)
        );
        Verifier.Proof memory proof =
            abi.decode(vm.readFileBinary(string.concat(fixture, "proof.abi")), (Verifier.Proof));
        bytes32 expected = v.verify(program, proof);
        assertEq(keccak256(abi.encode(program)), expected);
        assertEq(v.verifyFor(1, program, proof), expected);
    }
}
