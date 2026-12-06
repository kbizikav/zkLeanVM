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

/// The proof of a zERC20 exit, as `xmss-terminal zerc20` of prover/ wrote it: the same verifier
/// accepts it, and what it proves is the exit's statement.
contract Zerc20ExitTest is Test {
    string private constant DATA = "testdata/zerc20_exit/";

    function decode(bytes calldata data)
        external
        pure
        returns (Verifier.Program memory, Verifier.Proof memory)
    {
        return abi.decode(data[4:], (Verifier.Program, Verifier.Proof));
    }

    function testExit() external {
        TerminalDemo demo = new TerminalDemo(
            new LeanVmExecutionClaims(new LeanVmConstraints()), new LeanVmWhirRounds()
        );
        bytes memory data = vm.readFileBinary(string.concat(DATA, "calldata.bin"));
        (Verifier.Program memory program, Verifier.Proof memory proof) = this.decode(data);

        uint256 gas = gasleft();
        (bool ok, bytes memory out) = address(demo).staticcall(data);
        gas -= gasleft();
        assertTrue(ok, "valid proof");
        assertEq(abi.decode(out, (bytes32)), keccak256(abi.encode(program)));
        console2.log("zERC20 exit programId");
        console2.logBytes32(abi.decode(out, (bytes32)));
        console2.log("gas of verify", gas);
        console2.log("calldata bytes", data.length);

        // H(node domain, exit statement, exit statement), computed by the prover: a contract
        // will compute it from the withdrawals it pays.
        uint256[8] memory root = abi.decode(
            vm.readFileBinary(string.concat(DATA, "application_root.abi")), (uint256[8])
        );
        for (uint256 i; i < 8; ++i) {
            assertEq(proof.applicationRoot[i], root[i]);
        }

        proof.applicationRoot[0] ^= 1;
        vm.expectRevert();
        demo.verify(program, proof);
    }
}
