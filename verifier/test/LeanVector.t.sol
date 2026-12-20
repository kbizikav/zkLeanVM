// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { Test } from "forge-std/Test.sol";
import { TerminalDemo } from "../script/TerminalDemo.sol";
import { LeanVmConstraints } from "../src/leanvm/LeanVmConstraints.sol";
import { LeanVmExecutionClaims } from "../src/leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "../src/leanvm/LeanVmWhirRounds.sol";

/// The proof that formalization/'s terminal verifier is run on (formalization/check-all.sh vectors writes it
/// with terminal's dump_node_vector_for_lean): this verifier accepts it too, and not with a
/// byte of it changed. Nothing is checked when the file is not there.
contract LeanVectorTest is Test {
    string private constant PATH = "testdata/lean_node/calldata.bin";

    function testLeanVector() external {
        if (!vm.exists(PATH)) return;
        TerminalDemo demo = new TerminalDemo(
            new LeanVmExecutionClaims(new LeanVmConstraints()), new LeanVmWhirRounds()
        );
        bytes memory data = vm.readFileBinary(PATH);
        assertEq(bytes4(data), demo.verify.selector);
        (bool ok,) = address(demo).staticcall(data);
        assertTrue(ok, "the proof the Lean verifier accepts");
        data[data.length / 2] ^= 0x01;
        (ok,) = address(demo).staticcall(data);
        assertFalse(ok, "a changed proof");
    }
}
