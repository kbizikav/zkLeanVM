// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { Test } from "forge-std/Test.sol";
import { XmssTerminal } from "../src/leanvm/generated/XmssTerminal.sol";
import { XmssDemo } from "../src/XmssDemo.sol";

/// A terminal proof of XMSS signature aggregation, produced by prover/ rather than upstream.
contract XmssTerminalTest is Test {
    function testAggregationProof() external {
        XmssTerminal verifier = new XmssTerminal();
        bytes memory data = vm.readFileBinary("testdata/xmss_terminal/calldata.bin");
        (bool ok, bytes memory out) = address(verifier).staticcall(data);
        assertTrue(ok && abi.decode(out, (bool)), "valid proof");

        // Calldata is selector, offset word, 480-byte head, length word, then the transcript.
        data[4 + 32 + 480 + 32 + 152] ^= 0x01;
        (ok,) = address(verifier).staticcall(data);
        assertFalse(ok, "corrupted transcript");
    }

    /// The demo entry point takes the same proof and logs its application root.
    function testDemoSubmit() external {
        XmssDemo demo = new XmssDemo();
        bytes memory data = vm.readFileBinary("testdata/xmss_terminal/calldata.bin");
        bytes4 selector = XmssDemo.submit.selector;
        for (uint256 i; i < 4; ++i) {
            data[i] = selector[i];
        }
        vm.recordLogs();
        (bool ok,) = address(demo).call(data);
        assertTrue(ok, "valid proof");
        assertEq(vm.getRecordedLogs()[0].topics[0], XmssDemo.Aggregated.selector);

        data[4 + 32 + 480 + 32 + 152] ^= 0x01;
        (ok,) = address(demo).call(data);
        assertFalse(ok, "corrupted transcript");
    }
}
