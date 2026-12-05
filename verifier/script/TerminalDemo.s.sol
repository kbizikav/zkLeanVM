// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { Script } from "forge-std/Script.sol";
import { TerminalDemo } from "../src/TerminalDemo.sol";
import { LeanVmConstraints } from "../src/leanvm/LeanVmConstraints.sol";
import { LeanVmExecutionClaims } from "../src/leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "../src/leanvm/LeanVmWhirRounds.sol";

/// Deploys the verifier of the demo and the three contracts it runs in: four transactions.
/// One deployment serves every program.
/// FOUNDRY_PROFILE=deploy forge script script/TerminalDemo.s.sol:Deploy --rpc-url <rpc> --private-key <key> --broadcast
contract Deploy is Script {
    function run() external returns (TerminalDemo demo) {
        vm.startBroadcast();
        demo = new TerminalDemo(
            new LeanVmExecutionClaims(new LeanVmConstraints()), new LeanVmWhirRounds()
        );
        vm.stopBroadcast();
    }
}
