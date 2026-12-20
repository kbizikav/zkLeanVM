// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { Script } from "forge-std/Script.sol";

/// Deploys the verifier of the demo and the three contracts it runs in: four transactions.
/// One deployment serves every program.
///
/// The deployable bytecode is built by the `deploy` profile, which compiles each contract with its
/// own optimizer runs and leaves scripts and tests out of the job. This script therefore runs
/// under the default profile and deploys the creation code it reads from `out-deploy`:
///
///   FOUNDRY_PROFILE=deploy forge build
///   forge script script/TerminalDemo.s.sol:Deploy --rpc-url <rpc> --private-key <key> --broadcast
contract Deploy is Script {
    function run() external returns (address demo) {
        vm.startBroadcast();
        address constraints = _create("LeanVmConstraints", "");
        address claims = _create("LeanVmExecutionClaims", abi.encode(constraints));
        address whirRounds = _create("LeanVmWhirRounds", "");
        demo = _create("TerminalDemo", abi.encode(claims, whirRounds));
        vm.stopBroadcast();
    }

    /// @dev `name`'s creation code as the deploy profile built it, followed by `arguments`.
    function _create(string memory name, bytes memory arguments)
        internal
        returns (address created)
    {
        bytes memory code = abi.encodePacked(
            vm.getCode(string.concat("out-deploy/", name, ".sol/", name, ".json")), arguments
        );
        assembly ("memory-safe") {
            created := create(0, add(code, 0x20), mload(code))
        }
        require(created != address(0), "DEPLOY_FAILED");
    }
}
