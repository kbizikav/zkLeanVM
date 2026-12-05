// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { LeanVmGroupedTerminalVerifier } from "./leanvm/LeanVmGroupedTerminalVerifier.sol";
import { LeanVmExecutionClaims } from "./leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "./leanvm/LeanVmWhirRounds.sol";

/// Entry point of the browser demo: verifies a terminal proof of any program and logs what was
/// proved. For XMSS aggregation, `applicationRoot` is the Poseidon digest that commits to the
/// signers' public keys, the message and the slot.
contract TerminalDemo is LeanVmGroupedTerminalVerifier {
    event Verified(address indexed sender, bytes32 indexed programId, uint256[8] applicationRoot);

    constructor(LeanVmExecutionClaims executionClaims, LeanVmWhirRounds whirRounds)
        LeanVmGroupedTerminalVerifier(executionClaims, whirRounds)
    { }

    function submit(Program calldata program, Proof calldata proof) external {
        emit Verified(msg.sender, verify(program, proof), proof.applicationRoot);
    }
}
