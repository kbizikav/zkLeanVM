// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { LeanVmGroupedTerminalVerifier } from "../src/leanvm/LeanVmGroupedTerminalVerifier.sol";
import { ILeanVmExecutionClaims } from "../src/leanvm/ILeanVmTerminal.sol";
import { ILeanVmWhirRounds } from "../src/leanvm/ILeanVmCallees.sol";

/// Entry point of the browser demo: verifies a terminal proof of any program and logs what was
/// proved. For XMSS aggregation, `applicationRoot` is the Poseidon digest that commits to the
/// signers' public keys, the message and the slot.
///
/// A demo, not part of the verifier and not for production: it accepts any program, so the
/// event says nothing until its reader checks `programId`, and `sender` is only whoever sent
/// the transaction, which anyone can do with a copy of the proof.
contract TerminalDemo is LeanVmGroupedTerminalVerifier {
    event Verified(address indexed sender, bytes32 indexed programId, uint256[8] applicationRoot);

    constructor(ILeanVmExecutionClaims executionClaims, ILeanVmWhirRounds whirRounds)
        LeanVmGroupedTerminalVerifier(executionClaims, whirRounds)
    { }

    function submit(Program calldata program, Proof calldata proof) external {
        emit Verified(msg.sender, verify(program, proof), proof.applicationRoot);
    }
}
