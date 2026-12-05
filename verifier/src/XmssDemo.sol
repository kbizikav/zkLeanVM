// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { XmssTerminal } from "./leanvm/generated/XmssTerminal.sol";

/// Entry point of the browser demo: verifies a proof of XMSS signature aggregation and logs it.
contract XmssDemo is XmssTerminal {
    /// `applicationRoot` is the Poseidon digest that commits to the signers' public keys, the
    /// message and the slot.
    event Aggregated(address indexed sender, uint256[8] applicationRoot);

    function submit(Proof calldata proof) external {
        // ponytail: the external self-call copies the proof once more (under 1% of the gas);
        // make verifyGroupedLogupV1 public to call it internally if that ever matters.
        require(this.verifyGroupedLogupV1(proof), "invalid proof");
        emit Aggregated(msg.sender, proof.applicationRoot);
    }
}
