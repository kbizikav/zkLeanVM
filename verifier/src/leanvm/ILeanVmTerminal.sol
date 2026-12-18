// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { LeanVmGroupedExecution as Grouped } from "./LeanVmGroupedExecution.sol";
import { LeanVmGroupedTerminalVerifier as Terminal } from "./LeanVmGroupedTerminalVerifier.sol";

/// @dev The external function of `LeanVmExecutionClaims` that the terminal verifier calls. The
/// verifier imports this instead of the contract source, so that no deployed contract's source
/// imports another deployed contract's source (this file imports the verifier only for the
/// types of its arguments) and each can be compiled with settings of its own.
interface ILeanVmExecutionClaims {
    function claimProof(Terminal.Program calldata program, Terminal.Proof calldata proof)
        external
        view
        returns (Grouped.Claimed memory claimed);
}
