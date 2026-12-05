// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { LeanVmGroupedExecution as Grouped } from "./LeanVmGroupedExecution.sol";
import { LeanVmTwoCommitmentExecution as Core } from "./LeanVmTwoCommitmentExecution.sol";
import { LeanVmConstraints } from "./LeanVmConstraints.sol";

/// @dev The first part of the grouped terminal verification, deployed apart from the terminal
/// verifier so that each contract fits the code size limit. Independent of the proved program:
/// the caller passes its configuration and public inputs.
contract LeanVmExecutionClaims {
    LeanVmConstraints internal immutable CONSTRAINTS;

    constructor(LeanVmConstraints constraints) {
        CONSTRAINTS = constraints;
    }

    function claim(
        bytes calldata transcript,
        uint256[8] calldata publicInput,
        Core.Config calldata config,
        uint256 fixedBytecodeValue,
        uint256[] calldata publicMemory,
        uint256 publicMemoryOffset,
        Core.TwoCommitmentConfig calldata fixedConfig,
        Core.FixedProgramClaims calldata fixedClaims
    ) external view returns (Grouped.Claimed memory) {
        return Grouped.claim(
            transcript,
            publicInput,
            config,
            fixedBytecodeValue,
            publicMemory,
            publicMemoryOffset,
            fixedConfig,
            fixedClaims,
            CONSTRAINTS
        );
    }
}
