// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { LeanVmGroupedLogUp as Grouped } from "./LeanVmGroupedLogUp.sol";
import { LeanVmTranscript as Transcript } from "./LeanVmTranscript.sol";
import { LeanVmWhir as Whir } from "./LeanVmWhir.sol";

/// @dev The external functions of the two contracts that `LeanVmGroupedExecution` calls. The
/// callers import these instead of the contract sources, so that no deployed contract's source
/// imports another's and each can be compiled with settings of its own.
interface ILeanVmConstraints {
    function evaluate(
        Grouped.Layout calldata layout,
        Grouped.Claims calldata claims,
        Grouped.Challenges calldata challenges,
        uint256[] calldata point
    ) external pure returns (uint256);
}

interface ILeanVmWhirRounds {
    function verify(
        bytes calldata transcript,
        bytes calldata openings,
        Transcript.State calldata state,
        Whir.Config calldata config,
        bytes32[3] calldata roots,
        uint256 target,
        uint256 polynomialRandomness
    ) external pure returns (Whir.Reduced memory);
}
