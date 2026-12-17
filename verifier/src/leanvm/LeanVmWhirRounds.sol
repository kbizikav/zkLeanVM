// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { LeanVmTranscript as Transcript } from "./LeanVmTranscript.sol";
import { LeanVmWhir as Whir } from "./LeanVmWhir.sol";
import { ILeanVmWhirRounds } from "./ILeanVmCallees.sol";

/// @dev The sumcheck and query rounds of a three-commitment WHIR opening, deployed apart from
/// the terminal verifier so that each contract fits the code size limit. Pure and independent
/// of the proved program: the caller passes its WHIR configuration and transcript state.
contract LeanVmWhirRounds is ILeanVmWhirRounds {
    function verify(
        bytes calldata transcript,
        bytes calldata openings,
        Transcript.State calldata state,
        Whir.Config calldata config,
        bytes32[3] calldata roots,
        uint256 target,
        uint256 polynomialRandomness
    ) external pure returns (Whir.Reduced memory) {
        return Whir.threeCommitmentRounds(
            state, transcript, openings, config, roots, target, polynomialRandomness
        );
    }
}
