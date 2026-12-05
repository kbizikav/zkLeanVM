// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { LeanVmTwoCommitmentExecution as Execution } from "./LeanVmTwoCommitmentExecution.sol";
import { LeanVmGroupedExecution as Grouped } from "./LeanVmGroupedExecution.sol";
import { LeanVmExecutionClaims } from "./LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "./LeanVmWhirRounds.sol";

/// @dev Experimental terminal grouped LogUp verifier. The program a proof is checked against is
/// an argument, so one deployment serves every program and WHIR profile.
contract LeanVmGroupedTerminalVerifier {
    uint256 internal constant PUBLIC_MEMORY_OFFSET = 4096;
    uint256 internal constant PUBLIC_MEMORY_LENGTH = 256;
    uint256 internal constant MODULUS = 2_130_706_433;

    /// @dev Two parts of the verification that live in contracts of their own. They hold
    /// nothing specific to a program, so any deployment of them serves.
    LeanVmExecutionClaims internal immutable EXECUTION_CLAIMS;
    LeanVmWhirRounds internal immutable WHIR_ROUNDS;

    constructor(LeanVmExecutionClaims executionClaims, LeanVmWhirRounds whirRounds) {
        EXECUTION_CLAIMS = executionClaims;
        WHIR_ROUNDS = whirRounds;
    }

    struct Proof {
        bytes transcript;
        bytes openings;
        uint256[8] applicationRoot;
        uint256[] sparkPoint;
        uint256 sparkValue;
        uint256[] liftPoint;
        uint256 liftValue;
        uint256 rootValue;
    }

    /// @dev What a proof is checked against, the verifying key: the execution profile with its
    /// WHIR parameters, the commitment to the three fixed programs and their layout, and the
    /// lifted verifier capacity. It decides both what was proved and how securely.
    struct Program {
        Execution.Config root;
        Execution.TwoCommitmentConfig fixedPrograms;
        uint256[8] liftedCapacity;
    }

    function flattenClaim(uint256[] memory point, uint256 value)
        internal
        pure
        returns (uint256[] memory fields)
    {
        uint256 count = (point.length + 1) * 5;
        fields = new uint256[]((count + 7) & ~uint256(7));
        for (uint256 i; i <= point.length; ++i) {
            uint256 element = i == point.length ? value : point[i];
            EF.validatePacked(element);
            // The allocation contains at least five fields for every point/value.
            assembly ("memory-safe") {
                let destination := add(add(fields, 32), mul(i, 160))
                mstore(destination, shr(224, element))
                mstore(add(destination, 32), and(shr(192, element), 0xffffffff))
                mstore(add(destination, 64), and(shr(160, element), 0xffffffff))
                mstore(add(destination, 96), and(shr(128, element), 0xffffffff))
                mstore(add(destination, 128), and(shr(96, element), 0xffffffff))
            }
        }
    }

    function publicNodeInfo(Proof calldata proof, uint256[8] memory capacity)
        internal
        pure
        returns (uint256[] memory info)
    {
        uint256[] memory spark = flattenClaim(proof.sparkPoint, proof.sparkValue);
        uint256[] memory lift = flattenClaim(proof.liftPoint, proof.liftValue);
        info = new uint256[](24 + spark.length + lift.length);
        info[0] = 1_313_817_649;
        info[1] = 2;
        uint256 at = 8;
        for (uint256 i; i < lift.length; ++i) {
            info[at++] = lift[i];
        }
        for (uint256 i; i < 8; ++i) {
            info[at++] = capacity[i];
        }
        for (uint256 i; i < spark.length; ++i) {
            info[at++] = spark[i];
        }
        for (uint256 i; i < 8; ++i) {
            require(proof.applicationRoot[i] < MODULUS, "PUBLIC_INPUT_RANGE");
            info[at++] = proof.applicationRoot[i];
        }
        require(at == info.length, "PUBLIC_MEMORY_LAYOUT");
    }

    /// @notice Reverts unless `proof` is a valid terminal proof of `program`; returns the
    /// identifier of `program`.
    /// @dev A valid proof of a program nobody vetted proves nothing: the program also carries
    /// the WHIR parameters, down to a single query. Compare the identifier with the expected
    /// one, as well as `proof.applicationRoot`.
    function verify(Program calldata pinned, Proof calldata proof)
        public
        view
        returns (bytes32 programId)
    {
        Program memory program = pinned;
        require(
            proof.sparkPoint.length == program.fixedPrograms.programDimensions[0]
                && proof.liftPoint.length == program.fixedPrograms.programDimensions[1],
            "CARRIED_CLAIM_DIM"
        );
        uint256[] memory info = publicNodeInfo(proof, program.liftedCapacity);
        require(info.length == PUBLIC_MEMORY_LENGTH, "PUBLIC_MEMORY_PROFILE");
        Execution.FixedProgramClaims memory claims = Execution.FixedProgramClaims({
            sparkPoint: proof.sparkPoint,
            sparkValue: proof.sparkValue,
            liftPoint: proof.liftPoint,
            liftValue: proof.liftValue
        });
        Grouped.Claimed memory claimed = EXECUTION_CLAIMS.claim(
            proof.transcript,
            proof.applicationRoot,
            program.root,
            proof.rootValue,
            info,
            PUBLIC_MEMORY_OFFSET,
            program.fixedPrograms,
            claims
        );
        Grouped.open(
            proof.transcript,
            proof.openings,
            program.root,
            program.fixedPrograms,
            claims,
            claimed,
            WHIR_ROUNDS
        );
        // Of the canonical encoding, whatever offsets the calldata used.
        return keccak256(abi.encode(program));
    }
}
