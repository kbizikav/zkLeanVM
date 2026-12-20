// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { LeanVmTwoCommitmentExecution as Execution } from "./LeanVmTwoCommitmentExecution.sol";
import { LeanVmGroupedExecution as Grouped } from "./LeanVmGroupedExecution.sol";
import { ILeanVmExecutionClaims } from "./ILeanVmTerminal.sol";
import { ILeanVmWhirRounds } from "./ILeanVmCallees.sol";

/// @dev Experimental terminal grouped LogUp verifier. The program a proof is checked against is
/// an argument, so one deployment serves every program and WHIR profile.
contract LeanVmGroupedTerminalVerifier {
    /// @dev Two parts of the verification that live in contracts of their own. They hold
    /// nothing specific to a program, so any deployment of them serves.
    ILeanVmExecutionClaims internal immutable EXECUTION_CLAIMS;
    ILeanVmWhirRounds internal immutable WHIR_ROUNDS;

    constructor(ILeanVmExecutionClaims executionClaims, ILeanVmWhirRounds whirRounds) {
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

    /// @dev Internal calls to verify can have a different outer ABI. Reuse the calldata
    /// behind a fresh tuple head so its two offsets always refer to the actual arguments.
    /// The returned `Claimed` is decoded in place: its ABI encoding (from the encoder in
    /// EXECUTION_CLAIMS) already lays out every array, `bytes` and static array as memory does,
    /// so the returndata is copied once and each offset is turned into a pointer where it lies.
    /// Only the `Claimed` and `Layout` heads, whose memory form differs, are allocated.
    function claimProof(Program calldata pinned, Proof calldata proof)
        private
        view
        returns (Grouped.Claimed memory claimed)
    {
        address target = address(EXECUTION_CLAIMS);
        bytes4 selector = ILeanVmExecutionClaims.claimProof.selector;
        assembly ("memory-safe") {
            let raw := mload(0x40)
            mstore(raw, selector)
            mstore(add(raw, 4), add(64, pinned))
            mstore(add(raw, 36), add(64, proof))
            calldatacopy(add(raw, 68), 0, calldatasize())
            if iszero(staticcall(gas(), target, raw, add(68, calldatasize()), 0, 0)) {
                returndatacopy(raw, 0, returndatasize())
                revert(raw, returndatasize())
            }
            // The head alone of the encoding is 31 words; also rejects a target without code.
            if lt(returndatasize(), 0x3e0) { revert(0, 0) }
            returndatacopy(raw, 0, returndatasize())
            claimed := add(raw, and(add(returndatasize(), 31), not(31)))
            let layout := add(claimed, 0xe0)
            mstore(0x40, add(layout, 0x100))
            // Claimed head: state, roots[3], layout (22 words), claims, beta, two statements.
            let t := add(raw, mload(raw))
            // State {challenger, offset}; challenger {inputBuffer, inputLen, outputBlock, ...}.
            let state := add(t, mload(t))
            let challenger := add(state, mload(state))
            mstore(state, challenger)
            mstore(challenger, add(challenger, mload(challenger)))
            mstore(claimed, state)
            mstore(add(claimed, 0x20), add(t, 0x20))
            mstore(layout, add(t, 0x80))
            mstore(add(layout, 0x20), add(t, 0x120))
            mstore(add(layout, 0x40), add(t, 0x1c0))
            mstore(add(layout, 0x60), add(t, 0x260))
            mstore(add(layout, 0x80), mload(add(t, 0x2c0)))
            mstore(add(layout, 0xa0), mload(add(t, 0x2e0)))
            mstore(add(layout, 0xc0), mload(add(t, 0x300)))
            mstore(add(layout, 0xe0), mload(add(t, 0x320)))
            mstore(add(claimed, 0x40), layout)
            // Claims {uint256[][5] values, uint256[][5] points}.
            let claims := add(t, mload(add(t, 0x340)))
            for { let k := 0 } lt(k, 0x40) { k := add(k, 0x20) } {
                let group := add(claims, mload(add(claims, k)))
                mstore(add(claims, k), group)
                for { let i := 0 } lt(i, 0xa0) { i := add(i, 0x20) } {
                    mstore(add(group, i), add(group, mload(add(group, i))))
                }
            }
            mstore(add(claimed, 0x60), claims)
            mstore(add(claimed, 0x80), add(t, mload(add(t, 0x360))))
            // Statement {variables, point, selectors, values, isNext}.
            for { let k := 0 } lt(k, 0x40) { k := add(k, 0x20) } {
                let statement := add(t, mload(add(add(t, 0x380), k)))
                for { let i := 0x20 } lt(i, 0x80) { i := add(i, 0x20) } {
                    mstore(add(statement, i), add(statement, mload(add(statement, i))))
                }
                mstore(add(add(claimed, 0xa0), k), statement)
            }
        }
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
        // The offsets of `transcript`, `openings`, `sparkPoint` and `liftPoint`. solc reads the
        // offset of a member of a calldata struct as a signed number, so a negative one is
        // accepted. It can name bytes before the calldata, where `verify` reads an empty array
        // and, behind the head `claimProof` prepends, EXECUTION_CLAIMS reads that head. (The
        // offsets inside `pinned` are checked by the copy to memory above.)
        uint256 offsets;
        assembly ("memory-safe") {
            offsets := or(
                or(calldataload(proof), calldataload(add(proof, 0x20))),
                or(calldataload(add(proof, 0x140)), calldataload(add(proof, 0x180)))
            )
        }
        require(offsets < 1 << 64, "PROOF_OFFSET");
        Grouped.Claimed memory claimed = claimProof(pinned, proof);
        Execution.FixedProgramClaims memory claims = Execution.FixedProgramClaims({
            sparkPoint: proof.sparkPoint,
            sparkValue: proof.sparkValue,
            liftPoint: proof.liftPoint,
            liftValue: proof.liftValue
        });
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
