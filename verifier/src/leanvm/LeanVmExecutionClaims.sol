// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { LeanVmGroupedExecution as Grouped } from "./LeanVmGroupedExecution.sol";
import { LeanVmTwoCommitmentExecution as Core } from "./LeanVmTwoCommitmentExecution.sol";
import { ILeanVmConstraints } from "./ILeanVmCallees.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";
import { ILeanVmExecutionClaims } from "./ILeanVmTerminal.sol";
import { LeanVmGroupedTerminalVerifier as Terminal } from "./LeanVmGroupedTerminalVerifier.sol";

/// @dev The first part of the grouped terminal verification, deployed apart from the terminal
/// verifier so that each contract fits the code size limit. Independent of the proved program:
/// the caller passes the program and the proof, the arguments of the terminal `verify`.
contract LeanVmExecutionClaims is ILeanVmExecutionClaims {
    uint256 internal constant PUBLIC_MEMORY_OFFSET = 4096;
    uint256 internal constant PUBLIC_MEMORY_LENGTH = 256;
    uint256 internal constant MODULUS = 2_130_706_433;

    ILeanVmConstraints internal immutable CONSTRAINTS;

    constructor(ILeanVmConstraints constraints) {
        CONSTRAINTS = constraints;
    }

    function flattenClaim(uint256[] calldata point, uint256 value)
        internal
        pure
        returns (uint256[] memory fields)
    {
        uint256 count = (point.length + 1) * 5;
        fields = new uint256[]((count + 7) & ~uint256(7));
        // i <= point.length < 2^64 (calldata), so ++i cannot wrap, and point is read only for
        // i < point.length.
        for (uint256 i; i <= point.length;) {
            uint256 element = value;
            if (i != point.length) {
                assembly ("memory-safe") { element := calldataload(add(point.offset, shl(5, i))) }
            }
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
            unchecked {
                ++i;
            }
        }
    }

    function publicNodeInfo(Terminal.Proof calldata proof, uint256[8] calldata capacity)
        internal
        pure
        returns (uint256[] memory info)
    {
        uint256[] memory spark = flattenClaim(proof.sparkPoint, proof.sparkValue);
        uint256[] memory lift = flattenClaim(proof.liftPoint, proof.liftValue);
        info = new uint256[](24 + spark.length + lift.length);
        info[0] = 1_313_817_649;
        info[1] = 2;
        uint256 pos = 8;
        // info has 8 + lift + 8 + spark + 8 slots, filled in that order, so at < info.length
        // at every write and the loop indices stay below their own array's length.
        unchecked {
            for (uint256 i; i < lift.length; ++i) {
                U.put(info, pos++, U.get(lift, i));
            }
            for (uint256 i; i < 8; ++i) {
                U.put(info, pos++, capacity[i]);
            }
            for (uint256 i; i < spark.length; ++i) {
                U.put(info, pos++, U.get(spark, i));
            }
            for (uint256 i; i < 8; ++i) {
                require(proof.applicationRoot[i] < MODULUS, "PUBLIC_INPUT_RANGE");
                U.put(info, pos++, proof.applicationRoot[i]);
            }
        }
        require(pos == info.length, "PUBLIC_MEMORY_LAYOUT");
    }

    /// @dev The terminal verifier forwards its own calldata here, so `program` and `proof` are
    /// decoded from the very bytes `verify` received. Checks the carried claims and the public
    /// input, then runs `Grouped.claim` on them.
    function claimProof(Terminal.Program calldata program, Terminal.Proof calldata proof)
        external
        view
        returns (Grouped.Claimed memory claimed)
    {
        require(
            proof.sparkPoint.length == program.fixedPrograms.programDimensions[0]
                && proof.liftPoint.length == program.fixedPrograms.programDimensions[1],
            "CARRIED_CLAIM_DIM"
        );
        uint256[] memory info = publicNodeInfo(proof, program.liftedCapacity);
        require(info.length == PUBLIC_MEMORY_LENGTH, "PUBLIC_MEMORY_PROFILE");
        claimed = Grouped.claim(
            proof.transcript,
            proof.applicationRoot,
            program.root,
            proof.rootValue,
            info,
            PUBLIC_MEMORY_OFFSET,
            program.fixedPrograms,
            Core.FixedProgramClaims({
                sparkPoint: proof.sparkPoint,
                sparkValue: proof.sparkValue,
                liftPoint: proof.liftPoint,
                liftValue: proof.liftValue
            }),
            CONSTRAINTS
        );
        // Return the transcript's pending input, not the spare capacity of its buffer: the
        // challenger reads only `inputLen` bytes and grows the buffer whenever an append needs
        // more room, so capacity changes gas only.
        bytes memory buffer = claimed.state.challenger.inputBuffer;
        uint256 used = claimed.state.challenger.inputLen;
        assembly ("memory-safe") {
            let rounded := and(add(used, 31), not(31))
            if lt(rounded, mload(buffer)) { mstore(buffer, rounded) }
        }
        returnClaimed(claimed);
    }

    /// @dev Returns `claimed` in its canonical ABI encoding, written by copying each array and
    /// `bytes` whole rather than through solc's element-wise encoder. Does not return.
    function returnClaimed(Grouped.Claimed memory claimed) private pure {
        assembly ("memory-safe") {
            // Appends array `a` (length word and elements) at `at`; returns the next free byte.
            function put(at, a) -> next {
                let size := add(0x20, shl(5, mload(a)))
                mcopy(at, a, size)
                next := add(at, size)
            }
            // Appends Statement `s` {variables, point, selectors, values, isNext} at `at`.
            function statement(at, s) -> next {
                mstore(at, mload(s))
                mstore(add(at, 0x80), mload(add(s, 0x80)))
                next := add(at, 0xa0)
                for { let i := 0x20 } lt(i, 0x80) { i := add(i, 0x20) } {
                    mstore(add(at, i), sub(next, at))
                    next := put(next, mload(add(s, i)))
                }
            }
            let r := mload(0x40)
            mstore(r, 0x20)
            let t := add(r, 0x20)
            let at := add(t, 0x3c0)
            // State {challenger, offset}; challenger {inputBuffer, inputLen, outputBlock, outputIndex}
            let state := mload(claimed)
            let challenger := mload(state)
            mstore(t, sub(at, t))
            mstore(at, 0x40)
            mstore(add(at, 0x20), mload(add(state, 0x20)))
            at := add(at, 0x40)
            mstore(at, 0x80)
            mcopy(add(at, 0x20), add(challenger, 0x20), 0x60)
            let buffer := mload(challenger)
            let size := add(0x20, and(add(mload(buffer), 31), not(31)))
            mcopy(add(at, 0x80), buffer, size)
            at := add(add(at, 0x80), size)
            // roots[3], then Layout: four static arrays (5, 5, 5, 3 words) and four words
            mcopy(add(t, 0x20), mload(add(claimed, 0x20)), 0x60)
            let l := mload(add(claimed, 0x40))
            mcopy(add(t, 0x80), mload(l), 0xa0)
            mcopy(add(t, 0x120), mload(add(l, 0x20)), 0xa0)
            mcopy(add(t, 0x1c0), mload(add(l, 0x40)), 0xa0)
            mcopy(add(t, 0x260), mload(add(l, 0x60)), 0x60)
            mcopy(add(t, 0x2c0), add(l, 0x80), 0x80)
            // Claims {uint256[][5] values, uint256[][5] points}
            mstore(add(t, 0x340), sub(at, t))
            let claims := mload(add(claimed, 0x60))
            let tuple := at
            at := add(at, 0x40)
            for { let k := 0 } lt(k, 0x40) { k := add(k, 0x20) } {
                mstore(add(tuple, k), sub(at, tuple))
                let group := at
                let arrays := mload(add(claims, k))
                at := add(at, 0xa0)
                for { let i := 0 } lt(i, 0xa0) { i := add(i, 0x20) } {
                    mstore(add(group, i), sub(at, group))
                    at := put(at, mload(add(arrays, i)))
                }
            }
            // beta, publicStatement, regionStatement
            mstore(add(t, 0x360), sub(at, t))
            at := put(at, mload(add(claimed, 0x80)))
            mstore(add(t, 0x380), sub(at, t))
            at := statement(at, mload(add(claimed, 0xa0)))
            mstore(add(t, 0x3a0), sub(at, t))
            at := statement(at, mload(add(claimed, 0xc0)))
            return(r, sub(at, r))
        }
    }
}
