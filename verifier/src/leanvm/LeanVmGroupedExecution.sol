// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { LeanVmTranscript as Transcript } from "./LeanVmTranscript.sol";
import { LeanVmPolynomial as Poly } from "./LeanVmPolynomial.sol";
import { LeanVmPackedPolynomial as PackedPoly } from "./LeanVmPackedPolynomial.sol";
import { LeanVmWhir as Whir } from "./LeanVmWhir.sol";
import { LeanVmGroupedLogUp as Grouped } from "./LeanVmGroupedLogUp.sol";
import { LeanVmTwoCommitmentExecution as Core } from "./LeanVmTwoCommitmentExecution.sol";
import { ILeanVmConstraints, ILeanVmWhirRounds } from "./ILeanVmCallees.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";

/// @dev Experimental grouped LogUp execution mode. The mode observation binds the
/// inverse group width, three commitments and four-bit batching work before challenges.
/// Verification is `claim` followed by `open`. The constraint polynomial inside `claim` and
/// the WHIR rounds inside `open` run in contracts of their own, and so can `claim`
/// (LeanVmExecutionClaims): each is a function of its arguments alone.
library LeanVmGroupedExecution {
    using Transcript for Transcript.State;
    uint256 internal constant ONE = uint256(1) << 224;

    /// @dev What `claim` leaves to `open`: the transcript after the last challenge, the three
    /// commitment roots, and the evaluations claimed of the committed polynomials.
    struct Claimed {
        Transcript.State state;
        bytes32[3] roots;
        Grouped.Layout tables;
        Grouped.Claims claims;
        uint256[] beta;
        Whir.Statement publicStatement;
        Whir.Statement regionStatement;
    }

    function consecutive(uint256 start, uint256 count) private pure returns (uint256[] memory out) {
        out = new uint256[](count);
        // The last value is computed checked first (same Panic as before on overflow); then
        // start + i <= start + count - 1 cannot overflow and i < count = out.length.
        if (count != 0) start + (count - 1);
        unchecked {
            for (uint256 i; i < count; ++i) {
                U.put(out, i, start + i);
            }
        }
    }

    function single(uint256 value) private pure returns (uint256[] memory out) {
        out = new uint256[](1);
        out[0] = value;
    }

    function buildStatements(
        Grouped.Layout memory l,
        Grouped.Claims memory claims,
        uint256[] memory beta,
        Core.FixedProgramClaims memory fixedClaims,
        Core.TwoCommitmentConfig memory fixedConfig,
        Whir.Statement memory publicStatement,
        Whir.Statement memory regionStatement,
        uint256 endingPc
    ) internal pure returns (Whir.Statement[][3] memory groups) {
        uint256 n = l.variables;
        groups[0] = new Whir.Statement[](11);
        groups[1] = new Whir.Statement[](3);
        groups[2] = new Whir.Statement[](5);
        groups[0][0] = publicStatement;
        groups[0][1] = regionStatement;
        uint256 pos = 2;
        for (uint256 i; i < 5; ++i) {
            uint256 kind = l.order[i];
            uint256 h = l.heights[kind];
            uint256[] memory point = claims.points[kind];
            uint256[] memory values = claims.values[kind];
            if (kind == 0) {
                uint256[] memory selectors = new uint256[](16);
                for (uint256 j; j < 8; ++j) {
                    selectors[2 * j] = j;
                    selectors[2 * j + 1] = 8 + j;
                }
                groups[0][pos++] =
                    Whir.Statement(n, point, selectors, Poly.slice(values, 0, 16), false);
            } else if (kind == 1) {
                uint256[] memory acc = new uint256[](8);
                uint256[] memory instructions = new uint256[](8);
                for (uint256 j; j < 8; ++j) {
                    instructions[j] = values[2 * j];
                    acc[j] = values[2 * j + 1];
                }
                groups[0][pos++] = Whir.Statement(
                    n, point, consecutive((uint256(2) << l.memoryLog) >> h, 8), acc, false
                );
                uint256[] memory fixedPoint = new uint256[](h + 4);
                for (uint256 j; j < h; ++j) {
                    fixedPoint[j] = point[j];
                }
                for (uint256 j; j < 4; ++j) {
                    fixedPoint[h + j] = beta[j];
                }
                // Leading zero padding preserves the root program's physical offset.
                uint256 fixedOffset = uint256(3) << (l.bytecodeLog + 4);
                require(l.bytecodeLog + 6 <= n, "GROUPED_FIXED_DIM");
                groups[1][2] = Whir.Statement(
                    n, fixedPoint, consecutive(fixedOffset >> (h + 4), 8), instructions, false
                );
            }
            groups[2][i] = Whir.Statement(
                n,
                point,
                consecutive(l.helperOffsets[kind] >> h, 5 * Grouped.groups(kind)),
                Poly.slice(values, Grouped.helperStart(kind), 5 * Grouped.groups(kind)),
                false
            );
        }
        for (uint256 table; table < 3; ++table) {
            uint256 kind = table + 2;
            uint256 h = l.heights[kind];
            uint256 base = l.tableOffsets[table] >> h;
            if (table == 0) {
                for (uint256 boundary; boundary < 2; ++boundary) {
                    groups[0][pos++] = Whir.Statement(
                        n,
                        new uint256[](0),
                        single(l.tableOffsets[0] + (boundary == 0 ? 0 : (uint256(1) << h) - 1)),
                        single(EF.fromBase(boundary == 0 ? 0 : endingPc)),
                        false
                    );
                }
            }
            uint256 count = Grouped.columns(table);
            uint256 shifted = Grouped.shifts(table);
            if (shifted != 0) {
                groups[0][pos++] = Whir.Statement(
                    n,
                    claims.points[kind],
                    consecutive(base, shifted),
                    Poly.slice(claims.values[kind], count + 5 * Grouped.groups(kind), shifted),
                    true
                );
            }
            groups[0][pos++] = Whir.Statement(
                n,
                claims.points[kind],
                consecutive(base, count),
                Poly.slice(claims.values[kind], 0, count),
                false
            );
        }
        require(pos == groups[0].length, "GROUPED_STATEMENTS");
        uint256 sparkPrefixLength = fixedConfig.secondaryStatementPointPrefixLengths[0];
        uint256[] memory spark = Core.prefixedPoint(
            fixedConfig.secondaryStatementPointPrefixes,
            0,
            sparkPrefixLength,
            fixedClaims.sparkPoint
        );
        groups[1][0] = Whir.dense(n, spark, fixedClaims.sparkValue);
        uint256[] memory lift = Core.prefixedPoint(
            fixedConfig.secondaryStatementPointPrefixes,
            sparkPrefixLength,
            fixedConfig.secondaryStatementPointPrefixLengths[1],
            fixedClaims.liftPoint
        );
        groups[1][1] = Whir.dense(n, lift, fixedClaims.liftValue);
    }

    /// @dev `constraints.evaluate(l, claims, challenges, point)` with the arguments encoded by
    /// copying each array whole (the canonical ABI encoding, as solc would write it). The buffer
    /// lies past the free memory pointer and is not kept. Bubbles a revert.
    function evaluate(
        ILeanVmConstraints constraints,
        Grouped.Layout memory l,
        Grouped.Claims memory claims,
        Grouped.Challenges memory c,
        uint256[] memory point
    ) internal view returns (uint256 result) {
        bytes4 selector = ILeanVmConstraints.evaluate.selector;
        assembly ("memory-safe") {
            // Appends array `a` (length word and elements) at `at`; returns the next free byte.
            function put(at, a) -> next {
                let size := add(0x20, shl(5, mload(a)))
                mcopy(at, a, size)
                next := add(at, size)
            }
            let buffer := mload(0x40)
            mstore(buffer, selector)
            let args := add(buffer, 4)
            // Layout: four static arrays (5, 5, 5, 3 words) and four words, inline.
            mcopy(args, mload(l), 0xa0)
            mcopy(add(args, 0xa0), mload(add(l, 0x20)), 0xa0)
            mcopy(add(args, 0x140), mload(add(l, 0x40)), 0xa0)
            mcopy(add(args, 0x1e0), mload(add(l, 0x60)), 0x60)
            mcopy(add(args, 0x240), add(l, 0x80), 0x80)
            let at := add(args, 0x320)
            // Claims {uint256[][5] values, uint256[][5] points}
            mstore(add(args, 0x2c0), sub(at, args))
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
            // Challenges {gamma, betaEq, equality, alpha, balance}
            mstore(add(args, 0x2e0), sub(at, args))
            tuple := at
            mstore(tuple, mload(c))
            mstore(add(tuple, 0x20), 0xa0)
            mstore(add(tuple, 0x60), mload(add(c, 0x60)))
            mstore(add(tuple, 0x80), mload(add(c, 0x80)))
            at := put(add(tuple, 0xa0), mload(add(c, 0x20)))
            mstore(add(tuple, 0x40), sub(at, tuple))
            at := put(at, mload(add(c, 0x40)))
            mstore(add(args, 0x300), sub(at, args))
            at := put(at, point)
            if iszero(staticcall(gas(), constraints, buffer, sub(at, buffer), 0, 0x20)) {
                returndatacopy(buffer, 0, returndatasize())
                revert(buffer, returndatasize())
            }
            if iszero(eq(returndatasize(), 0x20)) { revert(0, 0) }
            result := mload(0)
        }
    }

    /// @dev First part: checks the constraints at a random point, which reduces the proof to
    /// claims about the committed polynomials. Reads the transcript up to those claims.
    function claim(
        bytes calldata transcript,
        uint256[8] memory publicInput,
        Core.Config memory config,
        uint256 fixedBytecodeValue,
        uint256[] memory publicMemory,
        uint256 publicMemoryOffset,
        Core.TwoCommitmentConfig memory fixedConfig,
        Core.FixedProgramClaims memory fixedClaims,
        ILeanVmConstraints constraints
    ) internal view returns (Claimed memory claimed) {
        require(publicMemory.length != 0, "PUBLIC_MEMORY_EMPTY");
        Core.validateTwoCommitmentConfig(config, fixedConfig);
        Whir.validateConfig(config.whir);
        Core.validateFixedProgramPublicMemory(publicMemory, fixedConfig, fixedClaims);
        EF.validatePacked(fixedBytecodeValue);
        Transcript.State memory state = Transcript.initialize(config.capacity);
        state.observeDigest([uint256(0x474c5531), 1, 8, 3, 5, 11, 4, 0]);
        state.observeDigest(publicInput);
        uint256 regionLog = Poly.log2(publicMemory.length);
        require((publicMemoryOffset & (publicMemory.length - 1)) == 0, "PUBLIC_MEMORY_ALIGNMENT");
        uint256[8] memory header;
        header[0] = 0x50554d31;
        header[1] = publicMemoryOffset;
        header[2] = publicMemory.length;
        state.observeDigest(header);
        state.observe(publicMemory);
        state.observe(Core.twoCommitmentStatementObservation(config.whir.variables, fixedClaims));
        uint256[] memory dimensions = state.readBase(transcript, 5);
        require(dimensions[0] == config.rate, "EXECUTION_CONFIG");
        Grouped.Layout memory l =
            Grouped.layoutOf(dimensions, config.bytecodeLog, config.whir.variables);
        uint256 memorySize = uint256(1) << l.memoryLog;
        require(
            publicMemoryOffset <= memorySize
                && publicMemory.length <= memorySize - publicMemoryOffset,
            "PUBLIC_MEMORY_RANGE"
        );
        claimed.roots[0] = Transcript.digest(state.readBase(transcript, 8));
        claimed.roots[1] = Transcript.digest(state.readBase(transcript, 8));
        uint256[] memory root = new uint256[](8);
        for (uint256 i; i < 8; ++i) {
            root[i] = fixedConfig.expectedSecondaryRoot[i];
        }
        require(claimed.roots[1] == Transcript.digest(root), "FIXED_PROGRAM_ROOT");
        Grouped.Challenges memory challenges;
        challenges.gamma = state.sample();
        state.duplex();
        uint256[] memory beta = state.sampleMany(4);
        challenges.betaEq = Grouped.eqValues(beta);
        claimed.roots[2] = Transcript.digest(state.readBase(transcript, 8));
        state.duplex();
        challenges.equality = state.sampleMany(l.maximum);
        challenges.alpha = state.sample();
        challenges.balance = state.sample();
        (uint256[] memory point, uint256 value) =
            Poly.sumcheck(state, transcript, 0, l.maximum, 11, 0);
        Grouped.Claims memory claims;
        for (uint256 i; i < 5; ++i) {
            uint256 kind = l.order[i];
            uint256 h = l.heights[kind];
            claims.values[kind] = state.readExtension(transcript, Grouped.claimCount(kind));
            claims.points[kind] = Poly.reverse(Poly.slice(point, point.length - h, h));
        }
        require(
            evaluate(constraints, l, claims, challenges, point) == value, "GROUPED_AIR_EVALUATION"
        );
        require(fixedBytecodeValue == claims.values[1][0], "GROUPED_BYTECODE_VALUE");
        uint256[] memory publicValues = new uint256[](8);
        for (uint256 i; i < 8; ++i) {
            publicValues[i] = publicInput[i];
        }
        uint256[] memory publicPoint = state.sampleMany(3);
        claimed.publicStatement = Whir.dense(
            l.variables, publicPoint, PackedPoly.evaluateBaseHypercube(publicValues, publicPoint)
        );
        uint256[] memory regionPoint = state.sampleMany(regionLog);
        claimed.regionStatement = Whir.Statement(
            l.variables,
            regionPoint,
            single(publicMemoryOffset >> regionLog),
            single(PackedPoly.evaluateBaseHypercube(publicMemory, regionPoint)),
            false
        );
        claimed.state = state;
        claimed.tables = l;
        claimed.claims = claims;
        claimed.beta = beta;
    }

    /// @dev Second part: opens the three commitments at the claimed evaluations. Reads the
    /// rest of the transcript and every opening.
    function open(
        bytes calldata transcript,
        bytes calldata openings,
        Core.Config memory config,
        Core.TwoCommitmentConfig memory fixedConfig,
        Core.FixedProgramClaims memory fixedClaims,
        Claimed memory claimed,
        ILeanVmWhirRounds rounds
    ) internal pure {
        Whir.Statement[][3] memory groups = buildStatements(
            claimed.tables,
            claimed.claims,
            claimed.beta,
            fixedClaims,
            fixedConfig,
            claimed.publicStatement,
            claimed.regionStatement,
            config.endingPc
        );
        Whir.TwoCommitmentInitial memory initial =
            Whir.beginThreeCommitments(claimed.state, transcript, config.whir, 4, groups);
        Whir.Reduced memory reduced = rounds.verify(
            transcript,
            openings,
            claimed.state,
            config.whir,
            claimed.roots,
            initial.target,
            initial.polynomialRandomness
        );
        Whir.finishThreeCommitments(initial, groups, reduced);
    }
}
