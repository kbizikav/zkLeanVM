// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { KoalaBearPackedField as Packed } from "../field/KoalaBearPackedField.sol";
import { LeanVmTranscript as Transcript } from "./LeanVmTranscript.sol";
import { LeanVmPolynomial as Poly } from "./LeanVmPolynomial.sol";
import { LeanVmWhirArithmetic as Arithmetic } from "./LeanVmWhirArithmetic.sol";
import { LeanVmWhirWeight as Weight } from "./LeanVmWhirWeight.sol";
import { LeanVmWhirFolding as Folding } from "./LeanVmWhirFolding.sol";
import { LeanVmMerkle as Merkle } from "./LeanVmMerkle.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";

/// @dev Configuration is supplied by the application-selected verifier, never by the proof.
library LeanVmWhir {
    using Transcript for Transcript.State;
    uint256 internal constant ONE = uint256(1) << 224;
    uint256 internal constant MODULUS = 2_130_706_433;

    struct Round {
        uint256 variables;
        uint256 fold;
        uint256 domainSize;
        uint256 generator;
        uint256 queries;
        uint256 ood;
        uint256 queryPow;
        uint256 foldingPow;
    }

    struct Config {
        uint256 variables;
        uint256 firstFold;
        uint256 nextFold;
        uint256 commitmentOod;
        uint256 firstPow;
        uint256 finalRounds;
        Round[] rounds;
        Round finalRound;
        uint256 openingsCodec;
    }

    struct Statement {
        uint256 variables;
        uint256[] point;
        uint256[] selectors;
        uint256[] values;
        bool isNext;
    }

    struct Commitment {
        uint256 variables;
        bytes32 root;
        Statement[] ood;
    }

    struct Constraints {
        uint256 gamma;
        Statement[] statements;
        uint256[] basePoints;
    }

    struct VerificationState {
        Commitment commitment;
        Constraints[] constraints;
        uint256[][] folding;
        uint256 target;
    }

    struct TwoCommitmentInitial {
        uint256 target;
        uint256 polynomialRandomness;
        uint256 gamma;
        uint256 theta;
        Statement[] oodStatements;
    }

    struct CommonCache {
        uint256[] referencePoint;
        uint256[] suffixProducts;
    }

    struct Queries {
        uint256[] points;
        uint256[] values;
    }

    struct Cursor {
        uint256 offset;
        uint256 codec;
    }

    /// @dev Rejects the values of `config` that the rounds cannot tell apart, so that a proof
    /// is accepted under one `config` only, apart from lower proof-of-work bits. The rounds
    /// use a generator modulo the field size and a domain size without its low `fold` bits,
    /// and read neither `ood` nor `foldingPow` of the final round. Those two fields hold what
    /// leanvm/crates/whir/src/config.rs writes there.
    function validateConfig(Config memory config) internal pure {
        uint256 count = config.rounds.length;
        Round memory round = config.finalRound;
        require(round.foldingPow == 0 && round.ood == config.rounds[count - 1].ood, "WHIR_CONFIG");
        for (uint256 i; i <= count; ++i) {
            if (i != 0) {
                round = config.rounds[i - 1];
            }
            // A fold of 256 or more makes the subtraction revert.
            require(
                round.generator < MODULUS
                    && (round.domainSize & ((uint256(1) << round.fold) - 1)) == 0,
                "WHIR_CONFIG"
            );
        }
    }

    function dense(uint256 variables, uint256[] memory point, uint256 value)
        internal
        pure
        returns (Statement memory statement)
    {
        statement.variables = variables;
        statement.point = point;
        statement.selectors = new uint256[](1);
        statement.values = new uint256[](1);
        statement.values[0] = value;
    }

    function parse(
        Transcript.State memory state,
        bytes calldata transcript,
        uint256 variables,
        uint256 oodCount
    ) internal pure returns (Commitment memory commitment) {
        commitment.variables = variables;
        commitment.root = Transcript.digest(state.readBase(transcript, 8));
        uint256[] memory points = state.sampleMany(oodCount);
        uint256[] memory answers = state.readExtension(transcript, oodCount);
        commitment.ood = new Statement[](oodCount);
        for (uint256 i; i < oodCount; ++i) {
            commitment.ood[i] = dense(variables, Poly.expand(points[i], variables), answers[i]);
        }
    }

    /// @dev Parses and observes a commitment root without sampling or reading
    /// an individual OOD answer. Both C1 roots must be parsed before gamma.
    function parseRoot(Transcript.State memory state, bytes calldata transcript, uint256 variables)
        internal
        pure
        returns (Commitment memory commitment)
    {
        commitment.variables = variables;
        commitment.root = Transcript.digest(state.readBase(transcript, 8));
        commitment.ood = new Statement[](0);
    }

    function join(Statement[] memory a, Statement[] memory b)
        internal
        pure
        returns (Statement[] memory out)
    {
        out = new Statement[](a.length + b.length);
        for (uint256 i; i < a.length; ++i) {
            out[i] = a[i];
        }
        for (uint256 i; i < b.length; ++i) {
            out[a.length + i] = b[i];
        }
    }

    function combine(
        Transcript.State memory state,
        Statement[] memory statements,
        uint256 target,
        uint256[] memory queryValues
    ) internal pure returns (Constraints memory constraints, uint256 out) {
        state.duplex();
        uint256 gamma = state.sample();
        out = Poly.hornerFrom(queryValues, gamma, 0);
        for (uint256 i = statements.length; i != 0; --i) {
            Statement memory statement = statements[i - 1];
            require(statement.selectors.length == statement.values.length, "STATEMENT_LENGTH");
            out = Poly.hornerFrom(statement.values, gamma, out);
        }
        out = EF.add(target, out);
        constraints = Constraints(gamma, statements, new uint256[](0));
    }

    /// @dev The carried claim has coefficient one. Fresh claims start at gamma
    /// so every claim uses a distinct power of the batching challenge.
    function combineContinuation(
        Transcript.State memory state,
        Statement[] memory statements,
        uint256 target,
        uint256[] memory queryValues
    ) internal pure returns (Constraints memory constraints, uint256 out) {
        (constraints, out) = combine(state, statements, 0, queryValues);
        out = EF.mulAdd(constraints.gamma, out, target);
    }

    /// @dev base^exponents[i] for exponents below 2^bits, from a fixed-base table with
    /// four-bit windows: 16 words per window in temporary memory past the free pointer.
    function powBaseMany(uint256 base, uint256 bits, uint256[] memory exponents)
        internal
        pure
        returns (uint256[] memory out)
    {
        out = new uint256[](exponents.length);
        assembly ("memory-safe") {
            let p := 0x7f000001
            let table := mload(0x40)
            let tableEnd := add(table, shl(9, shr(2, add(bits, 3))))
            for { let at := table } lt(at, tableEnd) { } {
                let power := 1
                for { let rowEnd := add(at, 512) } lt(at, rowEnd) { at := add(at, 32) } {
                    mstore(at, power)
                    power := mulmod(power, base, p)
                }
                base := power
            }
            for {
                let at := add(exponents, 32)
                let end := add(at, shl(5, mload(exponents)))
                let toOut := sub(out, exponents)
            } lt(at, end) { at := add(at, 32) } {
                let exponent := mload(at)
                let result := 1
                for { let row := table } lt(row, tableEnd) { row := add(row, 512) } {
                    result := mulmod(result, mload(add(row, shl(5, and(exponent, 15)))), p)
                    exponent := shr(4, exponent)
                }
                // An exponent of more than `bits` bits is outside the table.
                if exponent { revert(0, 0) }
                mstore(add(at, toOut), result)
            }
        }
    }

    function powBase(uint256 value, uint256 exponent) internal pure returns (uint256 result) {
        result = 1;
        while (exponent != 0) {
            if (exponent & 1 != 0) result = mulmod(result, value, MODULUS);
            value = mulmod(value, value, MODULUS);
            exponent >>= 1;
        }
    }

    function stir(
        Transcript.State memory state,
        bytes calldata transcript,
        bytes calldata openings,
        Cursor memory cursor,
        Round memory params,
        Commitment memory commitment,
        uint256[] memory foldPoint,
        bool baseLeaf
    ) internal pure returns (Queries memory queries) {
        require(
            params.fold == foldPoint.length
                && params.variables + params.fold == commitment.variables,
            "ROUND_DIM"
        );
        uint256 width = uint256(1) << params.fold;
        uint256 height = Poly.log2(params.domainSize / width);
        state.checkPow(transcript, params.queryPow);
        uint256[] memory indices = new uint256[](params.queries);
        for (uint256 i; i < indices.length; ++i) {
            indices[i] = state.sampleIndex(height);
        }
        queries.points = new uint256[](params.queries);
        queries.values = new uint256[](params.queries);
        uint256 weightsPtr;
        if (params.fold == 4) weightsPtr = Folding.prepareTable16(foldPoint, baseLeaf);
        else if (params.fold == 5) weightsPtr = Folding.prepareTable32(foldPoint, baseLeaf);
        if (cursor.codec == 1) {
            uint256[] memory leafOffsets;
            (leafOffsets, cursor.offset) = Merkle.openBatch(
                openings,
                cursor.offset,
                width * (baseLeaf ? 1 : 5),
                height,
                indices,
                commitment.root
            );
            for (uint256 i; i < indices.length; ++i) {
                queries.points[i] = powBase(params.generator, indices[i]);
                queries.values[i] =
                    foldLeaf(openings, leafOffsets[i], width, foldPoint, baseLeaf, weightsPtr);
            }
        } else {
            for (uint256 i; i < indices.length; ++i) {
                uint256 value = foldOpening(
                    openings,
                    cursor,
                    width,
                    height,
                    indices[i],
                    commitment.root,
                    foldPoint,
                    baseLeaf,
                    weightsPtr
                );
                queries.points[i] = powBase(params.generator, indices[i]);
                queries.values[i] = value;
            }
        }
    }

    /// @dev A fixed batch-codec argument lets the C1 verifier omit the full-path
    /// decoder. Query sampling, authentication, and folding keep their order.
    function stirWithCodec(
        Transcript.State memory state,
        bytes calldata transcript,
        bytes calldata openings,
        Cursor memory cursor,
        Round memory params,
        Commitment memory commitment,
        uint256[] memory foldPoint,
        bool baseLeaf,
        bool batchCodec
    ) private pure returns (Queries memory queries) {
        require(
            params.fold == foldPoint.length
                && params.variables + params.fold == commitment.variables,
            "ROUND_DIM"
        );
        uint256 width = uint256(1) << params.fold;
        // A shift, not a checked division: one fewer pending call keeps this frame within
        // the reachable stack.
        uint256 height = Poly.log2(params.domainSize >> params.fold);
        state.checkPow(transcript, params.queryPow);
        uint256[] memory indices = new uint256[](params.queries);
        // i < indices.length in every loop here; queries.values has params.queries = indices.length
        // entries and Merkle.openBatch returns one leaf offset per index.
        for (uint256 i; i < indices.length; ++i) {
            U.put(indices, i, state.sampleIndex(height));
        }
        queries.points = powBaseMany(params.generator, height, indices);
        queries.values = new uint256[](params.queries);
        uint256 weightsPtr;
        // The folding weights and everything allocated after them are dropped at the end.
        assembly ("memory-safe") { weightsPtr := mload(0x40) }
        uint256 scratch = weightsPtr;
        if (params.fold == 4) weightsPtr = Folding.prepareTable16(foldPoint, baseLeaf);
        else if (params.fold == 5) weightsPtr = Folding.prepareTable32(foldPoint, baseLeaf);
        if (batchCodec) {
            uint256[] memory leafOffsets;
            (leafOffsets, cursor.offset) = Merkle.openBatch(
                openings,
                cursor.offset,
                width * (baseLeaf ? 1 : 5),
                height,
                indices,
                commitment.root
            );
            uint256[] memory queryValues = queries.values;
            for (uint256 i; i < indices.length; ++i) {
                U.put(
                    queryValues,
                    i,
                    foldLeaf(
                        openings, U.get(leafOffsets, i), width, foldPoint, baseLeaf, weightsPtr
                    )
                );
            }
        } else {
            for (uint256 i; i < indices.length; ++i) {
                uint256 value = foldOpening(
                    openings,
                    cursor,
                    width,
                    height,
                    indices[i],
                    commitment.root,
                    foldPoint,
                    baseLeaf,
                    weightsPtr
                );
                queries.values[i] = value;
            }
        }
        assembly ("memory-safe") { mstore(0x40, scratch) }
    }

    /// @dev The first C1 STIR query set authenticates two base-field trees.
    /// Openings are encoded as the complete primary batch followed by the
    /// complete secondary batch.
    function stirTwoCommitments(
        Transcript.State memory state,
        bytes calldata transcript,
        bytes calldata openings,
        Cursor memory cursor,
        Round memory params,
        Commitment memory primaryCommitment,
        Commitment memory secondaryCommitment,
        uint256[] memory foldPoint,
        uint256 polynomialRandomness
    ) internal pure returns (Queries memory queries) {
        require(cursor.codec == 1, "OPENINGS_CODEC");
        require(
            params.fold == foldPoint.length
                && params.variables + params.fold == primaryCommitment.variables
                && secondaryCommitment.variables == primaryCommitment.variables,
            "ROUND_DIM"
        );
        uint256 width = uint256(1) << params.fold;
        uint256 height = Poly.log2(params.domainSize / width);
        state.checkPow(transcript, params.queryPow);
        uint256[] memory indices = new uint256[](params.queries);
        for (uint256 i; i < indices.length; ++i) {
            indices[i] = state.sampleIndex(height);
        }
        uint256 weightsPtr;
        if (params.fold == 4) {
            weightsPtr = Folding.prepareTable16(foldPoint, true);
        } else if (params.fold == 5) {
            weightsPtr = Folding.prepareTable32(foldPoint, true);
        }
        uint256 primaryOffset = cursor.offset;
        uint256[] memory rowNumbers;
        uint256 secondaryOffset;
        (rowNumbers, secondaryOffset, cursor.offset) = Merkle.openTwoBatches(
            openings,
            cursor.offset,
            width,
            height,
            indices,
            primaryCommitment.root,
            secondaryCommitment.root
        );
        queries.points = new uint256[](params.queries);
        queries.values = new uint256[](params.queries);
        for (uint256 i; i < indices.length; ++i) {
            uint256 rowOffset = rowNumbers[i] * width * 4;
            uint256 primary =
                foldLeaf(openings, primaryOffset + rowOffset, width, foldPoint, true, weightsPtr);
            uint256 secondary =
                foldLeaf(openings, secondaryOffset + rowOffset, width, foldPoint, true, weightsPtr);
            queries.points[i] = powBase(params.generator, indices[i]);
            queries.values[i] = EF.mulAdd(polynomialRandomness, secondary, primary);
        }
    }

    /// @dev The Merkle decoder has authenticated and range-checked the entire row.
    function foldLeaf(
        bytes calldata openings,
        uint256 offset,
        uint256 width,
        uint256[] memory foldPoint,
        bool baseLeaf,
        uint256 weightsPtr
    ) private pure returns (uint256 value) {
        if (width == 16) {
            return Folding.tableFold16(openings, offset, weightsPtr, baseLeaf);
        }
        if (width == 32) {
            return Folding.tableFold32(openings, offset, weightsPtr, baseLeaf);
        }
        uint256 scratch;
        assembly ("memory-safe") { scratch := mload(0x40) }
        uint256[] memory values = new uint256[](width);
        if (baseLeaf) {
            for (uint256 j; j < width; ++j) {
                uint256 scalar;
                assembly ("memory-safe") {
                    scalar := shr(224, calldataload(add(add(openings.offset, offset), mul(j, 4))))
                }
                values[j] = EF.fromBase(scalar);
            }
        } else {
            for (uint256 j; j < width; ++j) {
                uint256 packed;
                assembly ("memory-safe") {
                    packed := and(
                        calldataload(add(add(openings.offset, offset), mul(j, 20))),
                        not(sub(shl(96, 1), 1))
                    )
                }
                values[j] = packed;
            }
        }
        value = EF.evaluate_hypercube(values, foldPoint);
        assembly ("memory-safe") { mstore(0x40, scratch) }
    }

    function foldOpening(
        bytes calldata openings,
        Cursor memory cursor,
        uint256 width,
        uint256 height,
        uint256 index,
        bytes32 root,
        uint256[] memory foldPoint,
        bool baseLeaf,
        uint256 weightsPtr
    ) private pure returns (uint256 value) {
        uint256 scratch;
        assembly ("memory-safe") { scratch := mload(0x40) }
        uint256 leafOffset = cursor.offset;
        (, cursor.offset) =
            Merkle.open(openings, cursor.offset, width * (baseLeaf ? 1 : 5), height, index, root);
        value = foldLeaf(openings, leafOffset, width, foldPoint, baseLeaf, weightsPtr);
        // Merkle buffers and any generic folding array are temporary. Prepared
        // weights and the cursor predate scratch; only the scalar result escapes.
        assembly ("memory-safe") { mstore(0x40, scratch) }
    }

    function weight(Statement memory statement, uint256[] memory point)
        internal
        pure
        returns (uint256[] memory weights)
    {
        require(statement.point.length <= point.length, "WEIGHT_DIM");
        uint256 depth = statement.values.length > 1 ? point.length - statement.point.length : 0;
        if (depth > 10) depth = 10;
        return weightWithCache(statement, point, Weight.initialize(depth));
    }

    function weightCache(Statement[] memory statements, uint256[] memory point)
        internal
        pure
        returns (Weight.Cache memory cache)
    {
        uint256 depth;
        for (uint256 i; i < statements.length; ++i) {
            Statement memory statement = statements[i];
            require(
                statement.variables == point.length && statement.point.length <= point.length,
                "WEIGHT_DIM"
            );
            if (statement.values.length > 1) {
                uint256 candidate = point.length - statement.point.length;
                if (candidate > depth) depth = candidate;
            }
        }
        if (depth > 10) depth = 10;
        cache = Weight.initialize(depth);
    }

    function weightWithCache(
        Statement memory statement,
        uint256[] memory point,
        Weight.Cache memory cache
    ) internal pure returns (uint256[] memory weights) {
        require(
            statement.variables == point.length && statement.point.length <= point.length,
            "WEIGHT_DIM"
        );
        require(statement.selectors.length == statement.values.length, "STATEMENT_LENGTH");
        uint256[] memory suffix =
            Poly.slice(point, point.length - statement.point.length, statement.point.length);
        uint256 common = statement.isNext
            ? Poly.next(statement.point, suffix)
            : EF.eq_poly_eval(statement.point, suffix);
        weights = new uint256[](statement.values.length);
        for (uint256 i; i < weights.length; ++i) {
            weights[i] = EF.mul(
                common,
                Weight.selector(
                    cache, point, statement.selectors[i], point.length - statement.point.length
                )
            );
        }
    }

    /// @dev statements[index] without the bounds check; the caller states why index < length.
    function _statementAt(Statement[] memory statements, uint256 index)
        private
        pure
        returns (Statement memory statement)
    {
        assembly ("memory-safe") { statement := mload(add(add(statements, 32), shl(5, index))) }
    }

    function validInitialStatements(Statement[] memory statements, uint256 variables)
        private
        pure
        returns (bool)
    {
        if (statements.length == 0) {
            return false;
        }
        for (uint256 i; i < statements.length; ++i) {
            Statement memory statement = _statementAt(statements, i); // i < statements.length
            if (
                statement.variables != variables || statement.point.length > variables
                    || statement.values.length == 0
                    || statement.selectors.length != statement.values.length
            ) {
                return false;
            }
            uint256 selectorVariables;
            // statement.point.length <= variables (returned false above otherwise).
            unchecked {
                selectorVariables = variables - statement.point.length;
            }
            if (selectorVariables >= 256) {
                return false;
            }
            uint256 selectorLimit = uint256(1) << selectorVariables;
            uint256[] memory selectors = statement.selectors;
            unchecked {
                for (uint256 j; j < selectors.length; ++j) {
                    if (U.get(selectors, j) >= selectorLimit) {
                        // j < selectors.length
                        return false;
                    }
                }
            }
        }
        return true;
    }

    /// @dev Reverse Horner over every statement value: the i-th value of the
    /// group, in forward order, receives the coefficient gamma^i.
    function statementValuesGammaSum(Statement[] memory statements, uint256 gamma)
        private
        pure
        returns (uint256 sum)
    {
        // 1 <= i <= statements.length: i - 1 is in range and --i cannot wrap.
        unchecked {
            for (uint256 i = statements.length; i != 0; --i) {
                sum = Poly.hornerFrom(_statementAt(statements, i - 1).values, gamma, sum);
            }
        }
    }

    function initializeTwoCommitments(
        Transcript.State memory state,
        bytes calldata transcript,
        uint256 variables,
        uint256 oodCount,
        uint256 batchingPowBits,
        Statement[] memory primaryStatements,
        Statement[] memory secondaryStatements
    ) internal pure returns (TwoCommitmentInitial memory initial) {
        state.duplex();
        initial.gamma = state.sample();
        uint256 primarySum = statementValuesGammaSum(primaryStatements, initial.gamma);
        uint256 secondarySum = statementValuesGammaSum(secondaryStatements, initial.gamma);

        uint256[] memory crossValues = state.readExtension(transcript, 2);
        state.checkPow(transcript, batchingPowBits);
        state.duplex();
        initial.polynomialRandomness = state.sample();

        state.duplex();
        uint256[] memory oodPoints = state.sampleMany(oodCount);
        uint256[] memory oodAnswers = state.readExtension(transcript, oodCount);
        initial.oodStatements = new Statement[](oodCount);
        for (uint256 i; i < oodCount; ++i) {
            initial.oodStatements[i] =
                dense(variables, Poly.expand(oodPoints[i], variables), oodAnswers[i]);
        }

        state.duplex();
        initial.theta = state.sample();
        uint256 thetaPower = ONE;
        for (uint256 i; i < oodCount; ++i) {
            initial.target = EF.mulAdd(thetaPower, oodAnswers[i], initial.target);
            thetaPower = Packed.mul(thetaPower, initial.theta);
        }
        initial.target = EF.mulAdd(
            thetaPower,
            EF.add(primarySum, Packed.mul(initial.polynomialRandomness, crossValues[0])),
            initial.target
        );
        thetaPower = Packed.mul(thetaPower, initial.theta);
        initial.target = EF.mulAdd(
            thetaPower,
            EF.add(crossValues[1], Packed.mul(initial.polynomialRandomness, secondarySum)),
            initial.target
        );
    }

    function evaluateConstraintWeights(
        Constraints memory constraints,
        uint256[] memory point,
        bool continuation
    ) internal pure returns (uint256 contribution) {
        if (constraints.basePoints.length != 0) {
            uint256[] memory cache = Arithmetic.prepareBaseEq(point, 0, point.length);
            uint256[] memory basePoints = constraints.basePoints;
            // 1 <= j <= basePoints.length before the decrement, so j is in range after it.
            for (uint256 j = basePoints.length; j != 0;) {
                unchecked {
                    --j;
                }
                uint256 w = Arithmetic.evaluateBaseEq(cache, point.length, U.get(basePoints, j));
                contribution = EF.mulAdd(contribution, constraints.gamma, w);
            }
        }
        Weight.Cache memory selectorCache = weightCache(constraints.statements, point);
        for (uint256 j = constraints.statements.length; j != 0; --j) {
            uint256[] memory weights =
                weightWithCache(constraints.statements[j - 1], point, selectorCache);
            for (uint256 k = weights.length; k != 0; --k) {
                contribution = EF.mulAdd(contribution, constraints.gamma, weights[k - 1]);
            }
        }
        if (continuation) contribution = Packed.mul(constraints.gamma, contribution);
    }

    /// @dev C1 continuation rounds contain only dense OOD claims and base-field queries.
    function evaluateContinuationWeights(Constraints memory constraints, uint256[] memory point)
        internal
        pure
        returns (uint256 contribution)
    {
        if (constraints.basePoints.length != 0) {
            uint256[] memory cache = Arithmetic.prepareBaseEq(point, 0, point.length);
            uint256[] memory basePoints = constraints.basePoints;
            // 1 <= j <= basePoints.length before the decrement, so j is in range after it.
            for (uint256 j = basePoints.length; j != 0;) {
                unchecked {
                    --j;
                }
                uint256 w = Arithmetic.evaluateBaseEq(cache, point.length, U.get(basePoints, j));
                contribution = EF.mulAdd(contribution, constraints.gamma, w);
            }
        }
        // Every statement comes from parse(), which constructs one dense OOD claim.
        for (uint256 j = constraints.statements.length; j != 0; --j) {
            require(constraints.statements[j - 1].variables == point.length, "WEIGHT_DIM");
            uint256 w = statementCommon(constraints.statements[j - 1], point);
            contribution = EF.mulAdd(contribution, constraints.gamma, w);
        }
        contribution = Packed.mul(constraints.gamma, contribution);
    }

    /// @dev evaluateContinuationWeights with the base-point equality cache supplied by the
    /// caller: `cache` was prepared for a point of which `point` is the suffix starting
    /// 2 * `pairs` coordinates in (unused when there are no base points).
    function continuationWeightsFrom(
        Constraints memory constraints,
        uint256[] memory point,
        uint256[] memory cache,
        uint256 pairs
    ) internal pure returns (uint256 contribution) {
        uint256[] memory basePoints = constraints.basePoints;
        // 1 <= j <= basePoints.length before the decrement, so j is in range after it.
        for (uint256 j = basePoints.length; j != 0;) {
            unchecked {
                --j;
            }
            uint256 w =
                Arithmetic.evaluateBaseEqFrom(cache, pairs, point.length, U.get(basePoints, j));
            contribution = EF.mulAdd(contribution, constraints.gamma, w);
        }
        // Every statement comes from parse(), which constructs one dense OOD claim.
        for (uint256 j = constraints.statements.length; j != 0; --j) {
            require(constraints.statements[j - 1].variables == point.length, "WEIGHT_DIM");
            uint256 w = statementCommon(constraints.statements[j - 1], point);
            contribution = EF.mulAdd(contribution, constraints.gamma, w);
        }
        contribution = Packed.mul(constraints.gamma, contribution);
    }

    /// @dev Shared statement factor eq(statement.point, point suffix) without slicing.
    /// The caller has checked the statement dimensions against the point.
    function statementCommon(Statement memory statement, uint256[] memory point)
        private
        pure
        returns (uint256 common)
    {
        uint256 offset = point.length - statement.point.length;
        if (statement.isNext) {
            return Poly.next(statement.point, Poly.slice(point, offset, statement.point.length));
        }
        if (statement.point.length == 0) return ONE;
        // offset was subtracted checked, so offset + k < offset + statement.point.length
        // = point.length for every k < statement.point.length.
        uint256[] memory claim = statement.point;
        common = Packed.eq(U.get(claim, 0), U.get(point, offset));
        unchecked {
            for (uint256 k = 1; k < claim.length; ++k) {
                common = Packed.mul(common, Packed.eq(U.get(claim, k), U.get(point, offset + k)));
            }
        }
    }

    /// @dev Cache suffix equality products for the longest ordinary statement point.
    function prepareCommonCache(Statement[] memory statements, uint256[] memory point)
        private
        pure
        returns (CommonCache memory cache)
    {
        for (uint256 i; i < statements.length; ++i) {
            Statement memory statement = statements[i];
            if (!statement.isNext && statement.point.length > cache.referencePoint.length) {
                cache.referencePoint = statement.point;
            }
        }
        uint256 length = cache.referencePoint.length;
        cache.suffixProducts = new uint256[](length + 1);
        cache.suffixProducts[0] = ONE;
        if (length != 0) {
            cache.suffixProducts[1] =
                Packed.eq(cache.referencePoint[length - 1], point[point.length - 1]);
        }
        for (uint256 i = 2; i <= length; ++i) {
            cache.suffixProducts[i] = Packed.mul(
                cache.suffixProducts[i - 1],
                Packed.eq(cache.referencePoint[length - i], point[point.length - i])
            );
        }
    }

    function commonWithCache(
        Statement memory statement,
        uint256[] memory point,
        CommonCache memory cache
    ) private pure returns (uint256) {
        uint256[] memory referencePoint = cache.referencePoint;
        uint256[] memory candidate = statement.point;
        if (statement.isNext || candidate.length > referencePoint.length) {
            return statementCommon(statement, point);
        }
        bool same = true;
        assembly ("memory-safe") {
            let length := mload(candidate)
            let source := add(candidate, 32)
            let reference :=
                add(add(referencePoint, 32), shl(5, sub(mload(referencePoint), length)))
            // Lengths bound both array reads; compare every canonical word exactly.
            for { let i := 0 } lt(i, length) { i := add(i, 1) } {
                if iszero(eq(mload(add(source, shl(5, i))), mload(add(reference, shl(5, i))))) {
                    same := false
                    break
                }
            }
        }
        if (same) return cache.suffixProducts[candidate.length];
        return statementCommon(statement, point);
    }

    /// @dev Group weight with the i-th value of the group, in forward order,
    /// weighted by gamma^i, matching statementValuesGammaSum. The shared eq
    /// factor of each statement multiplies its selector Horner sum once.
    function evaluateGammaStatementWeights(
        Statement[] memory statements,
        uint256 gamma,
        uint256[] memory point
    ) internal pure returns (uint256 contribution) {
        Weight.Cache memory selectorCache = weightCache(statements, point);
        CommonCache memory commonCache = prepareCommonCache(statements, point);
        uint256[8] memory gammaSquares;
        gammaSquares[0] = gamma;
        for (uint256 k = 1; k < 8; ++k) {
            gammaSquares[k] = Packed.mul(gammaSquares[k - 1], gammaSquares[k - 1]);
        }
        uint256 runningGamma = ONE;
        for (uint256 i; i < statements.length; ++i) {
            Statement memory statement = statements[i];
            require(statement.selectors.length == statement.values.length, "STATEMENT_LENGTH");
            uint256 count = statement.selectors.length;
            require(count < 256, "STATEMENT_LENGTH");
            uint256 depth = point.length - statement.point.length;
            uint256 inner;
            bool consecutive = count >= 16;
            for (uint256 j = 1; consecutive && j < count; ++j) {
                consecutive = statement.selectors[j] == statement.selectors[0] + j;
            }
            if (consecutive) {
                inner = Weight.rangeSum(
                    selectorCache, point, statement.selectors[0], count, depth, gammaSquares
                );
            } else {
                for (uint256 j = count; j != 0; --j) {
                    inner = EF.mulAdd(
                        inner,
                        gamma,
                        Weight.selector(selectorCache, point, statement.selectors[j - 1], depth)
                    );
                }
            }
            contribution = EF.mulAdd(
                runningGamma,
                Packed.mul(inner, commonWithCache(statement, point, commonCache)),
                contribution
            );
            for (uint256 k; count != 0; ++k) {
                if (count & 1 != 0) runningGamma = Packed.mul(runningGamma, gammaSquares[k]);
                count >>= 1;
            }
        }
    }

    struct SharedCommon {
        uint256 pointPointer;
        uint256 equality;
        uint256 successor;
        uint256 flags;
    }

    struct SharedWeights {
        Weight.Cache selectorCache;
        uint256[8] gammaSquares;
        SharedCommon[] common;
        uint256 commonCount;
        // Head of a list of suffix-weight tables, one per depth (see suffixTable).
        uint256 suffixTables;
    }

    /// @dev Statement points are immutable. Pointer equality permits reuse without
    /// relying on a hash or assuming distinct allocations contain equal values.
    function sharedCommon(
        Statement memory statement,
        uint256[] memory point,
        SharedWeights memory context
    ) private pure returns (uint256 value) {
        uint256[] memory claimPoint = statement.point;
        uint256 pointer;
        assembly ("memory-safe") { pointer := claimPoint }
        uint256 index;
        // commonCount <= common.length: evaluateThreeGroupWeights allocates one entry per
        // statement and each statement adds at most one. So index < common.length here.
        SharedCommon[] memory common = context.common;
        unchecked {
            while (index < context.commonCount) {
                SharedCommon memory candidate;
                assembly ("memory-safe") { candidate := mload(add(add(common, 32), shl(5, index))) }
                if (candidate.pointPointer == pointer) break;
                ++index;
            }
        }
        SharedCommon memory entry;
        assembly ("memory-safe") { entry := mload(add(add(common, 32), shl(5, index))) }
        if (index == context.commonCount) {
            entry.pointPointer = pointer;
            unchecked {
                ++context.commonCount;
            }
        }
        if (statement.isNext) {
            if ((entry.flags & 2) == 0) {
                (entry.successor, entry.equality) =
                    Poly.nextAndEq(claimPoint, point, point.length - claimPoint.length);
                entry.flags = 3;
            }
            return entry.successor;
        }
        if ((entry.flags & 1) == 0) {
            entry.equality = statementCommon(statement, point);
            entry.flags |= 1;
        }
        return entry.equality;
    }

    /// @dev The selector sequence first,first+8,first+1,first+9,... is the
    /// complete four-bit cube with the high selector bit varying fastest.
    function interleavedSelectors(uint256[] memory selectors) private pure returns (bool) {
        if (selectors.length != 16) return false;
        // length 16: every index below is <= 15. The sums cannot wrap for any input: first has
        // its low four bits clear (checked first), so first + 8 + i <= first + 15 < 2^256.
        uint256 first = U.get(selectors, 0);
        if ((first & 15) != 0) return false;
        unchecked {
            for (uint256 i; i < 8; ++i) {
                if (
                    U.get(selectors, 2 * i) != first + i
                        || U.get(selectors, 2 * i + 1) != first + 8 + i
                ) {
                    return false;
                }
            }
        }
        return true;
    }

    function interleavedWeight(
        SharedWeights memory context,
        uint256[] memory point,
        uint256 first,
        uint256 depth
    ) private pure returns (uint256 value) {
        require(depth >= 4, "SELECTOR");
        value = Weight.selector(context.selectorCache, point, first >> 4, depth - 4);
        // 4 <= depth <= point.length (depth = point.length - statement.point.length), so
        // depth - 4 + i < point.length; exponent <= 3 < 8.
        uint256[8] memory squares = context.gammaSquares;
        unchecked {
            for (uint256 i; i < 4; ++i) {
                uint256 exponent = i == 0 ? 0 : 4 - i;
                uint256 square;
                assembly ("memory-safe") { square := mload(add(squares, shl(5, exponent))) }
                uint256 factor = EF.mulAdd(U.get(point, depth - 4 + i), EF.sub(square, ONE), ONE);
                value = Packed.mul(value, factor);
            }
        }
    }

    /// @dev The suffix-weight table of `depth` for Weight.rangeSumFrom. Its entries are
    /// functions of (point, depth, k, gammaSquares) only. One context serves one
    /// evaluateThreeGroupWeights call: its point array is never written and its gammaSquares
    /// are fixed before the first group, so keying by depth alone is exact. A list node is
    /// [next, depth, filled, ONE, w1..w7]; the table is the node from `filled` on. w_k is
    /// read only after it is written (k <= filled), so the fresh words need no clearing.
    function suffixTable(SharedWeights memory context, uint256 depth)
        private
        pure
        returns (uint256[9] memory table)
    {
        uint256 node = context.suffixTables;
        assembly ("memory-safe") {
            for { } node { node := mload(node) } {
                if eq(mload(add(node, 32)), depth) { break }
            }
        }
        if (node == 0) {
            uint256 head = context.suffixTables;
            uint256 one = ONE;
            assembly ("memory-safe") {
                node := mload(0x40)
                mstore(0x40, add(node, 352))
                mstore(node, head)
                mstore(add(node, 32), depth)
                mstore(add(node, 64), 0)
                mstore(add(node, 96), one)
            }
            context.suffixTables = node;
        }
        assembly ("memory-safe") { table := add(node, 64) }
    }

    function groupWeightShared(
        Statement[] memory statements,
        uint256 gamma,
        uint256[] memory point,
        SharedWeights memory context
    ) private pure returns (uint256 contribution) {
        uint256 runningGamma = ONE;
        for (uint256 i; i < statements.length; ++i) {
            Statement memory statement = _statementAt(statements, i); // i < statements.length
            uint256 count = statement.selectors.length;
            require(count == statement.values.length && count < 256, "STATEMENT_LENGTH");
            uint256 depth;
            // evaluateThreeGroupWeights required statement.point.length <= point.length.
            unchecked {
                depth = point.length - statement.point.length;
            }
            uint256 inner;
            bool consecutive = count >= 4;
            {
                // j < count = selectors.length. The sum first + j is formed unchecked and a wrap
                // raises the Panic(0x11) the checked sum raised at the same point. (Statements
                // through verify() never wrap: validInitialStatements bounds every selector by
                // 2^255; evaluateThreeGroupWeights itself must match for any statements.)
                uint256[] memory selectors = statement.selectors;
                uint256 first = consecutive ? U.get(selectors, 0) : 0;
                unchecked {
                    for (uint256 j = 1; consecutive && j < count; ++j) {
                        uint256 next = first + j;
                        if (next < first) {
                            assembly ("memory-safe") {
                                mstore(0, shl(224, 0x4e487b71))
                                mstore(4, 0x11)
                                revert(0, 0x24)
                            }
                        }
                        consecutive = U.get(selectors, j) == next;
                    }
                }
            }
            if (consecutive) {
                // rangeSumFrom returns runningGamma * inner and runningGamma * gamma^count.
                uint256 nextGamma;
                (inner, nextGamma) = Weight.rangeSumFrom(
                    context.selectorCache,
                    point,
                    U.get(statement.selectors, 0), // consecutive: count >= 4
                    count,
                    depth,
                    context.gammaSquares,
                    suffixTable(context, depth),
                    runningGamma
                );
                contribution =
                    EF.mulAdd(inner, sharedCommon(statement, point, context), contribution);
                runningGamma = nextGamma;
                continue;
            } else if (interleavedSelectors(statement.selectors)) {
                inner = interleavedWeight(context, point, statement.selectors[0], depth);
            } else if (count != 0) {
                // Horner from inner = 0: its first step mulAdd(0, gamma, s) is s itself, since
                // selector values are canonical with zero low bits (ONE or reduced products).
                // 1 <= count = selectors.length: count - 1 and every j - 1 below are in range.
                uint256[] memory selectors = statement.selectors;
                unchecked {
                    inner = Weight.selector(
                        context.selectorCache, point, U.get(selectors, count - 1), depth
                    );
                    for (uint256 j = count - 1; j != 0; --j) {
                        inner = EF.mulAdd(
                            inner,
                            gamma,
                            Weight.selector(
                                context.selectorCache, point, U.get(selectors, j - 1), depth
                            )
                        );
                    }
                }
            }
            {
                // A product with ONE is the other operand: inner (0, a selector, a Horner sum or
                // a product) and common (ONE, eq products, nextAndEq's canonical sum) are all
                // canonical with zero low bits.
                uint256 common = sharedCommon(statement, point, context);
                uint256 weighted =
                    inner == ONE ? common : (common == ONE ? inner : Packed.mul(inner, common));
                contribution = EF.mulAdd(runningGamma, weighted, contribution);
            }
            // count < 256 (required above), so k <= 7 < gammaSquares.length.
            unchecked {
                uint256[8] memory squares = context.gammaSquares;
                for (uint256 k; count != 0; ++k) {
                    if ((count & 1) != 0) {
                        uint256 square;
                        assembly ("memory-safe") { square := mload(add(squares, shl(5, k))) }
                        runningGamma = Packed.mul(runningGamma, square);
                    }
                    count >>= 1;
                }
            }
        }
    }

    /// @dev All three groups use one evaluation point and one gamma. Each group
    /// restarts gamma powers; theta separates the three complete contributions.
    function evaluateThreeGroupWeights(
        Statement[][3] memory groups,
        uint256 gamma,
        uint256 theta,
        uint256 thetaPower,
        uint256[] memory point
    ) internal pure returns (uint256 contribution) {
        uint256 depth;
        uint256 count;
        for (uint256 group; group < 3; ++group) {
            Statement[] memory statements;
            // group < 3 = groups.length, i < statements.length.
            assembly ("memory-safe") { statements := mload(add(groups, shl(5, group))) }
            count += statements.length;
            for (uint256 i; i < statements.length; ++i) {
                Statement memory statement = _statementAt(statements, i);
                require(
                    statement.variables == point.length && statement.point.length <= point.length,
                    "WEIGHT_DIM"
                );
                uint256 statementDepth;
                unchecked {
                    statementDepth = point.length - statement.point.length; // required
                }
                if (statement.values.length > 1 && statementDepth > depth) depth = statementDepth;
            }
        }
        SharedWeights memory context;
        // Depth 6 measured best: a deeper heap is mostly empty, and its memory sits at the
        // top of the frame where expansion cost grows quadratically.
        context.selectorCache = Weight.initialize(depth > 6 ? 6 : depth);
        context.common = new SharedCommon[](count);
        {
            // gammaSquares[k] = gamma^(2^k) for k < 8 = its length.
            uint256[8] memory squares = context.gammaSquares;
            uint256 square = gamma;
            for (uint256 k; k < 8; ++k) {
                assembly ("memory-safe") { mstore(add(squares, shl(5, k)), square) }
                if (k != 7) square = Packed.mul(square, square);
            }
        }
        for (uint256 group; group < 3; ++group) {
            Statement[] memory statements;
            assembly ("memory-safe") { statements := mload(add(groups, shl(5, group))) } // group < 3
            contribution = EF.mulAdd(
                thetaPower, groupWeightShared(statements, gamma, point, context), contribution
            );
            // The power after the last group is never used.
            if (group != 2) thetaPower = Packed.mul(thetaPower, theta);
        }
    }

    /// @dev Complete a round after its openings have been consumed. Keeping the
    /// opening cursor and calldata out of this phase limits live compiler state.
    function finishRound(
        Transcript.State memory state,
        bytes calldata transcript,
        Config memory config,
        VerificationState memory proofState,
        uint256 index,
        Commitment memory nextCommitment,
        Queries memory queried
    ) private pure {
        (proofState.constraints[index + 1], proofState.target) =
            combineContinuation(state, nextCommitment.ood, proofState.target, queried.values);
        proofState.constraints[index + 1].basePoints = queried.points;
        (proofState.folding[index + 1], proofState.target) = Poly.sumcheck(
            state,
            transcript,
            proofState.target,
            config.nextFold,
            2,
            config.rounds[index].foldingPow
        );
        proofState.commitment = nextCommitment;
    }

    function verify(
        Transcript.State memory state,
        bytes calldata transcript,
        bytes calldata openings,
        Cursor memory cursor,
        Config memory config,
        Commitment memory commitment,
        Statement[] memory statements
    ) internal pure {
        require(config.openingsCodec <= 1, "OPENINGS_CODEC");
        cursor.codec = config.openingsCodec;
        VerificationState memory proofState;
        proofState.commitment = commitment;
        proofState.constraints = new Constraints[](config.rounds.length + 1);
        proofState.folding = new uint256[][](config.rounds.length + 2);
        (proofState.constraints[0], proofState.target) =
            combine(state, join(proofState.commitment.ood, statements), 0, new uint256[](0));
        (proofState.folding[0], proofState.target) = Poly.sumcheck(
            state, transcript, proofState.target, config.firstFold, 2, config.firstPow
        );
        for (uint256 i; i < config.rounds.length; ++i) {
            Round memory params = config.rounds[i];
            Commitment memory nextCommitment =
                parse(state, transcript, params.variables, params.ood);
            Queries memory queried = stir(
                state,
                transcript,
                openings,
                cursor,
                params,
                proofState.commitment,
                proofState.folding[i],
                i == 0
            );
            finishRound(state, transcript, config, proofState, i, nextCommitment, queried);
        }
        uint256[] memory coefficients =
            state.readExtension(transcript, uint256(1) << config.finalRounds);
        Queries memory finalQueries = stir(
            state,
            transcript,
            openings,
            cursor,
            config.finalRound,
            proofState.commitment,
            proofState.folding[config.rounds.length],
            config.rounds.length == 0
        );
        for (uint256 i; i < finalQueries.points.length; ++i) {
            uint256 answer = Poly.hornerBase(coefficients, finalQueries.points[i]);
            require(answer == finalQueries.values[i], "FINAL_STIR");
        }
        (proofState.folding[proofState.folding.length - 1], proofState.target) =
            Poly.sumcheck(state, transcript, proofState.target, config.finalRounds, 2, 0);
        uint256[] memory allPoint = new uint256[](config.variables);
        uint256 written;
        for (uint256 i; i < proofState.folding.length; ++i) {
            for (uint256 j; j < proofState.folding[i].length; ++j) {
                allPoint[written++] = proofState.folding[i][j];
            }
        }
        require(written == config.variables, "FOLDING_DIM");
        uint256 evaluatedWeights;
        uint256 skipped;
        for (uint256 i; i < proofState.constraints.length; ++i) {
            uint256[] memory point = Poly.slice(allPoint, skipped, allPoint.length - skipped);
            evaluatedWeights = EF.add(
                evaluatedWeights,
                evaluateConstraintWeights(proofState.constraints[i], point, i != 0)
            );
            skipped += proofState.folding[i].length;
        }
        uint256 finalValue = Poly.evaluateCoefficients(
            coefficients, Poly.reverse(proofState.folding[proofState.folding.length - 1])
        );
        require(proofState.target == EF.mul(evaluatedWeights, finalValue), "WHIR_FINAL");
    }

    /// @dev Verifies C1's shared WHIR continuation for two separately committed
    /// base-field polynomials. The caller must bind the proof mode, statement
    /// layouts, and batchingPowBits before parsing both roots.
    function verifyTwoCommitments(
        Transcript.State memory state,
        bytes calldata transcript,
        bytes calldata openings,
        Cursor memory cursor,
        Config memory config,
        uint256 batchingPowBits,
        Commitment memory primaryCommitment,
        Statement[] memory primaryStatements,
        Commitment memory secondaryCommitment,
        Statement[] memory secondaryStatements
    ) internal pure {
        require(config.openingsCodec == 1, "OPENINGS_CODEC");
        require(
            config.rounds.length != 0 && config.commitmentOod != 0
                && primaryCommitment.variables == config.variables
                && secondaryCommitment.variables == config.variables
                && primaryCommitment.ood.length == 0 && secondaryCommitment.ood.length == 0,
            "TWO_COMMITMENT_CONFIG"
        );
        require(
            validInitialStatements(primaryStatements, config.variables)
                && validInitialStatements(secondaryStatements, config.variables),
            "INITIAL_STATEMENT"
        );
        cursor.codec = 1;
        TwoCommitmentInitial memory initial = initializeTwoCommitments(
            state,
            transcript,
            config.variables,
            config.commitmentOod,
            batchingPowBits,
            primaryStatements,
            secondaryStatements
        );

        Constraints[] memory constraints = new Constraints[](config.rounds.length);
        uint256[][] memory folding = new uint256[][](config.rounds.length + 2);
        uint256 target = initial.target;
        (folding[0], target) =
            Poly.sumcheck(state, transcript, target, config.firstFold, 2, config.firstPow);

        Commitment memory commitment;
        for (uint256 i; i < config.rounds.length; ++i) {
            Round memory params = config.rounds[i];
            Commitment memory nextCommitment =
                parse(state, transcript, params.variables, params.ood);
            Queries memory queried;
            if (i == 0) {
                queried = stirTwoCommitments(
                    state,
                    transcript,
                    openings,
                    cursor,
                    params,
                    primaryCommitment,
                    secondaryCommitment,
                    folding[0],
                    initial.polynomialRandomness
                );
            } else {
                queried = stirWithCodec(
                    state, transcript, openings, cursor, params, commitment, folding[i], false, true
                );
            }
            (constraints[i], target) =
                combineContinuation(state, nextCommitment.ood, target, queried.values);
            constraints[i].basePoints = queried.points;
            (folding[i + 1], target) =
                Poly.sumcheck(state, transcript, target, config.nextFold, 2, params.foldingPow);
            commitment = nextCommitment;
        }

        uint256[] memory coefficients =
            state.readExtension(transcript, uint256(1) << config.finalRounds);
        Queries memory finalQueries = stirWithCodec(
            state,
            transcript,
            openings,
            cursor,
            config.finalRound,
            commitment,
            folding[config.rounds.length],
            false,
            true
        );
        for (uint256 i; i < finalQueries.points.length; ++i) {
            uint256 answer = Poly.hornerBase(coefficients, finalQueries.points[i]);
            require(answer == finalQueries.values[i], "FINAL_STIR");
        }
        (folding[folding.length - 1], target) =
            Poly.sumcheck(state, transcript, target, config.finalRounds, 2, 0);

        uint256[] memory allPoint = new uint256[](config.variables);
        uint256 written;
        for (uint256 i; i < folding.length; ++i) {
            for (uint256 j; j < folding[i].length; ++j) {
                allPoint[written++] = folding[i][j];
            }
        }
        require(written == config.variables, "FOLDING_DIM");

        uint256 evaluatedWeights;
        {
            uint256 thetaPower = ONE;
            for (uint256 i; i < initial.oodStatements.length; ++i) {
                evaluatedWeights = EF.mulAdd(
                    thetaPower,
                    statementCommon(initial.oodStatements[i], allPoint),
                    evaluatedWeights
                );
                thetaPower = Packed.mul(thetaPower, initial.theta);
            }
            evaluatedWeights = EF.mulAdd(
                thetaPower,
                evaluateGammaStatementWeights(primaryStatements, initial.gamma, allPoint),
                evaluatedWeights
            );
            thetaPower = Packed.mul(thetaPower, initial.theta);
            evaluatedWeights = EF.mulAdd(
                thetaPower,
                evaluateGammaStatementWeights(secondaryStatements, initial.gamma, allPoint),
                evaluatedWeights
            );
        }
        uint256 skipped = folding[0].length;
        for (uint256 i; i < constraints.length; ++i) {
            uint256[] memory point = Poly.slice(allPoint, skipped, allPoint.length - skipped);
            evaluatedWeights =
                EF.add(evaluatedWeights, evaluateContinuationWeights(constraints[i], point));
            skipped += folding[i + 1].length;
        }
        uint256 finalValue =
            Poly.evaluateCoefficients(coefficients, Poly.reverse(folding[folding.length - 1]));
        require(target == EF.mul(evaluatedWeights, finalValue), "WHIR_FINAL");
    }

    /// @dev All three statement groups must be bound by the enclosing protocol.
    function initializeThreeCommitments(
        Transcript.State memory state,
        bytes calldata transcript,
        uint256 variables,
        uint256 oodCount,
        uint256 batchingPowBits,
        Statement[][3] memory groups
    ) internal pure returns (TwoCommitmentInitial memory initial) {
        state.duplex();
        initial.gamma = state.sample();
        uint256[3] memory diagonal;
        for (uint256 i; i < 3; ++i) {
            diagonal[i] = statementValuesGammaSum(groups[i], initial.gamma);
        }
        uint256[] memory crossValues = state.readExtension(transcript, 6);
        state.checkPow(transcript, batchingPowBits);
        state.duplex();
        initial.polynomialRandomness = state.sample();
        uint256[3] memory scalars = [
            ONE,
            initial.polynomialRandomness,
            Packed.mul(initial.polynomialRandomness, initial.polynomialRandomness)
        ];
        state.duplex();
        uint256[] memory oodPoints = state.sampleMany(oodCount);
        uint256[] memory oodAnswers = state.readExtension(transcript, oodCount);
        initial.oodStatements = new Statement[](oodCount);
        // oodPoints (sampleMany), oodAnswers (readExtension) and oodStatements have oodCount
        // entries, so every index i < oodCount below is in range.
        Statement[] memory oodStatements = initial.oodStatements;
        for (uint256 i; i < oodCount; ++i) {
            Statement memory statement =
                dense(variables, Poly.expand(U.get(oodPoints, i), variables), U.get(oodAnswers, i));
            assembly ("memory-safe") { mstore(add(add(oodStatements, 32), shl(5, i)), statement) }
        }
        state.duplex();
        initial.theta = state.sample();
        uint256 thetaPower = ONE;
        for (uint256 i; i < oodCount; ++i) {
            initial.target = EF.mulAdd(thetaPower, U.get(oodAnswers, i), initial.target);
            thetaPower = Packed.mul(thetaPower, initial.theta);
        }
        uint256 pos;
        for (uint256 i; i < 3; ++i) {
            uint256 combined;
            for (uint256 j; j < 3; ++j) {
                uint256 value = i == j ? diagonal[i] : crossValues[pos++];
                combined = EF.mulAdd(scalars[j], value, combined);
            }
            initial.target = EF.mulAdd(thetaPower, combined, initial.target);
            thetaPower = Packed.mul(thetaPower, initial.theta);
        }
    }

    function stirThreeCommitments(
        Transcript.State memory state,
        bytes calldata transcript,
        bytes calldata openings,
        Cursor memory cursor,
        Round memory params,
        Commitment[3] memory commitments,
        uint256[] memory foldPoint,
        uint256 polynomialRandomness
    ) internal pure returns (Queries memory queries) {
        require(cursor.codec == 1 && params.fold == foldPoint.length, "ROUND_DIM");
        for (uint256 i; i < 3; ++i) {
            require(params.variables + params.fold == commitments[i].variables, "ROUND_DIM");
        }
        uint256 width = uint256(1) << params.fold;
        uint256 height = Poly.log2(params.domainSize / width);
        state.checkPow(transcript, params.queryPow);
        uint256[] memory indices = new uint256[](params.queries);
        // i < indices.length in both loops; rowNumbers (Merkle.openThreeBatches) and
        // queries.values have one entry per index.
        for (uint256 i; i < indices.length; ++i) {
            U.put(indices, i, state.sampleIndex(height));
        }
        uint256 weightsPtr;
        if (params.fold == 4) weightsPtr = Folding.prepareTable16(foldPoint, true);
        else if (params.fold == 5) weightsPtr = Folding.prepareTable32(foldPoint, true);
        uint256 primaryOffset = cursor.offset;
        uint256[] memory rowNumbers;
        uint256 batchBytes;
        bytes32[3] memory roots = [commitments[0].root, commitments[1].root, commitments[2].root];
        (rowNumbers, batchBytes, cursor.offset) =
            Merkle.openThreeBatches(openings, cursor.offset, width, height, indices, roots);
        uint256 secondaryOffset = primaryOffset + batchBytes;
        uint256 helperOffset = secondaryOffset + batchBytes;
        queries.points = powBaseMany(params.generator, height, indices);
        queries.values = new uint256[](indices.length);
        uint256 lambdaSquared = Packed.mul(polynomialRandomness, polynomialRandomness);
        for (uint256 i; i < indices.length; ++i) {
            uint256 offset = U.get(rowNumbers, i) * width * 4;
            uint256 primary =
                foldLeaf(openings, primaryOffset + offset, width, foldPoint, true, weightsPtr);
            uint256 secondary =
                foldLeaf(openings, secondaryOffset + offset, width, foldPoint, true, weightsPtr);
            uint256 helper =
                foldLeaf(openings, helperOffset + offset, width, foldPoint, true, weightsPtr);
            U.put(
                queries.values,
                i,
                EF.mulAdd(
                    lambdaSquared,
                    helper,
                    EF.add(primary, Packed.mul(polynomialRandomness, secondary))
                )
            );
        }
    }

    /// @dev Sum over the rounds of evaluateContinuationWeights(constraints[i], round point), where
    /// round i's point is the suffix of `point` after the first folding[0..i] coordinates.
    /// Requires folding.length > constraints.length (threeCommitmentRounds: rounds + 2 > rounds).
    function sumContinuationWeights(
        Constraints[] memory constraints,
        uint256[][] memory folding,
        uint256[] memory point
    ) internal pure returns (uint256 sum) {
        uint256 skipped = folding[0].length;
        // Every round's point is a suffix of `point`, so a round whose point starts an even
        // number of coordinates after the point a cache was prepared for finds its pair forms
        // in that cache from pair (skipped - cacheSkipped) / 2 on (see
        // Arithmetic.evaluateBaseEqFrom); skipped never decreases. An odd distance prepares a
        // new cache. A prepared cache has 5 * pairs + 1 >= 1 entries, so length 0 = none yet.
        uint256[] memory eqCache;
        uint256 cacheSkipped;
        for (uint256 i; i < constraints.length; ++i) {
            uint256[] memory roundPoint = Poly.slice(point, skipped, point.length - skipped);
            if (
                constraints[i].basePoints.length != 0
                    && (eqCache.length == 0 || (skipped - cacheSkipped) & 1 != 0)
            ) {
                eqCache = Arithmetic.prepareBaseEq(roundPoint, 0, roundPoint.length);
                cacheSkipped = skipped;
            }
            sum = EF.add(
                sum,
                continuationWeightsFrom(
                    constraints[i], roundPoint, eqCache, (skipped - cacheSkipped) >> 1
                )
            );
            skipped += folding[i + 1].length;
        }
    }

    /// @dev The rows of `rows` one after another in a new array of `length` entries; reverts
    /// with Panic(0x32) if they hold more. `written` is their total length.
    function concatenate(uint256[][] memory rows, uint256 length)
        internal
        pure
        returns (uint256[] memory out, uint256 written)
    {
        out = new uint256[](length);
        for (uint256 i; i < rows.length; ++i) {
            uint256[] memory row;
            assembly ("memory-safe") { row := mload(add(add(rows, 32), shl(5, i))) } // i < length
            // An element-wise copy (out[written++] = row[j]) reverts with Panic(0x32) at its first
            // write past `length` and nothing else in it can revert: one check per row, same data.
            // written and the row lengths are memory array lengths (< 2^64): no overflow.
            unchecked {
                U.inBounds(written + row.length <= length);
            }
            uint256 copied = written;
            assembly ("memory-safe") {
                mcopy(add(add(out, 32), shl(5, copied)), add(row, 32), shl(5, mload(row)))
            }
            unchecked {
                written += row.length;
            }
        }
    }

    /// @dev What the rounds leave to check: the sumcheck claim, the point it was reduced to,
    /// the weight of the rounds' own constraints there, and the final polynomial's value.
    struct Reduced {
        uint256[] point;
        uint256 target;
        uint256 continuationWeights;
        uint256 finalValue;
    }

    /// @dev First part of the shared opening of the execution, fixed-program and
    /// inverse-helper commitments, each of `config.variables` and without out-of-domain
    /// samples of its own: batches the statements into one sumcheck claim.
    function beginThreeCommitments(
        Transcript.State memory state,
        bytes calldata transcript,
        Config memory config,
        uint256 batchingPowBits,
        Statement[][3] memory groups
    ) internal pure returns (TwoCommitmentInitial memory) {
        require(config.openingsCodec == 1, "OPENINGS_CODEC");
        require(config.rounds.length != 0 && config.commitmentOod != 0, "THREE_COMMITMENT_CONFIG");
        for (uint256 i; i < 3; ++i) {
            require(validInitialStatements(groups[i], config.variables), "INITIAL_STATEMENT");
        }
        return initializeThreeCommitments(
            state, transcript, config.variables, config.commitmentOod, batchingPowBits, groups
        );
    }

    /// @dev Middle part: every sumcheck and query round. Consumes the rest of the transcript
    /// and all openings. It never sees the statements, so it can run in another contract
    /// (LeanVmWhirRounds); `roots` are the three commitments, each of `config.variables`.
    function threeCommitmentRounds(
        Transcript.State memory state,
        bytes calldata transcript,
        bytes calldata openings,
        Config memory config,
        bytes32[3] memory roots,
        uint256 target,
        uint256 polynomialRandomness
    ) internal pure returns (Reduced memory reduced) {
        require(config.openingsCodec == 1 && config.rounds.length != 0, "THREE_COMMITMENT_CONFIG");
        Cursor memory cursor;
        cursor.codec = 1;
        Commitment[3] memory commitments;
        for (uint256 i; i < 3; ++i) {
            commitments[i].variables = config.variables;
            commitments[i].root = roots[i];
        }

        Constraints[] memory constraints = new Constraints[](config.rounds.length);
        uint256[][] memory folding = new uint256[][](config.rounds.length + 2);
        (folding[0], target) =
            Poly.sumcheck(state, transcript, target, config.firstFold, 2, config.firstPow);

        Commitment memory commitment;
        for (uint256 i; i < config.rounds.length; ++i) {
            Round memory params = config.rounds[i];
            Commitment memory nextCommitment =
                parse(state, transcript, params.variables, params.ood);
            Queries memory queried;
            if (i == 0) {
                queried = stirThreeCommitments(
                    state,
                    transcript,
                    openings,
                    cursor,
                    params,
                    commitments,
                    folding[0],
                    polynomialRandomness
                );
            } else {
                queried = stirWithCodec(
                    state, transcript, openings, cursor, params, commitment, folding[i], false, true
                );
            }
            (constraints[i], target) =
                combineContinuation(state, nextCommitment.ood, target, queried.values);
            constraints[i].basePoints = queried.points;
            (folding[i + 1], target) =
                Poly.sumcheck(state, transcript, target, config.nextFold, 2, params.foldingPow);
            commitment = nextCommitment;
        }

        uint256[] memory coefficients =
            state.readExtension(transcript, uint256(1) << config.finalRounds);
        Queries memory finalQueries = stirWithCodec(
            state,
            transcript,
            openings,
            cursor,
            config.finalRound,
            commitment,
            folding[config.rounds.length],
            false,
            true
        );
        require(
            Poly.hornerBaseAllEqual(coefficients, finalQueries.points, finalQueries.values),
            "FINAL_STIR"
        );
        (folding[folding.length - 1], reduced.target) =
            Poly.sumcheck(state, transcript, target, config.finalRounds, 2, 0);
        state.finish(transcript);
        require(cursor.offset == openings.length, "UNUSED_OPENINGS");

        uint256 written;
        (reduced.point, written) = concatenate(folding, config.variables);
        require(written == config.variables, "FOLDING_DIM");

        reduced.continuationWeights = sumContinuationWeights(constraints, folding, reduced.point);
        reduced.finalValue =
            Poly.evaluateCoefficients(coefficients, Poly.reverse(folding[folding.length - 1]));
    }

    /// @dev Last part: the statements' weights at the point the rounds reduced to.
    function finishThreeCommitments(
        TwoCommitmentInitial memory initial,
        Statement[][3] memory groups,
        Reduced memory reduced
    ) internal pure {
        uint256 evaluatedWeights = reduced.continuationWeights;
        uint256 thetaPower = ONE;
        for (uint256 i; i < initial.oodStatements.length; ++i) {
            evaluatedWeights = EF.mulAdd(
                thetaPower,
                statementCommon(_statementAt(initial.oodStatements, i), reduced.point), // i < length
                evaluatedWeights
            );
            thetaPower = Packed.mul(thetaPower, initial.theta);
        }
        evaluatedWeights = EF.add(
            evaluatedWeights,
            evaluateThreeGroupWeights(
                groups, initial.gamma, initial.theta, thetaPower, reduced.point
            )
        );
        require(reduced.target == EF.mul(evaluatedWeights, reduced.finalValue), "WHIR_FINAL");
    }
}
