// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { KoalaBearExt5 as E } from "../field/KoalaBearExt5.sol";
import { KoalaBearExt5Shared as Shared } from "../field/KoalaBearExt5Shared.sol";
import { KoalaBearPackedField as Packed } from "../field/KoalaBearPackedField.sol";
import { LeanVmAirLinear as Linear } from "./LeanVmAirLinear.sol";
import { LeanVmPoseidonAirConstants as C } from "./LeanVmPoseidonAirConstants.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";

/// @notice Evaluates the three LeanVM AIRs at extension-field column evaluations.
/// @dev Every word uses KoalaBearExt5's packed encoding. Alpha powers are already
/// sliced for the table, in constraint emission order. The bus equality vector has 16 entries.
/// The *Constraints functions return the constraint values themselves, so that a caller
/// with consecutive alpha powers can combine them by Horner's rule.
/// They read their inputs unchecked after one length check at entry, which reverts with the
/// Panic(0x32) of the checked reads: those read every flat and shift index below the table's
/// column and shift counts and betaEq[15] unconditionally, and nothing in them reverts otherwise
/// (but see poseidonConstraints).
library LeanVmAir {
    // The out-of-line add/sub (bit-identical to KoalaBearExt5's inline ones): with the inline
    // copies the AIR, with its doubling Horner sums and Karatsuba product, pushes
    // LeanVmConstraints past EIP-170 at its optimizer runs (27,696 bytes; 23,716 with these).
    using { Shared.add, Shared.sub, E.square, E.mulBase, Packed.mul } for uint256;

    uint256 internal constant ONE = uint256(1) << 224;

    /// @dev Constraint values in emission order.
    struct Evaluator {
        uint256[] values;
        uint256 index;
    }

    error AirInputLength();
    error AirConstraintCount();

    function evalExecution(
        uint256[] memory flat,
        uint256[] memory shift,
        uint256[] memory alphas,
        uint256[] memory betaEq
    ) internal pure returns (uint256) {
        _checkInputs(flat, shift, alphas, betaEq, 20, 2, 14);
        return evalExecutionTrusted(flat, shift, alphas, betaEq);
    }

    /// @dev Inputs must be canonical and have the fixed execution AIR dimensions.
    function evalExecutionTrusted(
        uint256[] memory flat,
        uint256[] memory shift,
        uint256[] memory alphas,
        uint256[] memory betaEq
    ) internal pure returns (uint256) {
        return _weighted(alphas, executionConstraints(flat, shift, betaEq));
    }

    /// @dev The 14 constraint values; the first two belong to the bus.
    function executionConstraints(
        uint256[] memory flat,
        uint256[] memory shift,
        uint256[] memory betaEq
    ) internal pure returns (uint256[] memory) {
        U.inBounds(flat.length > 19 && shift.length > 1 && betaEq.length > 15);
        Evaluator memory e = _start(14);
        // Constant bounds: every index below is below its array length (flat, shift:
        // the table dimensions; betaEq: 16; static arrays: their declared length).
        unchecked {
            uint256[3] memory nf;
            uint256[3] memory nu;
            for (uint256 i; i < 3; ++i) {
                uint256 fpFlag = U.get(flat, i == 2 ? 14 : 15);
                uint256 n = ONE.sub(U.get(flat, 11 + i)).sub(fpFlag);
                _set(nf, i, n);
                _set(
                    nu,
                    i,
                    U.get(flat, 11 + i)
                        .mul(U.get(flat, 8 + i))
                        .add(n.mul(U.get(flat, 5 + i)))
                        .add(fpFlag.mul(U.get(flat, 1).add(U.get(flat, 8 + i))))
                );
            }
            uint256 flagAdd = _double(U.get(flat, 18)).sub(U.get(flat, 18).square());
            uint256 flagDeref = U.get(flat, 18).mul(U.get(flat, 18).sub(ONE)).mulBase(1_065_353_217);
            uint256 flagPrecompile =
                ONE.sub(flagAdd).sub(U.get(flat, 16)).sub(flagDeref).sub(U.get(flat, 17));
            _bus(e, betaEq, flagPrecompile, U.get(flat, 19), nu[0], nu[1], nu[2]);
            for (uint256 i; i < 3; ++i) {
                _zero(
                    e,
                    _get(nf, i).mul(U.get(flat, 2 + i).sub(U.get(flat, 1).add(U.get(flat, 8 + i))))
                );
            }
            _zero(e, flagAdd.mul(nu[1].sub(nu[0].add(nu[2]))));
            _zero(e, U.get(flat, 16).mul(nu[1].sub(nu[0].mul(nu[2]))));
            _zero(e, flagDeref.mul(U.get(flat, 3).sub(U.get(flat, 5).add(U.get(flat, 9)))));
            _zero(e, flagDeref.mul(U.get(flat, 6).sub(nu[2])));
            uint256 jumping = U.get(flat, 17).mul(nu[0]);
            _zero(e, jumping.mul(nu[0].sub(ONE)));
            _zero(e, jumping.mul(U.get(shift, 0).sub(nu[1])));
            _zero(e, jumping.mul(U.get(shift, 1).sub(nu[2])));
            _zero(e, ONE.sub(jumping).mul(U.get(shift, 0).sub(U.get(flat, 0).add(ONE))));
            _zero(e, ONE.sub(jumping).mul(U.get(shift, 1).sub(U.get(flat, 1))));
        }
        return _finish(e);
    }

    function evalExtension(
        uint256[] memory flat,
        uint256[] memory shift,
        uint256[] memory alphas,
        uint256[] memory betaEq
    ) internal pure returns (uint256) {
        _checkInputs(flat, shift, alphas, betaEq, 29, 13, 35);
        return evalExtensionTrusted(flat, shift, alphas, betaEq);
    }

    /// @dev Inputs must be canonical and have the fixed extension AIR dimensions.
    function evalExtensionTrusted(
        uint256[] memory flat,
        uint256[] memory shift,
        uint256[] memory alphas,
        uint256[] memory betaEq
    ) internal pure returns (uint256) {
        return _weighted(alphas, extensionConstraints(flat, shift, betaEq));
    }

    /// @dev The 35 constraint values; the first two belong to the bus.
    function extensionConstraints(
        uint256[] memory flat,
        uint256[] memory shift,
        uint256[] memory betaEq
    ) internal pure returns (uint256[] memory) {
        U.inBounds(flat.length > 28 && shift.length > 12 && betaEq.length > 15);
        Evaluator memory e = _start(35);
        // Constant bounds: every index below is below its array length (flat, shift:
        // the table dimensions; betaEq: 16; static arrays: their declared length).
        unchecked {
            // 4 flat[0] + 8 flat[3] + 16 flat[4] + 32 flat[5] + 64 flat[2], doubling Horner.
            uint256 domain = _double(U.get(flat, 2)).add(U.get(flat, 5));
            domain = _double(domain).add(U.get(flat, 4));
            domain = _double(domain).add(U.get(flat, 3));
            domain = _double(_double(_double(domain).add(U.get(flat, 0))));
            _bus(
                e,
                betaEq,
                U.get(flat, 1).mul(U.get(flat, 3).add(U.get(flat, 4)).add(U.get(flat, 5))),
                domain,
                U.get(flat, 6),
                U.get(flat, 7),
                U.get(flat, 13)
            );
            _bool(e, U.get(flat, 0));
            _bool(e, U.get(flat, 1));
            _bool(e, U.get(flat, 3));
            _bool(e, U.get(flat, 4));
            _bool(e, U.get(flat, 5));
            uint256 isEe = ONE.sub(U.get(flat, 0));
            uint256 notStart = ONE.sub(U.get(shift, 1));
            uint256[5] memory a;
            uint256[5] memory b;
            uint256[5] memory tail;
            for (uint256 k; k < 5; ++k) {
                _set(a, k, k == 0 ? U.get(flat, 14) : U.get(flat, 14 + k).mul(isEe));
                _set(b, k, U.get(flat, 19 + k));
                _set(tail, k, U.get(shift, 8 + k).mul(notStart));
            }
            uint256[5] memory product = _quinticProduct(a, b);
            for (uint256 k; k < 5; ++k) {
                _zero(
                    e,
                    U.get(flat, 8 + k)
                        .sub(_get(a, k).add(_get(b, k)).add(_get(tail, k)))
                        .mul(U.get(flat, 3))
                );
            }
            for (uint256 k; k < 5; ++k) {
                _zero(
                    e,
                    U.get(flat, 8 + k).sub(_get(product, k).add(_get(tail, k))).mul(U.get(flat, 4))
                );
            }
            uint256[5] memory equality;
            for (uint256 k; k < 5; ++k) {
                _set(equality, k, _double(_get(product, k)).sub(_get(a, k)).sub(_get(b, k)));
            }
            equality[0] = equality[0].add(ONE);
            tail[0] = tail[0].add(U.get(shift, 1));
            uint256[5] memory eqProduct = _quinticProduct(equality, tail);
            for (uint256 k; k < 5; ++k) {
                _zero(e, U.get(flat, 8 + k).sub(_get(eqProduct, k)).mul(U.get(flat, 5)));
            }
            for (uint256 k; k < 5; ++k) {
                _zero(e, U.get(flat, 8 + k).sub(U.get(flat, 24 + k)).mul(U.get(flat, 1)));
            }
            _zero(e, notStart.mul(U.get(flat, 2).sub(U.get(shift, 2).add(ONE))));
            _zero(e, notStart.mul(U.get(flat, 0).sub(U.get(shift, 0))));
            _zero(e, notStart.mul(U.get(flat, 3).sub(U.get(shift, 3))));
            _zero(e, notStart.mul(U.get(flat, 4).sub(U.get(shift, 4))));
            _zero(e, notStart.mul(U.get(flat, 5).sub(U.get(shift, 5))));
            _zero(
                e,
                notStart.mul(
                    U.get(shift, 6)
                        .sub(U.get(flat, 6))
                        .sub(U.get(flat, 0).add(_double(_double(isEe)).add(isEe)))
                )
            );
            _zero(e, notStart.mul(U.get(shift, 7).sub(U.get(flat, 7)).sub(E.fromBase(5))));
            _zero(e, U.get(shift, 1).mul(U.get(flat, 2).sub(ONE)));
        }
        return _finish(e);
    }

    function evalPoseidon(
        uint256[] memory flat,
        uint256[] memory shift,
        uint256[] memory alphas,
        uint256[] memory betaEq
    ) internal pure returns (uint256) {
        _checkInputs(flat, shift, alphas, betaEq, 110, 0, 96);
        return evalPoseidonTrusted(flat, shift, alphas, betaEq);
    }

    /// @dev Inputs must be canonical and have the fixed Poseidon AIR dimensions.
    function evalPoseidonTrusted(
        uint256[] memory flat,
        uint256[] memory,
        uint256[] memory alphas,
        uint256[] memory betaEq
    ) internal pure returns (uint256) {
        return _weighted(alphas, poseidonConstraints(flat, betaEq));
    }

    /// @dev The 96 constraint values; the first two belong to the bus.
    function poseidonConstraints(uint256[] memory flat, uint256[] memory betaEq)
        internal
        pure
        returns (uint256[] memory)
    {
        // With 58 <= flat.length < 78 the checked reads before Linear.partialRounds stayed in
        // bounds and partialRounds itself reverts (MatrixConstantsLength); kept as it was.
        unchecked {
            U.inBounds(betaEq.length > 15 && (flat.length > 109 || flat.length - 58 < 20));
        }
        Evaluator memory e = _start(96);
        // Constant bounds: every index below is below its array length (flat, shift:
        // the table dimensions; betaEq: 16; static arrays: their declared length).
        unchecked {
            // 3 + 2 flat[9] + 4 flat[4] + 8 flat[5] + 16 flat[5] flat[6], doubling Horner.
            uint256 domain = _double(U.get(flat, 5).mul(U.get(flat, 6))).add(U.get(flat, 5));
            domain = _double(domain).add(U.get(flat, 4));
            domain = _double(domain).add(U.get(flat, 9));
            domain = _double(domain).add(E.fromBase(3));
            uint256 notLeft = ONE.sub(U.get(flat, 5));
            uint256 nuA = U.get(flat, 8).sub(_double(_double(notLeft)));
            _bus(e, betaEq, U.get(flat, 0), domain, nuA, U.get(flat, 1), U.get(flat, 2));
            _bool(e, U.get(flat, 0));
            _bool(e, U.get(flat, 3));
            _bool(e, U.get(flat, 4));
            _bool(e, U.get(flat, 5));
            _bool(e, U.get(flat, 9));
            _zero(e, U.get(flat, 9).mul(U.get(flat, 3)));
            _zero(e, U.get(flat, 4).mul(U.get(flat, 3)));
            _zero(
                e, ONE.sub(U.get(flat, 9)).mul(ONE.sub(U.get(flat, 4))).mul(ONE.sub(U.get(flat, 3)))
            );
            _zero(e, U.get(flat, 5).mul(U.get(flat, 6).sub(U.get(flat, 7))));
            _zero(e, notLeft.mul(nuA.sub(U.get(flat, 7))));

            bytes memory constants = C.values();
            uint256[16] memory state;
            for (uint256 i; i < 16; ++i) {
                _set(state, i, U.get(flat, 10 + i));
            }
            for (uint256 r; r < 2; ++r) {
                state = _fullRoundPair(state, constants, C.INITIAL + r * 32);
                for (uint256 i; i < 16; ++i) {
                    uint256 post = U.get(flat, 26 + r * 16 + i);
                    _zero(e, _get(state, i).sub(post));
                    _set(state, i, post);
                }
            }
            for (uint256 i; i < 16; ++i) {
                _set(
                    state,
                    i,
                    _get(state, i).add(E.fromBase(_constant(constants, C.SPARSE_FIRST_RC + i)))
                );
            }
            state = _matrix(state, constants, C.SPARSE_M_I);
            uint256[20] memory cubes = Linear.partialRounds(
                state, flat, 58, constants, C.SPARSE_SCALAR_RC, C.SPARSE_FIRST_ROW, C.SPARSE_V
            );
            for (uint256 r; r < 20; ++r) {
                _zero(e, _get(cubes, r).sub(U.get(flat, 58 + r)));
            }
            state = _fullRoundPair(state, constants, C.FINAL);
            for (uint256 i; i < 16; ++i) {
                uint256 post = U.get(flat, 78 + i);
                _zero(e, _get(state, i).sub(post));
                _set(state, i, post);
            }
            state = _fullRoundPair(state, constants, C.FINAL + 32);
            uint256 feedforward = ONE.sub(U.get(flat, 9));
            uint256 gateLo = ONE.sub(U.get(flat, 3));
            uint256 gateHi = ONE.sub(U.get(flat, 4)).sub(U.get(flat, 3));
            for (uint256 i; i < 8; ++i) {
                uint256 difference = _get(state, i)
                    .add(feedforward.mul(U.get(flat, 10 + i)))
                    .sub(U.get(flat, 94 + i));
                _zero(e, i < 4 ? difference : gateLo.mul(difference));
                _zero(e, gateHi.mul(_get(state, 8 + i).sub(U.get(flat, 102 + i))));
            }
        }
        return _finish(e);
    }

    function _checkInputs(
        uint256[] memory flat,
        uint256[] memory shift,
        uint256[] memory alphas,
        uint256[] memory betaEq,
        uint256 columns,
        uint256 shifts,
        uint256 constraints
    ) private pure {
        if (
            flat.length != columns || shift.length != shifts || alphas.length != constraints
                || betaEq.length != 16
        ) {
            revert AirInputLength();
        }
        _validate(flat);
        _validate(shift);
        _validate(alphas);
        _validate(betaEq);
    }

    /// @dev 2 * value; equals value.mulBase(2) for canonical values.
    function _double(uint256 value) private pure returns (uint256) {
        return value.add(value);
    }

    function _start(uint256 count) private pure returns (Evaluator memory e) {
        e.values = new uint256[](count);
    }

    function _validate(uint256[] memory values) private pure {
        for (uint256 i; i < values.length; ++i) {
            E.validatePacked(values[i]);
        }
    }

    /// @dev Each constraint set calls _zero a fixed number of times (straight-line code with
    /// constant loop bounds), equal to its _start(count); _finish still checks index == length.
    function _zero(Evaluator memory e, uint256 value) private pure {
        uint256[] memory values = e.values;
        unchecked {
            U.put(values, e.index++, value);
        }
    }

    function _bool(Evaluator memory e, uint256 value) private pure {
        _zero(e, value.mul(ONE.sub(value)));
    }

    function _bus(
        Evaluator memory e,
        uint256[] memory betaEq,
        uint256 multiplicity,
        uint256 domain,
        uint256 a,
        uint256 b,
        uint256 c
    ) private pure {
        _zero(e, multiplicity);
        _zero(
            e,
            U.get(betaEq, 0)
                .mul(a)
                .add(U.get(betaEq, 1).mul(b))
                .add(U.get(betaEq, 2).mul(c))
                .add(U.get(betaEq, 15).mul(domain))
        );
    }

    function _finish(Evaluator memory e) private pure returns (uint256[] memory) {
        if (e.index != e.values.length) revert AirConstraintCount();
        return e.values;
    }

    function _weighted(uint256[] memory alphas, uint256[] memory values)
        private
        pure
        returns (uint256 sum)
    {
        if (alphas.length != values.length) revert AirConstraintCount();
        for (uint256 i; i < values.length; ++i) {
            sum = sum.add(alphas[i].mul(values[i]));
        }
    }

    /// @dev The five coefficients are themselves extension-field values at the AIR point.
    /// The degree-8 product of a and b by Karatsuba over the split a = L + x^3 H (L three terms,
    /// H two): c = LL' + x^3 ((L + H)(L' + H') - LL' - HH') + x^6 HH', with three-term Karatsuba
    /// for LL' and (L + H)(L' + H') (sharing their top product a2 b2) and two-term for HH':
    /// 14 products instead of 25. Every coefficient is the same element of the field (a
    /// commutative ring identity), and add, sub and mul return the canonical representative,
    /// so for canonical a and b the result is bit-identical to the schoolbook product.
    function _quinticProduct(uint256[5] memory a, uint256[5] memory b)
        private
        pure
        returns (uint256[5] memory result)
    {
        uint256[9] memory product;
        uint256 pp;
        assembly ("memory-safe") {
            pp := product
        }
        uint256 top = a[2].mul(b[2]);
        // LL' into product[0..3] (its x^4 coefficient is `top`).
        _karatsuba3(pp, a[0], a[1], a[2], b[0], b[1], b[2], top);
        uint256[4] memory z;
        uint256 pz;
        assembly ("memory-safe") {
            pz := z
        }
        // (L + H)(L' + H') into z[0..3] (its x^4 coefficient is `top` as well).
        _karatsuba3(
            pz, a[0].add(a[3]), a[1].add(a[4]), a[2], b[0].add(b[3]), b[1].add(b[4]), b[2], top
        );
        // HH' = y0 + y1 x + y2 x^2.
        uint256 y0 = a[3].mul(b[3]);
        uint256 y2 = a[4].mul(b[4]);
        uint256 y1 = a[3].add(a[4]).mul(b[3].add(b[4])).sub(y0).sub(y2);
        // The middle part m = z - LL' - HH' (m4 = top - top = 0), added at x^3.
        uint256 x3 = product[3];
        product[3] = x3.add(z[0].sub(product[0]).sub(y0));
        product[4] = top.add(z[1].sub(product[1]).sub(y1));
        product[5] = z[2].sub(product[2]).sub(y2);
        product[6] = z[3].sub(x3).add(y0);
        product[7] = y1;
        product[8] = y2;
        // Constant bounds: k - 5, k - 3, k <= 8 for 5 <= k <= 8 index product[9].
        unchecked {
            for (uint256 k = 8; k >= 5; --k) {
                uint256 t = _word(pp, k);
                _setWord(pp, k - 5, _word(pp, k - 5).add(t));
                _setWord(pp, k - 3, _word(pp, k - 3).sub(t));
            }
        }
        // i < 5 indexes both.
        unchecked {
            for (uint256 i; i < 5; ++i) {
                _set(result, i, _word(pp, i));
            }
        }
    }

    /// @dev Coefficients 0..3 of (u0 + u1 x + u2 x^2)(v0 + v1 x + v2 x^2) at out[0..3], given
    /// p2 = u2 v2 (the x^4 coefficient), by three-term Karatsuba (5 more products).
    function _karatsuba3(
        uint256 out,
        uint256 u0,
        uint256 u1,
        uint256 u2,
        uint256 v0,
        uint256 v1,
        uint256 v2,
        uint256 p2
    ) private pure {
        uint256 p0 = u0.mul(v0);
        uint256 p1 = u1.mul(v1);
        _setWord(out, 0, p0);
        _setWord(out, 1, u0.add(u1).mul(v0.add(v1)).sub(p0).sub(p1));
        _setWord(out, 2, u0.add(u2).mul(v0.add(v2)).sub(p0).sub(p2).add(p1));
        _setWord(out, 3, u1.add(u2).mul(v1.add(v2)).sub(p1).sub(p2));
    }

    function _get(uint256[3] memory a, uint256 i) private pure returns (uint256 v) {
        assembly ("memory-safe") { v := mload(add(a, shl(5, i))) }
    }

    function _set(uint256[3] memory a, uint256 i, uint256 v) private pure {
        assembly ("memory-safe") { mstore(add(a, shl(5, i)), v) }
    }

    function _get(uint256[5] memory a, uint256 i) private pure returns (uint256 v) {
        assembly ("memory-safe") { v := mload(add(a, shl(5, i))) }
    }

    function _set(uint256[5] memory a, uint256 i, uint256 v) private pure {
        assembly ("memory-safe") { mstore(add(a, shl(5, i)), v) }
    }

    function _get(uint256[16] memory a, uint256 i) private pure returns (uint256 v) {
        assembly ("memory-safe") { v := mload(add(a, shl(5, i))) }
    }

    function _set(uint256[16] memory a, uint256 i, uint256 v) private pure {
        assembly ("memory-safe") { mstore(add(a, shl(5, i)), v) }
    }

    function _get(uint256[20] memory a, uint256 i) private pure returns (uint256 v) {
        assembly ("memory-safe") { v := mload(add(a, shl(5, i))) }
    }

    function _word(uint256 base, uint256 index) private pure returns (uint256 value) {
        assembly ("memory-safe") { value := mload(add(base, shl(5, index))) }
    }

    function _setWord(uint256 base, uint256 index, uint256 value) private pure {
        assembly ("memory-safe") { mstore(add(base, shl(5, index)), value) }
    }

    function _constant(bytes memory values, uint256 index) private pure returns (uint256 value) {
        assembly ("memory-safe") { value := shr(224, mload(add(add(values, 32), mul(index, 4)))) }
    }

    function _fullRoundPair(uint256[16] memory state, bytes memory constants, uint256 offset)
        private
        pure
        returns (uint256[16] memory)
    {
        Linear.fullRoundPair(state, constants, offset);
        return state;
    }

    function _matrix(uint256[16] memory state, bytes memory constants, uint256 offset)
        private
        pure
        returns (uint256[16] memory result)
    {
        Linear.matrix16(state, constants, offset, result);
    }
}
