// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { KoalaBearExt5 as EF } from "../field/KoalaBearExt5.sol";
import { KoalaBearPackedField as Packed } from "../field/KoalaBearPackedField.sol";
import { LeanVmAir as Air } from "./LeanVmAir.sol";
import { LeanVmPolynomial as Poly } from "./LeanVmPolynomial.sol";
import { LeanVmPackedPolynomial as PackedPoly } from "./LeanVmPackedPolynomial.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";

/// @dev Group kinds are memory, bytecode, execution, extension operations and Poseidon.
/// All values are canonical packed quintic elements authenticated by the enclosing PCS.
library LeanVmGroupedLogUp {
    using { EF.add, EF.sub, EF.mulBase, EF.square, Packed.mul } for uint256;
    uint256 internal constant ONE = uint256(1) << 224;

    struct Layout {
        uint256[5] heights;
        uint256[5] order;
        uint256[5] helperOffsets;
        uint256[3] tableOffsets;
        uint256 maximum;
        uint256 memoryLog;
        uint256 bytecodeLog;
        uint256 variables;
    }

    struct Challenges {
        uint256 gamma;
        uint256[] betaEq;
        uint256[] equality;
        uint256 alpha;
        uint256 balance;
    }

    struct Claims {
        uint256[][5] values;
        uint256[][5] points;
    }

    function columns(uint256 table) internal pure returns (uint256) {
        return table == 0 ? 20 : (table == 1 ? 29 : 110);
    }

    function shifts(uint256 table) internal pure returns (uint256) {
        return table == 0 ? 2 : (table == 1 ? 13 : 0);
    }

    function groups(uint256 kind) internal pure returns (uint256) {
        return kind == 3 ? 2 : (kind == 4 ? 5 : 1);
    }

    function helperStart(uint256 kind) internal pure returns (uint256) {
        return kind < 2 ? 16 : columns(kind - 2);
    }

    function claimCount(uint256 kind) internal pure returns (uint256) {
        return helperStart(kind) + 5 * groups(kind) + (kind < 2 ? 0 : shifts(kind - 2));
    }

    function max(uint256 a, uint256 b) private pure returns (uint256) {
        return a > b ? a : b;
    }

    function layoutOf(uint256[] memory dimensions, uint256 bytecodeLog, uint256 variables)
        internal
        pure
        returns (Layout memory out)
    {
        out.memoryLog = dimensions[1];
        out.bytecodeLog = bytecodeLog;
        out.variables = variables;
        require(
            out.memoryLog >= 16 && out.memoryLog <= 26 && bytecodeLog >= 8 && bytecodeLog <= 22,
            "GROUPED_DIM"
        );
        out.heights[0] = out.memoryLog - 3;
        out.heights[1] = bytecodeLog - 3;
        uint256 maximumTable;
        for (uint256 table; table < 3; ++table) {
            uint256 h = dimensions[table + 2];
            require(h >= 8 && h <= (table == 0 ? 26 : 22), "GROUPED_TABLE_DIM");
            out.heights[table + 2] = h;
            maximumTable = max(maximumTable, h);
        }
        require(out.memoryLog >= max(maximumTable, bytecodeLog), "GROUPED_MEMORY_HEIGHT");
        for (uint256 i; i < 5; ++i) {
            out.order[i] = i;
        }
        for (uint256 i; i < 5; ++i) {
            for (uint256 j = i + 1; j < 5; ++j) {
                uint256 a = out.order[i];
                uint256 b = out.order[j];
                if (out.heights[b] > out.heights[a] || (out.heights[a] == out.heights[b] && b < a))
                {
                    out.order[i] = b;
                    out.order[j] = a;
                }
            }
        }
        out.maximum = out.heights[out.order[0]];
        uint256 helperOffset;
        uint256 tableOffset =
            (uint256(2) << out.memoryLog) + (uint256(1) << max(maximumTable, bytecodeLog));
        for (uint256 i; i < 5; ++i) {
            uint256 kind = out.order[i];
            uint256 h = out.heights[kind];
            out.helperOffsets[kind] = helperOffset;
            helperOffset += (5 * groups(kind)) << h;
            if (kind >= 2) {
                out.tableOffsets[kind - 2] = tableOffset;
                tableOffset += columns(kind - 2) << h;
            }
        }
        require(
            variables > 0 && variables < 32 && helperOffset <= uint256(1) << variables,
            "GROUPED_HELPER_SIZE"
        );
        require(
            tableOffset > uint256(1) << (variables - 1) && tableOffset <= uint256(1) << variables,
            "GROUPED_STACK_SIZE"
        );
    }

    function eqValues(uint256[] memory point) internal pure returns (uint256[] memory) {
        return PackedPoly.eqTable(point, 0, point.length);
    }

    /// @dev sum_i point[i] 2^(n - 1 - i) by the doubling Horner rule. The former form, with
    /// point[i].mulBase(1 << (n - 1 - i)), reverted at the first i whose shift lay in [31, 255]
    /// (shifts past 255 are zero), i.e. exactly when n > 31; the same error is kept.
    function integerMle(uint256[] memory point) private pure returns (uint256 out) {
        uint256 n = point.length;
        if (n > 31) revert EF.BaseScalarOutOfRange(uint256(1) << (n > 256 ? 255 : n - 1));
        // i < n = point.length.
        unchecked {
            for (uint256 i; i < n; ++i) {
                out = out.add(out).add(U.get(point, i));
            }
        }
    }

    /// @dev The first i in 1..7 with i << height outside the base field (EF.fromBase reverts
    /// on it), or 8. 7 << 28 < p; past 255 every shift is zero.
    function firstUnencodable(uint256 height) private pure returns (uint256 i) {
        if (height < 29) return 8;
        for (i = 1; i < 8 && (i << height) < 2_130_706_433; ++i) { }
    }

    /// @dev Multiplies by the extension generator X, using X^5 = 1 - X^2.
    function timesX(uint256 value) private pure returns (uint256) {
        uint256 top = (value >> 96) & 0xffffffff;
        return EF.sub(((value >> 32) & ~uint256(type(uint96).max)) | (top << 224), top << 160);
    }

    /// @dev values[start] + values[start + 1] X + ... + values[start + 4] X^4.
    /// Callers ensure start + 4 < values.length (see section).
    function helper(uint256[] memory values, uint256 start) private pure returns (uint256 out) {
        unchecked {
            out = U.get(values, start + 4);
            for (uint256 k = 4; k != 0; --k) {
                out = U.get(values, start + k - 1).add(timesX(out));
            }
        }
    }

    /// @dev base^exponent for exponent >= 1.
    function power(uint256 base, uint256 exponent) private pure returns (uint256 out) {
        uint256 bit = 1;
        while (bit <= exponent >> 1) bit <<= 1;
        out = base;
        while (bit > 1) {
            bit >>= 1;
            out = out.square();
            if (exponent & bit != 0) out = out.mul(base);
        }
    }

    /// @dev For kind >= 2, `air` holds the table's AIR constraint values, whose first two are
    /// the bus multiplicity and fingerprint (LeanVmAir._bus): the virtual bus fraction is
    /// -multiplicity / (gamma - fingerprint), +multiplicity for the execution table.
    function fractions(
        uint256 kind,
        uint256 height,
        uint256[] memory point,
        uint256[] memory f,
        Challenges memory c,
        uint256[] memory air
    ) private pure returns (uint256[] memory nums, uint256[] memory dens) {
        uint256 count = kind < 2 ? 8 : (kind == 2 ? 5 : (kind == 3 ? 16 : 33));
        nums = new uint256[](count);
        dens = new uint256[](count);
        uint256[] memory beta = c.betaEq;
        if (kind < 2) {
            uint256 busAddress = integerMle(point);
            // Shape checks hoisted from the reads of the former loop, in its failure order:
            // iteration i read beta[0..15], f[2i] and f[2i + 1] after EF.fromBase(i << height),
            // which reverted first at i = `bad`; section's helper then reads f[16..20].
            uint256 bad = firstUnencodable(height);
            U.inBounds(beta.length > 15 && f.length >= 2 * bad);
            if (bad < 8) revert EF.BaseScalarOutOfRange(bad << height);
            U.inBounds(f.length > 20);
            unchecked {
                // b (beta[0] or beta[12]) times busAddress + fromBase(i << height), as
                // b * busAddress plus i times b * 2^height: every i << height < p here (or all
                // are zero past 255), and the field is a ring, so the canonical results agree.
                uint256 b = U.get(beta, kind == 0 ? 0 : 12);
                uint256 step = b.mulBase(uint256(1) << height);
                uint256 term = b.mul(busAddress);
                uint256 last = U.get(beta, 15);
                if (kind == 1) last = last.add(last);
                for (uint256 i; i < 8; ++i) {
                    uint256 fingerprint = kind == 0
                        ? term.add(U.get(beta, 1).mul(U.get(f, 2 * i))).add(last)
                        : U.get(f, 2 * i).add(term).add(last);
                    // i < 8 = count = nums.length = dens.length for kind < 2.
                    U.put(nums, i, EF.sub(0, U.get(f, 2 * i + 1)));
                    U.put(dens, i, c.gamma.sub(fingerprint));
                    term = term.add(step);
                }
            }
            return (nums, dens);
        }
        // air.length >= 14 (14, 35, 96 for kinds 2, 3, 4).
        uint256 numerator = U.get(air, 0);
        uint256 fp = U.get(air, 1);
        if (kind != 2) numerator = EF.sub(0, numerator);
        // count >= 5 = nums.length = dens.length; i < count. For kind >= 2, section's
        // slices ensure f.length >= claimCount(kind) (27, 52, 135), above every index read
        // below (at most 19, 28, 109), and the AIR above checked beta.length >= 16.
        U.put(nums, 0, numerator);
        U.put(dens, 0, c.gamma.sub(fp));
        unchecked {
            // beta[0] * (f[column] + k) for the k-th address of a run starting at f[column],
            // as beta[0] * f[column] plus k additions of beta[0] (exact in the field).
            uint256 term;
            for (uint256 i = 1; i < count; ++i) {
                U.put(nums, i, ONE);
                if (kind == 2 && i == 1) {
                    fp = U.get(beta, 12).mul(U.get(f, 0)).add(U.get(beta, 15).add(U.get(beta, 15)));
                    for (uint256 k; k < 12; ++k) {
                        fp = fp.add(U.get(beta, k).mul(U.get(f, 8 + k)));
                    }
                } else {
                    // Nonzero where a run of addresses f[column] + 0, 1, ... starts.
                    uint256 column;
                    uint256 value;
                    if (kind == 2) {
                        column = i;
                        value = U.get(f, i + 3);
                    } else if (kind == 3) {
                        // Runs of five at 6, 7, 13; values f[14 + 5 * section + k] = f[13 + i].
                        if ((i - 1) % 5 == 0) column = i == 1 ? 6 : (i == 6 ? 7 : 13);
                        value = U.get(f, 13 + i);
                    } else {
                        // Runs at 7 (i = 1..4), 8 (5..8), 1 (9..16) and 2 (17..32).
                        if (i == 1) column = 7;
                        else if (i == 5) column = 8;
                        else if (i == 9) column = 1;
                        else if (i == 17) column = 2;
                        value = U.get(f, i <= 16 ? 9 + i : 77 + i);
                    }
                    term = column != 0
                        ? U.get(beta, 0).mul(U.get(f, column))
                        : term.add(U.get(beta, 0));
                    fp = term.add(U.get(beta, 1).mul(value)).add(U.get(beta, 15));
                }
                U.put(dens, i, c.gamma.sub(fp));
            }
        }
    }

    /// @dev The section's constraints take consecutive powers of alpha from alphaPower on:
    /// the AIR constraints after the bus pair, then one inverse check per fraction group.
    function section(
        uint256 kind,
        uint256 height,
        uint256[] memory point,
        uint256[] memory values,
        Challenges memory c,
        uint256 alphaPower
    ) internal pure returns (uint256 constraint, uint256 balance, uint256 nextAlpha) {
        uint256[] memory air;
        if (kind >= 2) {
            uint256 n = columns(kind - 2);
            uint256[] memory flat = Poly.slice(values, 0, n);
            uint256[] memory shift;
            unchecked {
                shift = Poly.slice(values, n + 5 * groups(kind), shifts(kind - 2));
            }
            air = kind == 2
                ? Air.executionConstraints(flat, shift, c.betaEq)
                : (kind == 3
                        ? Air.extensionConstraints(flat, shift, c.betaEq)
                        : Air.poseidonConstraints(flat, c.betaEq));
        }
        (uint256[] memory nums, uint256[] memory dens) =
            fractions(kind, height, point, values, c, air);
        uint256 count = groups(kind);
        uint256[] memory checks = new uint256[](count);
        // nums and dens both have fractions()'s count (8, 8, 5, 16, 33 for kinds 0..4) and
        // groups(kind) is 1, 1, 1, 2, 5, so j = 8 * group < nums.length and limit <= nums.length.
        // group < count = checks.length (count >= 1); i - 1 < air.length. helper reads
        // values[helperStart(kind) + 5 * group + 0..4], below claimCount(kind) <= values.length
        // (kind < 2: checked at the end of fractions; kind >= 2: the slices above).
        unchecked {
            for (uint256 group; group < count; ++group) {
                uint256 j = group * 8;
                uint256 limit = j + 8 < nums.length ? j + 8 : nums.length;
                uint256 numerator = U.get(nums, j);
                uint256 denominator = U.get(dens, j);
                for (++j; j < limit; ++j) {
                    // Most numerators are one.
                    uint256 num = U.get(nums, j);
                    uint256 den = U.get(dens, j);
                    numerator =
                        numerator.mul(den).add(num == ONE ? denominator : num.mul(denominator));
                    denominator = denominator.mul(den);
                }
                uint256 inverse = helper(values, helperStart(kind) + group * 5);
                U.put(checks, group, inverse.mul(denominator).sub(ONE));
                balance = balance.add(inverse.mul(numerator));
            }
            // Horner's rule from the last constraint back to the first.
            constraint = U.get(checks, count - 1);
            for (uint256 group = count - 1; group != 0; --group) {
                constraint = constraint.mul(c.alpha).add(U.get(checks, group - 1));
            }
            for (uint256 i = air.length; i > 2; --i) {
                constraint = constraint.mul(c.alpha).add(U.get(air, i - 1));
                ++count;
            }
        }
        constraint = constraint.mul(alphaPower);
        nextAlpha = alphaPower.mul(power(c.alpha, count));
    }

    /// @dev a[i] for i < 5, unchecked.
    function at5(uint256[5] memory a, uint256 i) private pure returns (uint256 value) {
        assembly ("memory-safe") { value := mload(add(a, shl(5, i))) }
    }

    /// @dev a[i] for i < 5, unchecked.
    function groupOf(uint256[][5] memory a, uint256 i)
        private
        pure
        returns (uint256[] memory value)
    {
        assembly ("memory-safe") { value := mload(add(a, shl(5, i))) }
    }

    function evaluate(
        Layout memory l,
        Claims memory claims,
        Challenges memory c,
        uint256[] memory point
    ) internal pure returns (uint256 total) {
        uint256 scratch;
        assembly ("memory-safe") { scratch := mload(0x40) }
        uint256 alphaPower = ONE;
        // Product of the first `padded` coordinates. Heights do not increase along the order.
        uint256 padding = ONE;
        uint256 padded;
        for (uint256 i; i < 5; ++i) {
            uint256 kind = at5(l.order, i);
            // Checked: kind is the caller's; past here kind < 5.
            uint256 h = l.heights[kind];
            (uint256 constraint, uint256 balance, uint256 next) = section(
                kind, h, groupOf(claims.points, kind), groupOf(claims.values, kind), c, alphaPower
            );
            alphaPower = next;
            uint256 lead = point.length - h;
            require(padded <= lead, "GROUPED_ORDER");
            // padded < lead <= point.length.
            for (; padded < lead; ++padded) {
                padding = padding.mul(U.get(point, padded));
            }
            uint256 equality = PackedPoly.eqPolynomial(
                Poly.slice(c.equality, c.equality.length - h, h), groupOf(claims.points, kind)
            );
            total = total.add(padding.mul(equality.mul(constraint).add(c.balance.mul(balance))));
        }
        // Only the total leaves this function; release its temporaries.
        assembly ("memory-safe") { mstore(0x40, scratch) }
    }
}
