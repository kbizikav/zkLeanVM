// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;
import { KoalaBearExt5 } from "./KoalaBearExt5.sol";

library KoalaBearPackedField {
    uint256 internal constant ONE = uint256(1) << 224;

    function add(uint256 a, uint256 b) internal pure returns (uint256) {
        return KoalaBearExt5.add(a, b);
    }

    function sub(uint256 a, uint256 b) internal pure returns (uint256) {
        return KoalaBearExt5.sub(a, b);
    }

    function square(uint256 a) internal pure returns (uint256) {
        return mul(a, a);
    }

    function mul(uint256 a, uint256 b) internal pure returns (uint256) {
        return KoalaBearExt5.mul(a, b);
    }

    /// @dev 1 - a - b + 2ab, lane by lane canonical. The product uses the even/odd split of
    /// KoalaBearExt5._mulPacked (unreduced lanes m_i in [0, 2^67)). For canonical a and b,
    /// s = (a >> 96) + (b >> 96) holds a_i + b_i <= 2p - 2 < 2^32 in each 32-bit lane, so
    /// the packed sum has no carries between lanes (and the low 96 bits are ignored, as in
    /// the product); o_i = (2*m_i + 2p + [i == 0] - s_i) mod p is then
    /// the canonical value of 1 - a - b + 2ab and is nonnegative before the MOD.
    /// Lanes 0, 2, 3 and 4 fold p into the product bias p*2^35 before doubling. Lane 0 also
    /// folds in (p+1)/2, which doubles to 1 mod p. Lane 1 has no product bias and needs 4p
    /// to cover all 31-bit inputs, since s_1 can exceed 2p even when m_1 is zero.
    /// Lane 3 is reduced in place at bit 128 and c4 comes from W, as in _mulPacked.
    function eq(uint256 a, uint256 pointValue) internal pure returns (uint256 out) {
        assembly ("memory-safe") {
            let bo := and(shr(128, pointValue), 0xffffffff00000000ffffffff00000000ffffffff)
            let s := add(shr(96, pointValue), shr(96, a))
            let be := and(shr(96, pointValue), 0xffffffff00000000ffffffff00000000ffffffff)
            let ao := and(0xffffffff00000000ffffffff00000000ffffffff, shr(128, a))
            let odd := mul(bo, ao)
            let ae := and(shr(96, a), 0xffffffff00000000ffffffff00000000ffffffff)
            let cross := add(mul(ao, be), mul(ae, bo))
            let even := mul(ae, be)
            let c2 := add(shr(192, even), shr(128, odd))
            let c8 := and(even, 0xffffffffffffffff)
            let W := add(shr(64, even), odd)
            let c6 := and(W, 0xffffffffffffffff)
            let c7 := and(0xffffffffffffffff, cross)
            let c5 := and(0xffffffffffffffff, shr(64, cross))
            out := or(
                or(
                    shl(
                        192,
                        mod(
                            sub(
                                add(shl(1, add(c6, shr(192, cross))), 0x1fc000004),
                                and(0xffffffff, shr(96, s))
                            ),
                            0x7f000001
                        )
                    ),
                    shl(
                        224,
                        mod(
                            sub(
                                shl(
                                    1,
                                    sub(
                                        add(
                                            add(mul(shr(224, pointValue), shr(224, a)), c5),
                                            0x3f8000008be800002
                                        ),
                                        c8
                                    )
                                ),
                                shr(128, s)
                            ),
                            0x7f000001
                        )
                    )
                ),
                or(
                    or(
                        mod(
                            sub(
                                shl(
                                    1,
                                    add(
                                        shl(128, sub(add(c8, 0x3f80000087f000001), c6)),
                                        and(
                                            0xffffffffffffffff00000000000000000000000000000000,
                                            cross
                                        )
                                    )
                                ),
                                and(shl(96, s), 0xffffffff00000000000000000000000000000000)
                            ),
                            0x7f00000100000000000000000000000000000000
                        ),
                        shl(
                            96,
                            mod(
                                sub(
                                    shl(
                                        1,
                                        sub(
                                            add(sub(shr(64, W), shl(64, c2)), 0x3f80000087f000001),
                                            c7
                                        )
                                    ),
                                    and(s, 0xffffffff)
                                ),
                                0x7f000001
                            )
                        )
                    ),
                    shl(
                        160,
                        mod(
                            sub(
                                shl(1, sub(add(0x3f80000087f000001, add(add(c2, c8), c7)), c5)),
                                and(0xffffffff, shr(64, s))
                            ),
                            0x7f000001
                        )
                    )
                )
            )
        }
    }
}
