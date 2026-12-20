// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

import { KeccakChallenger } from "../transcript/KeccakChallenger.sol";
import { KoalaBearExt5 } from "../field/KoalaBearExt5.sol";
import { LeanVmUnchecked as U } from "./LeanVmUnchecked.sol";

/// @dev The raw transcript contains LE-u32 scalars in padded eight-scalar blocks.
/// The Keccak transcript observes the actual protocol scalar count before padding.
library LeanVmTranscript {
    using KeccakChallenger for KeccakChallenger.State;
    uint256 internal constant MODULUS = 2_130_706_433;

    struct State {
        KeccakChallenger.State challenger;
        uint256 offset;
    }

    function initialize(uint256[8] memory capacity) internal pure returns (State memory state) {
        state.challenger.observeBytes(bytes("leanvm-keccak240-v1"));
        state.challenger.observeBases8(capacity);
    }

    function observe(State memory state, uint256[] memory values) internal pure {
        // An empty observation must preserve any partially consumed output block.
        if (values.length == 0) return;
        state.challenger.observeBaseArray(values);
    }

    function observeDigest(State memory state, uint256[8] memory values) internal pure {
        state.challenger.observeBases8(values);
    }

    function duplex(State memory state) internal pure {
        state.challenger.observeZeroBases8();
    }

    function sample(State memory state) internal pure returns (uint256 value) {
        // Five canonical 31-bit coefficients, the first in the top lane.
        return state.challenger.sampleExt5Packed();
    }

    function sampleMany(State memory state, uint256 count)
        internal
        pure
        returns (uint256[] memory values)
    {
        values = new uint256[](count);
        for (uint256 i; i < count; ++i) {
            U.put(values, i, sample(state)); // i < count = values.length
        }
    }

    function sampleIndex(State memory state, uint256 bits) internal pure returns (uint256) {
        return state.challenger.sampleBits(bits);
    }

    function readBase(State memory state, bytes calldata transcript, uint256 count)
        internal
        pure
        returns (uint256[] memory values)
    {
        uint256 start = state.offset;
        uint256 end = start + ((count + 7) & ~uint256(7)) * 4;
        require(end <= transcript.length, "TRANSCRIPT_END");
        values = new uint256[](count);
        uint256 bad;
        assembly ("memory-safe") {
            let src := add(transcript.offset, start)
            for {
                let dst := add(values, 32)
                let last := add(dst, shl(5, count))
            } lt(dst, last) {
                dst := add(dst, 32)
                src := add(src, 4)
            } {
                let raw := shr(224, calldataload(src))
                let value :=
                    or(
                        or(shl(24, and(raw, 0xff)), shl(8, and(raw, 0xff00))),
                        or(and(shr(8, raw), 0xff00), shr(24, raw))
                    )
                bad := or(bad, iszero(lt(value, 0x7f000001)))
                mstore(dst, value)
            }
            // The rest of the eight-scalar block, at most 28 bytes, must be zero.
            let padding := sub(add(transcript.offset, end), src)
            if padding { bad := or(bad, shr(sub(256, shl(3, padding)), calldataload(src))) }
        }
        if (bad != 0) {
            for (uint256 i; i < count; ++i) {
                require(values[i] < MODULUS, "BASE_RANGE");
            }
            revert("TRANSCRIPT_PADDING");
        }
        // The observed bytes are exactly the validated LE-u32 scalars, without padding.
        // An empty read must preserve any partially consumed output block.
        if (count != 0) state.challenger.observeBytesCalldata(transcript, start, count * 4);
        state.offset = end;
    }

    function readExtension(State memory state, bytes calldata transcript, uint256 count)
        internal
        pure
        returns (uint256[] memory values)
    {
        uint256 fieldCount = count * 5;
        uint256 start = state.offset;
        uint256 end = start + ((fieldCount + 7) & ~uint256(7)) * 4;
        require(end <= transcript.length, "TRANSCRIPT_END");
        uint256 bad;
        assembly ("memory-safe") {
            // new uint256[](count) without zeroing: the loop writes every element. count is
            // below transcript.length / 20 here, far from new's 2^64 limit.
            values := mload(0x40)
            mstore(values, count)
            mstore(0x40, add(values, add(32, shl(5, count))))
            // Reverse bytes within every u32 lane without changing lane order; the masks of the
            // second step keep only the five lanes in the top 160 bits.
            function decode(at) -> packed {
                let raw := calldataload(at)
                let pairs :=
                    or(
                        shl(
                            8,
                            and(
                                raw,
                                0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
                            )
                        ),
                        shr(
                            8,
                            and(
                                raw,
                                0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
                            )
                        )
                    )
                packed := or(
                    shl(
                        16,
                        and(
                            pairs,
                            0x0000ffff0000ffff0000ffff0000ffff0000ffff000000000000000000000000
                        )
                    ),
                    shr(
                        16,
                        and(
                            pairs,
                            0xffff0000ffff0000ffff0000ffff0000ffff0000000000000000000000000000
                        )
                    )
                )
            }
            // A lane is below p = 2^31 - 2^24 + 1 exactly when its top bit is clear and adding
            // 2^24 - 1 to it does not reach 2^31. Lanes >= 2^32 - 2^24 + 1 carry into the next
            // lane up, but have their own top bit set: the element is rejected either way, and
            // without such a lane nothing carries. The top-bit mask is applied once, below, to
            // the union over all elements.
            function flags(packed) -> f {
                f := or(
                    packed,
                    add(packed, 0x00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000000000)
                )
            }
            let src := add(transcript.offset, start)
            let any := 0
            let dst := add(values, 32)
            // two elements per iteration, then the odd one
            for { let pairsEnd := add(dst, shl(6, shr(1, count))) } lt(dst, pairsEnd) {
                dst := add(dst, 64)
                src := add(src, 40)
            } {
                let a := decode(src)
                let b := decode(add(src, 20))
                mstore(dst, a)
                mstore(add(dst, 32), b)
                any := or(any, or(flags(a), flags(b)))
            }
            if and(count, 1) {
                let a := decode(src)
                mstore(dst, a)
                any := or(any, flags(a))
                src := add(src, 20)
            }
            bad := and(any, 0x8000000080000000800000008000000080000000000000000000000000000000)
            // The rest of the eight-scalar block, at most 28 bytes, must be zero.
            let padding := sub(add(transcript.offset, end), src)
            if padding { bad := or(bad, shr(sub(256, shl(3, padding)), calldataload(src))) }
        }
        if (bad != 0) {
            for (uint256 i; i < count; ++i) {
                KoalaBearExt5.validatePacked(values[i]);
            }
            revert("TRANSCRIPT_PADDING");
        }
        // These bytes are the exact concatenation of the validated LE-u32
        // coefficients. Padding is checked above and excluded from absorption.
        // An empty read must preserve any partially consumed output block.
        if (count != 0) state.challenger.observeBytesCalldata(transcript, start, fieldCount * 4);
        state.offset = end;
    }

    function readOneExtension(State memory state, bytes calldata transcript)
        internal
        pure
        returns (uint256)
    {
        return readExtension(state, transcript, 1)[0];
    }

    function checkPow(State memory state, bytes calldata transcript, uint256 bits) internal pure {
        if (bits != 0) {
            readBase(state, transcript, 1);
            require(state.challenger.sampleBits(bits) == 0, "GRINDING");
        }
    }

    function digest(uint256[] memory limbs) internal pure returns (bytes32 result) {
        require(limbs.length == 8, "DIGEST_LENGTH");
        uint256 packed;
        unchecked {
            for (uint256 i; i < 8; ++i) {
                uint256 limb = U.get(limbs, i); // i < 8 = limbs.length (required above)
                require(limb < 1 << 30, "DIGEST_LIMB");
                packed = (packed << 30) | limb;
            }
        }
        result = bytes32(packed << 16);
    }

    function finish(State memory state, bytes calldata transcript) internal pure {
        require(state.offset == transcript.length, "UNUSED_TRANSCRIPT");
    }
}
