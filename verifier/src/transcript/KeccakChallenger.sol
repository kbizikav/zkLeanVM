// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

library KeccakChallenger {
    uint256 internal constant KOALABEAR_MODULUS = 0x7f000001;
    uint256 internal constant KOALABEAR_SAMPLE_MASK = 0x7fffffff;
    uint256 internal constant DIGEST_BYTES = 32;
    uint256 internal constant INITIAL_CAPACITY = 64;

    struct State {
        bytes inputBuffer;
        uint256 inputLen;
        bytes32 outputBlock;
        uint256 outputIndex;
    }

    function observeBytes(State memory self, bytes memory data) internal pure {
        self.outputIndex = 0;
        _appendBytes(self, data);
    }

    function observeBytesCalldata(
        State memory self,
        bytes calldata data,
        uint256 offset,
        uint256 len
    ) internal pure {
        self.outputIndex = 0;
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + len;
        bytes memory buffer = self.inputBuffer;
        if (buffer.length < newLen) {
            _ensureCapacity(self, newLen);
            buffer = self.inputBuffer;
        }
        assembly ("memory-safe") {
            calldatacopy(add(add(buffer, 0x20), oldLen), add(data.offset, offset), len)
        }
        self.inputLen = newLen;
    }

    /// @dev Eight observeBase calls, values[0] first.
    function observeBases8(State memory self, uint256[8] memory values) internal pure {
        uint256 word;
        uint256 bad;
        assembly ("memory-safe") {
            for { let i := 0 } lt(i, 0x100) { i := add(i, 0x20) } {
                let v := mload(add(values, i))
                bad := or(bad, gt(v, 0x7f000000))
                word := or(shl(32, word), v)
            }
            // LE bytes of each 32-bit lane
            word := or(
                shl(
                    8,
                    and(word, 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff)
                ),
                and(
                    shr(8, word),
                    0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
                )
            )
            word := or(
                shl(
                    16,
                    and(word, 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff)
                ),
                and(
                    shr(16, word),
                    0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
                )
            )
        }
        // Every value fits 31 bits unless this reverts, so `word` holds them lane by lane.
        require(bad == 0, "BASE_RANGE");
        _appendWord8(self, word);
    }

    /// @dev Eight observeBase(0) calls.
    function observeZeroBases8(State memory self) internal pure {
        _appendWord8(self, 0);
    }

    /// @dev The effect of eight _appendBaseLE calls whose encodings form `word`: the same input,
    /// the same final capacity (each grows to the next doubling at or above its own need, the
    /// last needing the most), the same zero bytes after the input that the last 32-byte store
    /// leaves, the same arithmetic panic or out-of-gas for absurd lengths.
    function _appendWord8(State memory self, uint256 word) private pure {
        uint256 oldLen = self.inputLen;
        // the first _appendBaseLE needs oldLen + 4 + 28: same overflow panic
        uint256 newLen = oldLen + 32;
        bytes memory buffer = self.inputBuffer;
        bool grows;
        unchecked {
            grows = newLen + 28 < newLen || buffer.length < newLen + 28;
        }
        if (grows) {
            _ensureCapacity(self, newLen);
            _ensureCapacity(self, newLen + 28);
            buffer = self.inputBuffer;
        }
        assembly ("memory-safe") {
            let at := add(add(buffer, 0x20), oldLen)
            mstore(add(at, 28), 0)
            mstore(at, word)
        }
        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    /// @dev observeBytes of the LE-u32 encoding of `values` (each required < p, else
    /// "BASE_RANGE"), encoded straight into the input buffer. Writes exactly the appended bytes:
    /// the final partial word is merged with what the buffer already holds past them.
    function observeBaseArray(State memory self, uint256[] memory values) internal pure {
        uint256 count = values.length;
        uint256 appendLen = count * 4;
        uint256 oldLen = self.inputLen;
        uint256 bad;
        unchecked {
            // The former encode-then-append raised "BASE_RANGE" before the checked length
            // addition: keep that order where the addition overflows. (Growing the buffer
            // first changes only gas.)
            if (oldLen + appendLen < oldLen) {
                _requireBases(values);
            }
        }
        uint256 newLen = oldLen + appendLen;
        _ensureCapacity(self, newLen);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            // Reverse the bytes of every 32-bit lane.
            function bswapLanes(x) -> y {
                y := or(
                    shl(
                        8,
                        and(x, 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff)
                    ),
                    and(
                        shr(8, x),
                        0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
                    )
                )
                y := or(
                    shl(
                        16,
                        and(y, 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff)
                    ),
                    and(
                        shr(16, y),
                        0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
                    )
                )
            }
            let src := add(values, 0x20)
            let dst := add(add(buffer, 0x20), oldLen)
            // Eight values fill one word; a value >= p sets `bad`, which reverts below.
            for { let full := add(src, shl(8, shr(3, count))) } lt(src, full) {
                src := add(src, 0x100)
                dst := add(dst, 0x20)
            } {
                let v := mload(src)
                bad := or(bad, gt(v, 0x7f000000))
                let acc := v
                v := mload(add(src, 0x20))
                bad := or(bad, gt(v, 0x7f000000))
                acc := or(shl(32, acc), v)
                v := mload(add(src, 0x40))
                bad := or(bad, gt(v, 0x7f000000))
                acc := or(shl(32, acc), v)
                v := mload(add(src, 0x60))
                bad := or(bad, gt(v, 0x7f000000))
                acc := or(shl(32, acc), v)
                v := mload(add(src, 0x80))
                bad := or(bad, gt(v, 0x7f000000))
                acc := or(shl(32, acc), v)
                v := mload(add(src, 0xa0))
                bad := or(bad, gt(v, 0x7f000000))
                acc := or(shl(32, acc), v)
                v := mload(add(src, 0xc0))
                bad := or(bad, gt(v, 0x7f000000))
                acc := or(shl(32, acc), v)
                v := mload(add(src, 0xe0))
                bad := or(bad, gt(v, 0x7f000000))
                acc := or(shl(32, acc), v)
                mstore(dst, bswapLanes(acc))
            }
            let rest := and(count, 7)
            if rest {
                let acc := 0
                for { let end := add(src, shl(5, rest)) } lt(src, end) { src := add(src, 0x20) } {
                    let v := mload(src)
                    bad := or(bad, gt(v, 0x7f000000))
                    acc := or(shl(32, acc), v)
                }
                // the 4 * rest new bytes on top; keep the 32 - 4 * rest bytes after them
                let keep := shr(shl(5, rest), not(0))
                mstore(dst, or(and(mload(dst), keep), bswapLanes(shl(sub(256, shl(5, rest)), acc))))
            }
        }
        require(bad == 0, "BASE_RANGE");
        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function _requireBases(uint256[] memory values) private pure {
        uint256 bad;
        assembly ("memory-safe") {
            for {
                let src := add(values, 0x20)
                let end := add(src, shl(5, mload(values)))
            } lt(src, end) { src := add(src, 0x20) } { bad := or(bad, gt(mload(src), 0x7f000000)) }
        }
        require(bad == 0, "BASE_RANGE");
    }

    function observeBase(State memory self, uint256 value) internal pure {
        require(value < KOALABEAR_MODULUS, "BASE_RANGE");
        // below the modulus, which is below 2^31, as just required
        // forge-lint: disable-next-line(unsafe-typecast)
        _appendBaseLE(self, uint32(value));
    }

    function observeHashU8Digest(State memory self, bytes32 digest) internal pure {
        _appendDigest32(self, digest);
    }

    function observeHashU64Digest(State memory self, bytes32 digest) internal pure {
        _appendDigestU64LE(self, digest);
    }

    function observeValidatedPackedExt4(State memory self, uint256 packed) internal pure {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 16;
        // the word stored below is 32 bytes: 16 past the new length
        _ensureCapacity(self, newLen + 16);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function validateAndEncode(x, modulus, mask) -> encoded {
                if and(x, sub(shl(128, 1), 1)) {
                    revertPacked(x)
                }

                let x0 := shr(224, x)
                if iszero(lt(x0, modulus)) {
                    revertPacked(x)
                }

                let x1 := and(shr(192, x), mask)
                if iszero(lt(x1, modulus)) {
                    revertPacked(x)
                }

                let x2 := and(shr(160, x), mask)
                if iszero(lt(x2, modulus)) {
                    revertPacked(x)
                }

                let x3 := and(shr(128, x), mask)
                if iszero(lt(x3, modulus)) {
                    revertPacked(x)
                }

                encoded := or(
                    or(shl(224, bswap32(x0)), shl(192, bswap32(x1))),
                    or(shl(160, bswap32(x2)), shl(128, bswap32(x3)))
                )
            }

            let modulus := 0x7f000001
            let mask := 0xffffffff
            let dst := add(add(buffer, 0x20), oldLen)

            mstore(dst, validateAndEncode(packed, modulus, mask))
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeValidatedPackedExt4Pair(State memory self, uint256 first, uint256 second)
        internal
        pure
    {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 32;
        _ensureCapacity(self, newLen + 16);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function validateAndEncode(x, modulus, mask) -> encoded {
                if and(x, sub(shl(128, 1), 1)) {
                    revertPacked(x)
                }

                let x0 := shr(224, x)
                if iszero(lt(x0, modulus)) {
                    revertPacked(x)
                }

                let x1 := and(shr(192, x), mask)
                if iszero(lt(x1, modulus)) {
                    revertPacked(x)
                }

                let x2 := and(shr(160, x), mask)
                if iszero(lt(x2, modulus)) {
                    revertPacked(x)
                }

                let x3 := and(shr(128, x), mask)
                if iszero(lt(x3, modulus)) {
                    revertPacked(x)
                }

                encoded := or(
                    or(shl(224, bswap32(x0)), shl(192, bswap32(x1))),
                    or(shl(160, bswap32(x2)), shl(128, bswap32(x3)))
                )
            }

            let modulus := 0x7f000001
            let mask := 0xffffffff
            let dst := add(add(buffer, 0x20), oldLen)

            mstore(dst, validateAndEncode(first, modulus, mask))
            mstore(add(dst, 0x10), validateAndEncode(second, modulus, mask))
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeValidatedPackedExt5Slice(State memory self, uint256[] calldata values)
        internal
        pure
    {
        uint256 oldLen = self.inputLen;
        uint256 appendLen = values.length * 20;
        uint256 newLen = oldLen + appendLen;
        _ensureCapacity(self, newLen + 12);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function validateAndEncode(x, mask) -> encoded {
                let highBitMask :=
                    0x8000000080000000800000008000000080000000000000000000000000000000
                let low31Mask := 0x7fffffff7fffffff7fffffff7fffffff7fffffff000000000000000000000000
                let bias := 0x00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000000000
                if or(
                    or(and(x, sub(shl(96, 1), 1)), and(x, highBitMask)),
                    and(add(and(x, low31Mask), bias), highBitMask)
                ) { revertPacked(x) }

                let x0 := shr(224, x)
                let x1 := and(shr(192, x), mask)
                let x2 := and(shr(160, x), mask)
                let x3 := and(shr(128, x), mask)
                let x4 := and(shr(96, x), mask)

                encoded := or(
                    or(
                        or(shl(224, bswap32(x0)), shl(192, bswap32(x1))),
                        or(shl(160, bswap32(x2)), shl(128, bswap32(x3)))
                    ),
                    shl(96, bswap32(x4))
                )
            }

            let mask := 0xffffffff
            let src := values.offset
            let end := add(src, shl(5, values.length))
            let dst := add(add(buffer, 0x20), oldLen)

            for { } lt(src, end) {
                src := add(src, 0x20)
                dst := add(dst, 20)
            } {
                mstore(dst, validateAndEncode(calldataload(src), mask))
            }
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeValidatedPackedExt5(State memory self, uint256 packed) internal pure {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 20;
        _ensureCapacity(self, newLen + 12);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function validateAndEncode(x, mask) -> encoded {
                let highBitMask :=
                    0x8000000080000000800000008000000080000000000000000000000000000000
                let low31Mask := 0x7fffffff7fffffff7fffffff7fffffff7fffffff000000000000000000000000
                let bias := 0x00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000000000
                if or(
                    or(and(x, sub(shl(96, 1), 1)), and(x, highBitMask)),
                    and(add(and(x, low31Mask), bias), highBitMask)
                ) { revertPacked(x) }

                let x0 := shr(224, x)
                let x1 := and(shr(192, x), mask)
                let x2 := and(shr(160, x), mask)
                let x3 := and(shr(128, x), mask)
                let x4 := and(shr(96, x), mask)

                encoded := or(
                    or(
                        or(shl(224, bswap32(x0)), shl(192, bswap32(x1))),
                        or(shl(160, bswap32(x2)), shl(128, bswap32(x3)))
                    ),
                    shl(96, bswap32(x4))
                )
            }

            let mask := 0xffffffff
            let dst := add(add(buffer, 0x20), oldLen)
            mstore(dst, validateAndEncode(packed, mask))
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    /// @dev Fixed-size compact final polynomial: 64 contiguous big-endian Ext5 values.
    /// All 320 limbs are canonical-checked; all reads/writes stay inside their logical slices.
    function observeValidatedPackedExt5Memory64(State memory self, bytes memory values)
        internal
        pure
    {
        require(values.length == 1280, "BULK_EXT5_LENGTH");
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 1280;
        // Preserve the pair observer's capacity growth bound.
        _ensureCapacity(self, newLen + 24);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function revertFirstInvalid(word, src, base) {
                // This slow path runs only on rejection. Recover the exact first invalid
                // packed extension, including fields split across adjacent 32-byte loads.
                for { let limb := 0 } lt(limb, 8) { limb := add(limb, 1) } {
                    let value := and(shr(sub(224, shl(5, limb)), word), 0xffffffff)
                    if iszero(lt(value, 0x7f000001)) {
                        // the start of the 20-byte element that holds the limb: rounds down
                        // forge-lint: disable-next-line(divide-before-multiply)
                        let offset := mul(div(add(sub(src, base), shl(2, limb)), 20), 20)
                        let packed
                        switch offset
                        case 1260 { packed := shl(96, mload(add(base, 1248))) }
                        default {
                            packed := and(mload(add(base, offset)), not(sub(shl(96, 1), 1)))
                        }
                        mstore(0x00, shl(224, 0xd53cfe5c))
                        mstore(0x04, packed)
                        revert(0x00, 0x24)
                    }
                }
            }
            let highBits := 0x8000000080000000800000008000000080000000800000008000000080000000
            let low31 := 0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
            let bias := 0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
            let evenBytes := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
            let halfwords := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
            let base := add(values, 32)
            let end := add(base, 1280)
            let dst := add(add(buffer, 32), oldLen)
            for { let src := base } lt(src, end) {
                src := add(src, 32)
                dst := add(dst, 32)
            } {
                let word := mload(src)
                // Each masked lane + bias is below 2^32, so no carry crosses a limb.
                // Bit 31 is set exactly when the original limb is >= 0x7f000001.
                if or(and(word, highBits), and(add(and(word, low31), bias), highBits)) {
                    revertFirstInvalid(word, src, base)
                }
                let swapped := or(shl(8, and(word, evenBytes)), and(shr(8, word), evenBytes))
                mstore(dst, or(shl(16, and(swapped, halfwords)), and(shr(16, swapped), halfwords)))
            }
        }
        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeValidatedPackedExt5Pair(State memory self, uint256 first, uint256 second)
        internal
        pure
    {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 40;
        _ensureCapacity(self, newLen + 24);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function validateAndEncode(x) -> encoded {
                let highBitMask :=
                    0x8000000080000000800000008000000080000000000000000000000000000000
                let low31Mask := 0x7fffffff7fffffff7fffffff7fffffff7fffffff000000000000000000000000
                let bias := 0x00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000000000
                if or(
                    or(and(x, sub(shl(96, 1), 1)), and(x, highBitMask)),
                    and(add(and(x, low31Mask), bias), highBitMask)
                ) { revertPacked(x) }

                // Swap adjacent bytes, then halfwords, simultaneously in every 32-bit lane.
                let evenBytes := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
                let halfwords := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
                let swapped := or(shl(8, and(x, evenBytes)), and(shr(8, x), evenBytes))
                encoded := or(shl(16, and(swapped, halfwords)), and(shr(16, swapped), halfwords))
            }

            let dst := add(add(buffer, 0x20), oldLen)
            mstore(dst, validateAndEncode(first))
            mstore(add(dst, 20), validateAndEncode(second))
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeValidatedPackedExt4Slice(State memory self, uint256[] calldata values)
        internal
        pure
    {
        uint256 oldLen = self.inputLen;
        uint256 appendLen = values.length * 16;
        uint256 newLen = oldLen + appendLen;
        _ensureCapacity(self, newLen + 16);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function validateAndEncode(x, modulus, mask) -> encoded {
                if and(x, sub(shl(128, 1), 1)) {
                    revertPacked(x)
                }

                let x0 := shr(224, x)
                if iszero(lt(x0, modulus)) {
                    revertPacked(x)
                }

                let x1 := and(shr(192, x), mask)
                if iszero(lt(x1, modulus)) {
                    revertPacked(x)
                }

                let x2 := and(shr(160, x), mask)
                if iszero(lt(x2, modulus)) {
                    revertPacked(x)
                }

                let x3 := and(shr(128, x), mask)
                if iszero(lt(x3, modulus)) {
                    revertPacked(x)
                }

                encoded := or(
                    or(shl(224, bswap32(x0)), shl(192, bswap32(x1))),
                    or(shl(160, bswap32(x2)), shl(128, bswap32(x3)))
                )
            }

            let modulus := 0x7f000001
            let mask := 0xffffffff
            let src := values.offset
            let end := add(src, shl(5, values.length))
            let dst := add(add(buffer, 0x20), oldLen)

            for { } lt(src, end) {
                src := add(src, 0x20)
                dst := add(dst, 0x10)
            } {
                mstore(dst, validateAndEncode(calldataload(src), modulus, mask))
            }
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeValidatedPackedExt8(State memory self, uint256 packed) internal pure {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 32;
        _ensureCapacity(self, newLen);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function validateAndEncode(x, modulus, mask) -> encoded {
                let x0 := shr(224, x)
                if iszero(lt(x0, modulus)) {
                    revertPacked(x)
                }
                let x1 := and(shr(192, x), mask)
                if iszero(lt(x1, modulus)) {
                    revertPacked(x)
                }
                let x2 := and(shr(160, x), mask)
                if iszero(lt(x2, modulus)) {
                    revertPacked(x)
                }
                let x3 := and(shr(128, x), mask)
                if iszero(lt(x3, modulus)) {
                    revertPacked(x)
                }
                let x4 := and(shr(96, x), mask)
                if iszero(lt(x4, modulus)) {
                    revertPacked(x)
                }
                let x5 := and(shr(64, x), mask)
                if iszero(lt(x5, modulus)) {
                    revertPacked(x)
                }
                let x6 := and(shr(32, x), mask)
                if iszero(lt(x6, modulus)) {
                    revertPacked(x)
                }
                let x7 := and(x, mask)
                if iszero(lt(x7, modulus)) {
                    revertPacked(x)
                }

                encoded := or(
                    or(
                        or(shl(224, bswap32(x0)), shl(192, bswap32(x1))),
                        or(shl(160, bswap32(x2)), shl(128, bswap32(x3)))
                    ),
                    or(
                        or(shl(96, bswap32(x4)), shl(64, bswap32(x5))),
                        or(shl(32, bswap32(x6)), bswap32(x7))
                    )
                )
            }

            mstore(
                add(add(buffer, 0x20), oldLen),
                validateAndEncode(packed, 0x7f000001, 0xffffffff)
            )
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeValidatedPackedExt8Pair(State memory self, uint256 first, uint256 second)
        internal
        pure
    {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 64;
        _ensureCapacity(self, newLen + 32);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function swap32Lanes(x) -> swapped {
                swapped := or(
                    shl(
                        8,
                        and(x, 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff)
                    ),
                    shr(
                        8,
                        and(x, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00)
                    )
                )
                swapped := or(
                    shl(
                        16,
                        and(
                            swapped,
                            0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
                        )
                    ),
                    shr(
                        16,
                        and(
                            swapped,
                            0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
                        )
                    )
                )
            }

            function validate(x) {
                let highBitMask :=
                    0x8000000080000000800000008000000080000000800000008000000080000000
                let low31Mask := 0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                let bias := 0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                // The largest per-lane sum is 0x80fffffe, below 2^32.
                if or(and(x, highBitMask), and(add(and(x, low31Mask), bias), highBitMask)) {
                    revertPacked(x)
                }
            }

            function validateAndEncode(x) -> encoded {
                validate(x)
                encoded := swap32Lanes(x)
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            let dst := add(add(buffer, 0x20), oldLen)
            mstore(dst, validateAndEncode(first))
            mstore(add(dst, 0x20), validateAndEncode(second))
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeValidatedPackedExt8Slice(State memory self, uint256[] calldata values)
        internal
        pure
    {
        uint256 oldLen = self.inputLen;
        uint256 appendLen = values.length * 32;
        uint256 newLen = oldLen + appendLen;
        _ensureCapacity(self, newLen + 32);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function validateAndEncode(x, modulus, mask) -> encoded {
                let x0 := shr(224, x)
                if iszero(lt(x0, modulus)) {
                    revertPacked(x)
                }
                let x1 := and(shr(192, x), mask)
                if iszero(lt(x1, modulus)) {
                    revertPacked(x)
                }
                let x2 := and(shr(160, x), mask)
                if iszero(lt(x2, modulus)) {
                    revertPacked(x)
                }
                let x3 := and(shr(128, x), mask)
                if iszero(lt(x3, modulus)) {
                    revertPacked(x)
                }
                let x4 := and(shr(96, x), mask)
                if iszero(lt(x4, modulus)) {
                    revertPacked(x)
                }
                let x5 := and(shr(64, x), mask)
                if iszero(lt(x5, modulus)) {
                    revertPacked(x)
                }
                let x6 := and(shr(32, x), mask)
                if iszero(lt(x6, modulus)) {
                    revertPacked(x)
                }
                let x7 := and(x, mask)
                if iszero(lt(x7, modulus)) {
                    revertPacked(x)
                }

                encoded := or(
                    or(
                        or(shl(224, bswap32(x0)), shl(192, bswap32(x1))),
                        or(shl(160, bswap32(x2)), shl(128, bswap32(x3)))
                    ),
                    or(
                        or(shl(96, bswap32(x4)), shl(64, bswap32(x5))),
                        or(shl(32, bswap32(x6)), bswap32(x7))
                    )
                )
            }

            let src := values.offset
            let end := add(src, shl(5, values.length))
            let dst := add(add(buffer, 0x20), oldLen)

            for { } lt(src, end) {
                src := add(src, 0x20)
                dst := add(dst, 0x20)
            } {
                mstore(dst, validateAndEncode(calldataload(src), 0x7f000001, 0xffffffff))
            }
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeReadValidatedPackedExt4Le(
        State memory self,
        bytes calldata data,
        uint256 offset
    ) internal pure returns (uint256 packed) {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 16;
        // the word stored below is 32 bytes: 16 past the new length
        _ensureCapacity(self, newLen + 16);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            let raw := calldataload(add(data.offset, offset))
            let modulus := 0x7f000001
            let x0 := bswap32(shr(224, raw))
            if iszero(lt(x0, modulus)) {
                revertPacked(raw)
            }
            let x1 := bswap32(and(shr(192, raw), 0xffffffff))
            if iszero(lt(x1, modulus)) {
                revertPacked(raw)
            }
            let x2 := bswap32(and(shr(160, raw), 0xffffffff))
            if iszero(lt(x2, modulus)) {
                revertPacked(raw)
            }
            let x3 := bswap32(and(shr(128, raw), 0xffffffff))
            if iszero(lt(x3, modulus)) {
                revertPacked(raw)
            }

            packed := or(or(shl(224, x0), shl(192, x1)), or(shl(160, x2), shl(128, x3)))

            mstore(add(add(buffer, 0x20), oldLen), raw)
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeReadValidatedPackedExt4LePair(
        State memory self,
        bytes calldata data,
        uint256 offset
    ) internal pure returns (uint256 first, uint256 second) {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 32;
        _ensureCapacity(self, newLen + 16);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function decodeAndValidate(raw) -> packed {
                let modulus := 0x7f000001
                let x0 := bswap32(shr(224, raw))
                if iszero(lt(x0, modulus)) {
                    revertPacked(raw)
                }
                let x1 := bswap32(and(shr(192, raw), 0xffffffff))
                if iszero(lt(x1, modulus)) {
                    revertPacked(raw)
                }
                let x2 := bswap32(and(shr(160, raw), 0xffffffff))
                if iszero(lt(x2, modulus)) {
                    revertPacked(raw)
                }
                let x3 := bswap32(and(shr(128, raw), 0xffffffff))
                if iszero(lt(x3, modulus)) {
                    revertPacked(raw)
                }

                packed := or(or(shl(224, x0), shl(192, x1)), or(shl(160, x2), shl(128, x3)))
            }

            let src := add(data.offset, offset)
            let raw0 := calldataload(src)
            let raw1 := calldataload(add(src, 0x10))

            first := decodeAndValidate(raw0)
            second := decodeAndValidate(raw1)

            let dst := add(add(buffer, 0x20), oldLen)
            mstore(dst, raw0)
            mstore(add(dst, 0x10), raw1)
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeReadValidatedPackedExt8Le(
        State memory self,
        bytes calldata data,
        uint256 offset
    ) internal pure returns (uint256 packed) {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 32;
        _ensureCapacity(self, newLen);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            let raw := calldataload(add(data.offset, offset))
            let swapped :=
                or(
                    shl(
                        8,
                        and(raw, 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff)
                    ),
                    shr(
                        8,
                        and(raw, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00)
                    )
                )
            packed := or(
                shl(
                    16,
                    and(swapped, 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff)
                ),
                shr(
                    16,
                    and(swapped, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000)
                )
            )

            let highBitMask := 0x8000000080000000800000008000000080000000800000008000000080000000
            let low31Mask := 0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
            let bias := 0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
            // The largest per-lane sum is 0x80fffffe, below 2^32.
            if or(and(packed, highBitMask), and(add(and(packed, low31Mask), bias), highBitMask)) {
                revertPacked(raw)
            }

            mstore(add(add(buffer, 0x20), oldLen), raw)
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeReadValidatedPackedExt8LePair(
        State memory self,
        bytes calldata data,
        uint256 offset
    ) internal pure returns (uint256 first, uint256 second) {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 64;
        _ensureCapacity(self, newLen + 32);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            function decodeAndValidate(raw) -> packed {
                let swapped :=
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
                            swapped,
                            0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
                        )
                    ),
                    shr(
                        16,
                        and(
                            swapped,
                            0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
                        )
                    )
                )

                let highBitMask :=
                    0x8000000080000000800000008000000080000000800000008000000080000000
                let low31Mask := 0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
                let bias := 0x00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
                // The largest per-lane sum is 0x80fffffe, below 2^32.
                if or(
                    and(packed, highBitMask),
                    and(add(and(packed, low31Mask), bias), highBitMask)
                ) {
                    revertPacked(raw)
                }
            }

            let src := add(data.offset, offset)
            let raw0 := calldataload(src)
            let raw1 := calldataload(add(src, 0x20))

            first := decodeAndValidate(raw0)
            second := decodeAndValidate(raw1)

            let dst := add(add(buffer, 0x20), oldLen)
            mstore(dst, raw0)
            mstore(add(dst, 0x20), raw1)
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeReadValidatedPackedExt5Le(
        State memory self,
        bytes calldata data,
        uint256 offset
    ) internal pure returns (uint256 packed) {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 20;
        _ensureCapacity(self, newLen + 12);
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            function bswap32(x) -> y {
                y := or(
                    or(shl(24, and(x, 0xff)), shl(8, and(x, 0xff00))),
                    or(shr(8, and(x, 0xff0000)), shr(24, and(x, 0xff000000)))
                )
            }

            function revertPacked(x) {
                mstore(0x00, shl(224, 0xd53cfe5c))
                mstore(0x04, x)
                revert(0x00, 0x24)
            }

            let raw := calldataload(add(data.offset, offset))
            let modulus := 0x7f000001
            let x0 := bswap32(shr(224, raw))
            let x1 := bswap32(and(shr(192, raw), 0xffffffff))
            let x2 := bswap32(and(shr(160, raw), 0xffffffff))
            let x3 := bswap32(and(shr(128, raw), 0xffffffff))
            let x4 := bswap32(and(shr(96, raw), 0xffffffff))
            if or(
                or(or(iszero(lt(x0, modulus)), iszero(lt(x1, modulus))), iszero(lt(x2, modulus))),
                or(iszero(lt(x3, modulus)), iszero(lt(x4, modulus)))
            ) { revertPacked(raw) }

            packed := or(
                or(or(shl(224, x0), shl(192, x1)), or(shl(160, x2), shl(128, x3))),
                shl(96, x4)
            )

            mstore(add(add(buffer, 0x20), oldLen), and(raw, not(sub(shl(96, 1), 1))))
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function observeReadValidatedPackedExt5LePair(
        State memory self,
        bytes calldata data,
        uint256 offset
    ) internal pure returns (uint256 first, uint256 second) {
        first = observeReadValidatedPackedExt5Le(self, data, offset);
        second = observeReadValidatedPackedExt5Le(self, data, offset + 20);
    }

    function sampleBase(State memory self) internal pure returns (uint256) {
        while (true) {
            uint256 value = uint256(_sampleUint32(self)) & KOALABEAR_SAMPLE_MASK;
            if (value < KOALABEAR_MODULUS) {
                return value;
            }
        }

        revert("UNREACHABLE");
    }

    /// @dev Five sampleBase() results c0..c4 packed as c0 << 224 | c1 << 192 | ... | c4 << 96:
    /// each coefficient follows sampleBase() with the retry bound used by the Lean verifier.
    function sampleExt5Packed(State memory self) internal pure returns (uint256 value) {
        assembly ("memory-safe") {
            // _flush: absorb the pending input, keep the digest as the only input and output.
            function flush(s) -> d {
                let buffer := mload(s)
                d := keccak256(add(buffer, 0x20), mload(add(s, 0x20)))
                if lt(mload(buffer), 32) {
                    // new bytes(INITIAL_CAPACITY): 64 zero bytes
                    buffer := mload(0x40)
                    mstore(buffer, 64)
                    mstore(add(buffer, 0x20), 0)
                    mstore(add(buffer, 0x40), 0)
                    mstore(0x40, add(buffer, 0x60))
                    mstore(s, buffer)
                }
                mstore(add(buffer, 0x20), d)
                mstore(add(s, 0x20), 32)
                mstore(add(s, 0x40), d)
            }
            let index := mload(add(self, 0x60))
            let digest := mload(add(self, 0x40))
            // Accepted coefficient i (in sampling order) is lane i (bits 32i) of `lanes`.
            let lanes := 0
            // The last permitted draw may succeed. Only rejections of the current lane count.
            for {
                let pending := 5
                let rejected := 0
            } pending { } {
                if iszero(index) {
                    digest := flush(self)
                    index := 32
                }
                // While 4 <= index <= 32, _sampleUint32 reads bits [8(32 - index), +32) of
                // the block and leaves index - 4 > 0, so the next t <= index / 4 calls read
                // consecutive lanes without a flush. Take them at once if none is rejected.
                let taken := 0
                if lt(index, 33) {
                    let t := shr(2, index)
                    if gt(t, pending) { t := pending }
                    if t {
                        let chunk :=
                            and(
                                shr(shl(3, sub(32, index)), digest),
                                // Yul's shr takes the shift first: the mask, 32 (5 - t) bits down
                                // forge-lint: disable-next-line(incorrect-shift)
                                shr(shl(5, sub(5, t)), 0x7fffffff7fffffff7fffffff7fffffff7fffffff)
                            )
                        // every lane < p (lanes are < 2^31: adding 2^24 - 1 carries into no other)
                        if iszero(
                            and(
                                add(chunk, 0x00ffffff00ffffff00ffffff00ffffff00ffffff),
                                0x8000000080000000800000008000000080000000
                            )
                        ) {
                            lanes := or(lanes, shl(shl(5, sub(5, pending)), chunk))
                            pending := sub(pending, t)
                            index := sub(index, shl(2, t))
                            taken := 1
                            rejected := 0
                        }
                    }
                }
                if iszero(taken) {
                    // one _sampleUint32 call, masked by sampleBase, then its rejection test
                    let candidate := and(shr(shl(3, and(sub(32, index), 0xff)), digest), 0x7fffffff)
                    index := sub(index, 4)
                    if iszero(lt(candidate, 0x7f000001)) {
                        rejected := add(rejected, 1)
                        if eq(rejected, 0x100000) { revert(0, 0) }
                        continue
                    }
                    rejected := 0
                    lanes := or(lanes, shl(shl(5, sub(5, pending)), candidate))
                    pending := sub(pending, 1)
                }
            }
            // Reverse the eight 32-bit lanes: coefficient i moves to bits 224 - 32i.
            lanes := or(
                shl(
                    32,
                    and(lanes, 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff)
                ),
                and(
                    shr(32, lanes),
                    0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
                )
            )
            lanes := or(
                shl(
                    64,
                    and(lanes, 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff)
                ),
                and(
                    shr(64, lanes),
                    0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
                )
            )
            value := or(shl(128, lanes), shr(128, lanes))
            mstore(add(self, 0x60), index)
        }
    }

    function sampleBits(State memory self, uint256 bits) internal pure returns (uint256) {
        require(bits < 256, "BITS_WIDTH");
        if (bits == 0) {
            return 0;
        }

        require((uint256(1) << bits) <= KOALABEAR_MODULUS, "BITS_RANGE");
        return sampleBitsUnchecked(self, bits);
    }

    function sampleBitsUnchecked(State memory self, uint256 bits) internal pure returns (uint256) {
        if (bits == 0) {
            return 0;
        }
        unchecked {
            return uint256(_sampleUint32(self)) & ((uint256(1) << bits) - 1);
        }
    }

    function sampleExt4Coeffs(State memory self) internal pure returns (uint256[4] memory coeffs) {
        unchecked {
            for (uint256 i = 0; i < 4; ++i) {
                coeffs[i] = sampleBase(self);
            }
        }
    }

    function sampleExt8Coeffs(State memory self) internal pure returns (uint256[8] memory coeffs) {
        unchecked {
            for (uint256 i = 0; i < 8; ++i) {
                coeffs[i] = sampleBase(self);
            }
        }
    }

    function sampleExt5Coeffs(State memory self) internal pure returns (uint256[5] memory coeffs) {
        unchecked {
            for (uint256 i = 0; i < 5; ++i) {
                coeffs[i] = sampleBase(self);
            }
        }
    }

    function checkWitness(State memory self, uint256 bits, uint256 witness)
        internal
        pure
        returns (bool)
    {
        if (bits == 0) {
            return true;
        }

        observeBase(self, witness);
        return sampleBitsUnchecked(self, bits) == 0;
    }

    function debugInputHash(State memory self) internal pure returns (bytes32 digest) {
        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            digest := keccak256(add(buffer, 0x20), mload(add(self, 0x20)))
        }
    }

    function _flush(State memory self) private pure {
        bytes memory buffer = self.inputBuffer;
        bytes32 digest;
        assembly ("memory-safe") {
            digest := keccak256(add(buffer, 0x20), mload(add(self, 0x20)))
        }
        if (buffer.length < DIGEST_BYTES) {
            buffer = new bytes(INITIAL_CAPACITY);
            self.inputBuffer = buffer;
        }
        assembly ("memory-safe") {
            mstore(add(buffer, 0x20), digest)
        }
        self.inputLen = DIGEST_BYTES;
        self.outputBlock = digest;
        self.outputIndex = DIGEST_BYTES;
    }

    function _sampleUint32(State memory self) private pure returns (uint32 value) {
        if (self.outputIndex == 0) {
            _flush(self);
        }

        unchecked {
            uint256 oldIndex = self.outputIndex;
            self.outputIndex = oldIndex - 4;
            // the four bytes at the index: the cast drops the rest on purpose
            // forge-lint: disable-next-line(unsafe-typecast)
            return uint32(uint256(self.outputBlock >> (((DIGEST_BYTES - oldIndex) & 0xff) << 3)));
        }
    }

    function _appendBytes(State memory self, bytes memory data) private pure {
        uint256 oldLen = self.inputLen;
        uint256 appendLen = data.length;
        uint256 newLen = oldLen + appendLen;
        _ensureCapacity(self, newLen);

        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            mcopy(add(add(buffer, 0x20), oldLen), add(data, 0x20), appendLen)
        }

        self.inputLen = newLen;
    }

    function _appendBytesCalldata(
        State memory self,
        bytes calldata data,
        uint256 offset,
        uint256 appendLen
    ) private pure {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + appendLen;
        _ensureCapacity(self, newLen);

        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            calldatacopy(add(add(buffer, 0x20), oldLen), add(data.offset, offset), appendLen)
        }

        self.inputLen = newLen;
    }

    function _appendBaseLE(State memory self, uint32 value) private pure {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + 4;
        // the word stored below is 32 bytes: 28 past the new length
        _ensureCapacity(self, newLen + 28);

        bytes memory buffer = self.inputBuffer;
        uint256 bigEndian = _bswap32(value);
        assembly ("memory-safe") {
            mstore(add(add(buffer, 0x20), oldLen), shl(224, bigEndian))
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function _appendDigest32(State memory self, bytes32 digest) private pure {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + DIGEST_BYTES;
        _ensureCapacity(self, newLen);

        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            mstore(add(add(buffer, 0x20), oldLen), digest)
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function _appendDigestU64LE(State memory self, bytes32 digest) private pure {
        uint256 oldLen = self.inputLen;
        uint256 newLen = oldLen + DIGEST_BYTES;
        _ensureCapacity(self, newLen);

        uint256 value = uint256(digest);
        // each cast takes one 64-bit word of the digest, and drops the rest on purpose
        // forge-lint: disable-start(unsafe-typecast)
        uint256 reordered = (_bswap64(uint64(value >> 192)) << 192)
            | (_bswap64(uint64(value >> 128)) << 128) | (_bswap64(uint64(value >> 64)) << 64)
            | _bswap64(uint64(value));
        // forge-lint: disable-end(unsafe-typecast)

        bytes memory buffer = self.inputBuffer;
        assembly ("memory-safe") {
            mstore(add(add(buffer, 0x20), oldLen), reordered)
        }

        self.inputLen = newLen;
        self.outputIndex = 0;
    }

    function _ensureCapacity(State memory self, uint256 minCapacity) private pure {
        uint256 capacity = self.inputBuffer.length;
        if (capacity >= minCapacity) {
            return;
        }

        uint256 newCapacity = capacity == 0 ? INITIAL_CAPACITY : capacity;
        while (newCapacity < minCapacity) {
            newCapacity <<= 1;
        }

        bytes memory newBuffer;
        bytes memory oldBuffer = self.inputBuffer;
        uint256 usedLen = self.inputLen;

        assembly ("memory-safe") {
            newBuffer := mload(0x40)
            mstore(newBuffer, newCapacity)
            mstore(0x40, add(newBuffer, and(add(add(newCapacity, 0x20), 0x1f), not(0x1f))))
            if usedLen {
                mcopy(add(newBuffer, 0x20), add(oldBuffer, 0x20), usedLen)
            }
        }

        self.inputBuffer = newBuffer;
    }

    function _bswap32(uint32 x) private pure returns (uint256) {
        return ((uint256(x) & 0x000000ff) << 24) | ((uint256(x) & 0x0000ff00) << 8)
            | ((uint256(x) & 0x00ff0000) >> 8) | ((uint256(x) & 0xff000000) >> 24);
    }

    function _bswap64(uint64 x) private pure returns (uint256 r) {
        assembly ("memory-safe") {
            // Swap adjacent bytes
            r := or(shr(8, and(x, 0xFF00FF00FF00FF00)), shl(8, and(x, 0x00FF00FF00FF00FF)))
            // Swap adjacent 16-bit pairs
            r := or(shr(16, and(r, 0xFFFF0000FFFF0000)), shl(16, and(r, 0x0000FFFF0000FFFF)))
            // Swap 32-bit halves
            r := or(shr(32, r), shl(32, and(r, 0xFFFFFFFF)))
        }
    }
}
