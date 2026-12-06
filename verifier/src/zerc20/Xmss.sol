// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// A signature of a key that signs 2^height times: a Merkle tree of one-time keys, as XMSS
/// is, in parameters of this repository's own. The signer keeps count: a one-time key that
/// signs twice lets others forge.
///
/// A one-time key is Winternitz chains with tweaked hashes (as WOTS-TW of SPHINCS+) and, in
/// place of checksum chains, digits that must sum to a target (the target-sum encoding of
/// eprint 2025/055): the signer tries nonces until the message's digits do. A high target
/// leaves the verifier few hashes. Values are 16 bytes, so a step hashes one word.
///
/// A signature is `seed (13 bytes) | leaf (1 byte) | nonce (18 bytes) | chains values | height
/// siblings`, values and siblings of 16 bytes, `leaf` the one-time key that signs. With `i`,
/// `j` and `level` one byte each, hashes cut to their first 16 bytes but for the first and
/// the last:
///   digits = the first `chains` groups of `bits` bits of keccak256(seed | leaf | nonce | message)
///   a step of chain i from place j: x' = keccak256(seed | leaf | i | j | x)
///   the one-time key: keccak256(seed | leaf | 0 x 18 | every chain at place 2^bits - 1)
///   a node over two: keccak256(seed | level | its place in its level, 2 bytes | left | right)
///   key    = keccak256(seed | the tree's root)
/// The five hash inputs are of different lengths (`chains` is neither 1 nor 2).
library Xmss {
    error BadSignature();

    /// The key that signed `message`, if `signature` is one. `bits * chains` is at most 256,
    /// `height` at most 8.
    function recover(
        bytes32 message,
        bytes calldata signature,
        uint256 bits,
        uint256 chains,
        uint256 target,
        uint256 height
    ) internal pure returns (bytes32 key) {
        if (signature.length != 32 + 16 * (chains + height)) revert BadSignature();
        // the one-time key, then its way up the tree: apart, so that the chains' loop keeps
        // few values on the stack
        uint256 node;
        assembly ("memory-safe") {
            let head := calldataload(signature.offset)
            mstore(0x00, head)
            mstore(0x20, message)
            let digits := keccak256(0x00, 0x40)
            let seed := shl(144, shr(144, head)) // with the leaf: the one-time key's own
            let ends := mload(0x40)
            mstore(ends, seed)
            let one := shl(128, 1) // a step in the place, where the tweak holds it
            let top := shl(128, sub(shl(bits, 1), 1))
            let shift := sub(128, bits)
            let from := add(signature.offset, 32)
            let to := add(ends, 32)
            let sum := 0
            for { let end := add(to, shl(4, chains)) } lt(to, end) { to := add(to, 16) } {
                let place := shl(128, shr(shift, shr(128, digits))) // the digit, as `one` is
                digits := shl(bits, digits)
                sum := add(sum, place)
                let x := shr(128, calldataload(from))
                for { } lt(place, top) { place := add(place, one) } {
                    mstore(0x00, or(or(seed, place), x))
                    x := shr(128, keccak256(0x00, 0x20))
                }
                mstore(to, shl(128, x))
                from := add(from, 16)
                seed := add(seed, shl(136, 1)) // the next chain's tweak
            }
            if iszero(eq(sum, shl(128, target))) {
                mstore(0x00, 0x5cd5d233) // BadSignature()
                revert(0x1c, 0x04)
            }
            node := shr(128, keccak256(ends, add(32, shl(4, chains))))
        }
        assembly ("memory-safe") {
            let head := calldataload(signature.offset)
            let seed := shl(152, shr(152, head))
            let place := byte(13, head)
            let from := add(signature.offset, add(32, shl(4, chains)))
            for { let level := 0 } lt(level, height) { level := add(level, 1) } {
                let sibling := shr(128, calldataload(from))
                from := add(from, 16)
                let tweak := or(seed, or(shl(144, level), shl(128, shr(1, place))))
                switch and(place, 1)
                case 0 {
                    mstore(0x00, or(tweak, node))
                    mstore(0x20, shl(128, sibling))
                }
                default {
                    mstore(0x00, or(tweak, sibling))
                    mstore(0x20, shl(128, node))
                }
                node := shr(128, keccak256(0x00, 0x30))
                place := shr(1, place)
            }
            if place {
                // a place the tree does not have
                mstore(0x00, 0x5cd5d233) // BadSignature()
                revert(0x1c, 0x04)
            }
            mstore(0x00, or(seed, shl(24, node)))
            key := keccak256(0x00, 29)
        }
    }
}
