// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// A one-time signature: Winternitz chains with tweaked hashes (as WOTS-TW of SPHINCS+) and,
/// in place of checksum chains, digits that must sum to a target (the target-sum encoding of
/// eprint 2025/055): the signer tries nonces until the message's digits do. A high target
/// leaves the verifier few hashes. Values are 16 bytes, so a step hashes one word.
///
/// A signature is `seed (14 bytes) | nonce (18 bytes) | chains values (16 bytes each)`, and
/// with `i` and `j` one byte each:
///   digits = the first `chains` groups of `bits` bits of keccak256(seed | nonce | message)
///   a step of chain i from place j: x' = the first 16 bytes of keccak256(seed | i | j | x)
///   key    = keccak256(seed | 0 x 18 | every chain at place 2^bits - 1)
/// The three hash inputs are of different lengths (`chains` is not 2).
library Wots {
    error BadSignature();

    /// The key that signed `message`, if `signature` is one. `bits * chains` is at most 256.
    function recover(
        bytes32 message,
        bytes calldata signature,
        uint256 bits,
        uint256 chains,
        uint256 target
    ) internal pure returns (bytes32 key) {
        if (signature.length != 32 + 16 * chains) revert BadSignature();
        assembly ("memory-safe") {
            let head := calldataload(signature.offset)
            mstore(0x00, head)
            mstore(0x20, message)
            let digits := keccak256(0x00, 0x40)
            let seed := shl(144, shr(144, head))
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
            key := keccak256(ends, add(32, shl(4, chains)))
        }
    }
}
