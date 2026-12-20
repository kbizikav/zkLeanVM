// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

/// @dev Out-of-line copies of KoalaBearExt5.add and KoalaBearExt5.sub, bit-identical to them for
/// every input. KoalaBearExt5's own versions are branchless and get inlined; this library is for
/// code whose contract has little EIP-170 room left, where one shared copy of each is cheaper in
/// bytes. No contract uses it at present: the AIR, LogUp and WHIR fold arithmetic call
/// KoalaBearExt5 since LeanVmConstraints and LeanVmWhirRounds got optimizer runs of their own
/// (foundry.toml). The tests keep comparing it with KoalaBearExt5.
library KoalaBearExt5Shared {
    /// @dev Same result as KoalaBearExt5.add for every input.
    function add(uint256 a, uint256 b) internal pure returns (uint256 out) {
        assembly ("memory-safe") {
            // solc never inlines a function containing `leave`. One shared copy costs a
            // call but saves about 3 KiB of runtime, which pays for the optimizer setting
            // in foundry.toml.
            function addLanes(x, y) -> z {
                let sum := add(x, y)
                let highBits :=
                    and(
                        add(
                            sum,
                            0x00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000000000
                        ),
                        0x8000000080000000800000008000000080000000000000000000000000000000
                    )
                z := and(sum, 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000)
                // No lane reached the modulus.
                if iszero(highBits) { leave }
                // Subtracting whole p's at bit 96 and above commutes with the mask.
                z := sub(z, mul(shr(31, highBits), 0x7f000001))
            }
            out := addLanes(a, b)
        }
    }

    /// @dev Same result as KoalaBearExt5.sub for every input, kept out of line like add.
    function sub(uint256 a, uint256 b) internal pure returns (uint256 out) {
        assembly ("memory-safe") {
            function subLanes(x, y) -> z {
                let tmp :=
                    sub(
                        add(x, 0x7f0000017f0000017f0000017f0000017f000001000000000000000000000000),
                        y
                    )
                let highBits :=
                    and(
                        add(
                            tmp,
                            0x00ffffff00ffffff00ffffff00ffffff00ffffff000000000000000000000000
                        ),
                        0x8000000080000000800000008000000080000000000000000000000000000000
                    )
                z := and(tmp, 0xffffffffffffffffffffffffffffffffffffffff000000000000000000000000)
                // Every lane borrowed.
                if iszero(highBits) { leave }
                z := sub(z, mul(shr(31, highBits), 0x7f000001))
            }
            out := subLanes(a, b)
        }
    }
}
