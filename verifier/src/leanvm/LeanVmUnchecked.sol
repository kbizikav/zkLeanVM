// SPDX-License-Identifier: MIT
pragma solidity ^0.8.39;

/// @dev Memory array access without solc's bounds check (Panic 0x32). Every call site states
/// why its index is below the array length; nothing here checks it.
library LeanVmUnchecked {
    function get(uint256[] memory values, uint256 index) internal pure returns (uint256 value) {
        assembly ("memory-safe") {
            value := mload(add(add(values, 32), shl(5, index)))
        }
    }

    /// @dev Reverts with solc's own out-of-bounds Panic(0x32) unless `inRange`: a length check
    /// hoisted from the checked reads it stands in for, with the same revert data.
    function inBounds(bool inRange) internal pure {
        if (!inRange) {
            assembly ("memory-safe") {
                mstore(0, shl(224, 0x4e487b71))
                mstore(4, 0x32)
                revert(0, 0x24)
            }
        }
    }

    function put(uint256[] memory values, uint256 index, uint256 value) internal pure {
        assembly ("memory-safe") {
            mstore(add(add(values, 32), shl(5, index)), value)
        }
    }
}
