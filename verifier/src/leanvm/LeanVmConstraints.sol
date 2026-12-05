// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { LeanVmGroupedLogUp as Grouped } from "./LeanVmGroupedLogUp.sol";

/// @dev The AIR and LogUp constraint polynomial of the leanVM tables, deployed apart from the
/// terminal verifier so that each contract fits the code size limit. Pure; the values must be
/// canonical packed quintic elements, which the caller's transcript reader guarantees.
contract LeanVmConstraints {
    function evaluate(
        Grouped.Layout calldata layout,
        Grouped.Claims calldata claims,
        Grouped.Challenges calldata challenges,
        uint256[] calldata point
    ) external pure returns (uint256) {
        return Grouped.evaluate(layout, claims, challenges, point);
    }
}
