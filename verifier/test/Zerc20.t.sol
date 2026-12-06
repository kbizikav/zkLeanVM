// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import { Test, console2 } from "forge-std/Test.sol";
import { Zerc20, IERC20 } from "../src/zerc20/Zerc20.sol";
import {
    LeanVmGroupedTerminalVerifier as Verifier
} from "../src/leanvm/LeanVmGroupedTerminalVerifier.sol";
import { LeanVmConstraints } from "../src/leanvm/LeanVmConstraints.sol";
import { LeanVmExecutionClaims } from "../src/leanvm/LeanVmExecutionClaims.sol";
import { LeanVmWhirRounds } from "../src/leanvm/LeanVmWhirRounds.sol";
import { XmssSigner } from "./Xmss.t.sol";

contract Token is IERC20 {
    mapping(address => uint256) public balanceOf;

    constructor() {
        balanceOf[msg.sender] = 1000;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        return transferFrom(msg.sender, to, value);
    }

    function transferFrom(address from, address to, uint256 value) public returns (bool) {
        balanceOf[from] -= value;
        balanceOf[to] += value;
        return true;
    }
}

/// zERC20 on chain against a proof made off chain (`xmss-terminal zerc20` of prover/ wrote
/// testdata/zerc20_exit): two deposits, a transfer that spends both and withdraws, and the
/// payout that the proof of an exit allows. The contract hashes with SHA-256 and Keccak only.
/// The gas logged for a call of the contract is a transaction's: forge counts the 21,000 and
/// the calldata of a call a test makes.
contract Zerc20Test is Test {
    string private constant DATA = "testdata/zerc20_exit/";
    address private constant RECIPIENT = address(0xbeef);

    /// What the prover proved about: the deposits, the transfer, and the chain after them.
    struct Scenario {
        uint64[2] values;
        bytes32[2] commitments;
        bytes32[2] nullifiers;
        bytes32 outRoot;
        uint64 withdrawn;
        bytes32 chain;
    }

    function decode(bytes calldata data)
        external
        pure
        returns (Verifier.Program memory, Verifier.Proof memory)
    {
        return abi.decode(data[4:], (Verifier.Program, Verifier.Proof));
    }

    /// The gas of a call that is already encoded: the signer of the tests leaves this
    /// contract's memory large, and encoding then costs what a transaction does not pay.
    function sent(address to, bytes memory call) private returns (uint256 gas) {
        gas = gasleft();
        (bool ok,) = to.call(call);
        gas -= gasleft();
        assertTrue(ok);
    }

    function secret(uint256 i) private pure returns (bytes32) {
        return keccak256(abi.encode("zerc20 test key", i));
    }

    /// The nullifiers the prover is given (prover/src/lib.rs, `zerc20_exit`): the keys of this test.
    function testKeys() external pure {
        console2.logBytes32(XmssSigner.key(secret(0), 3, 43, 4));
        console2.logBytes32(XmssSigner.key(secret(1), 3, 43, 4));
    }

    /// What a transfer costs per note it spends: a signature to check and a nullifier to mark.
    function testSpendPerNote() external {
        Zerc20 zerc20 = new Zerc20(new Token(), Verifier(address(0)), 0);
        zerc20.deposit(1, bytes32(uint256(1))); // so that no transfer is the chain's first event
        uint256 key;
        for (uint256 notes = 1; notes <= 3; notes += 2) {
            bytes32[] memory nullifiers = new bytes32[](notes);
            for (uint256 i; i < notes; ++i) {
                nullifiers[i] = XmssSigner.key(secret(key + i), 3, 43, 4);
            }
            bytes32 message = keccak256(
                abi.encode(
                    block.chainid, address(zerc20), nullifiers, bytes32(0), RECIPIENT, bytes32(0)
                )
            );
            bytes[] memory signatures = new bytes[](notes);
            for (uint256 i; i < notes; ++i) {
                signatures[i] = XmssSigner.sign(secret(key + i), message, 3, 43, 207, 4, 0);
            }
            key += notes;
            console2.log(
                "notes",
                notes,
                "gas of the transfer",
                sent(
                    address(zerc20),
                    abi.encodeCall(
                        zerc20.spend, (nullifiers, bytes32(0), RECIPIENT, bytes32(0), signatures)
                    )
                )
            );
        }
    }

    function testDepositSpendClaim() external {
        Scenario memory scenario =
            abi.decode(vm.readFileBinary(string.concat(DATA, "scenario.abi")), (Scenario));
        bytes memory data = vm.readFileBinary(string.concat(DATA, "calldata.bin"));
        (Verifier.Program memory program, Verifier.Proof memory proof) = this.decode(data);
        Verifier verifier = new Verifier(
            new LeanVmExecutionClaims(new LeanVmConstraints()), new LeanVmWhirRounds()
        );
        Token token = new Token();
        Zerc20 zerc20 = new Zerc20(token, verifier, keccak256(abi.encode(program)));
        console2.log("zERC20 exit programId");
        console2.logBytes32(zerc20.PROGRAM_ID());

        uint256 gas = gasleft();
        zerc20.deposit(scenario.values[0], scenario.commitments[0]);
        console2.log("gas of the first deposit", gas - gasleft());
        gas = gasleft();
        zerc20.deposit(scenario.values[1], scenario.commitments[1]);
        console2.log("gas of a deposit", gas - gasleft());
        assertEq(token.balanceOf(address(zerc20)), 112);

        // the transfer: each note's key signs it
        bytes32[] memory nullifiers = new bytes32[](2);
        for (uint256 i; i < 2; ++i) {
            nullifiers[i] = XmssSigner.key(secret(i), 3, 43, 4);
            assertEq(
                nullifiers[i],
                scenario.nullifiers[i],
                "the prover's nullifiers are not this test's keys"
            );
        }
        bytes32 message = keccak256(
            abi.encode(
                block.chainid, address(zerc20), nullifiers, scenario.outRoot, RECIPIENT, bytes32(0)
            )
        );
        bytes[] memory signatures = new bytes[](2);
        for (uint256 i; i < 2; ++i) {
            signatures[i] = XmssSigner.sign(secret(i), message, 3, 43, 207, 4, 0);
        }
        bytes memory forged = signatures[1];
        signatures[1] = signatures[0];
        vm.expectRevert(bytes("SIGNATURE"));
        zerc20.spend(nullifiers, scenario.outRoot, RECIPIENT, bytes32(0), signatures);
        signatures[1] = forged;
        // another recipient is another message
        vm.expectRevert();
        zerc20.spend(nullifiers, scenario.outRoot, address(this), bytes32(0), signatures);
        console2.log(
            "gas of a transfer of 2 notes",
            sent(
                address(zerc20),
                abi.encodeCall(
                    zerc20.spend, (nullifiers, scenario.outRoot, RECIPIENT, bytes32(0), signatures)
                )
            )
        );
        assertEq(zerc20.chain(), scenario.chain, "the chain the proof is about");
        vm.expectRevert(bytes("SPENT"));
        zerc20.spend(nullifiers, scenario.outRoot, RECIPIENT, bytes32(0), signatures);

        // the payout: the transfer is event 2, under the chain after 3 events
        Zerc20.Payment[] memory payments = new Zerc20.Payment[](1);
        payments[0] = Zerc20.Payment(2, scenario.withdrawn + 1);
        vm.expectRevert(bytes("STATEMENT"));
        zerc20.claim(3, payments, program, proof);
        payments[0].value = scenario.withdrawn;
        vm.expectRevert(bytes("STATEMENT"));
        zerc20.claim(2, payments, program, proof);
        proof.rootValue ^= 1;
        vm.expectRevert();
        zerc20.claim(3, payments, program, proof);
        proof.rootValue ^= 1;
        gas = gasleft();
        (bool verified,) = address(verifier).staticcall(data);
        console2.log("gas of the proof's check alone, execution only", gas - gasleft());
        assertTrue(verified);
        console2.log(
            "gas of a payout",
            sent(address(zerc20), abi.encodeCall(zerc20.claim, (3, payments, program, proof)))
        );
        console2.log("calldata bytes of the proof", data.length);
        assertEq(token.balanceOf(RECIPIENT), scenario.withdrawn);
        // paid already: passed over, so that a batch holding it still pays the others
        zerc20.claim(3, payments, program, proof);
        assertEq(token.balanceOf(RECIPIENT), scenario.withdrawn);
        assertEq(token.balanceOf(address(zerc20)), 112 - scenario.withdrawn);
    }

    /// A note sold to an agent: the transfer lands as the agent pays, or not at all. An offer
    /// nobody took expires, and the key signs another.
    function testSpendPaid() external {
        Token token = new Token();
        Zerc20 zerc20 = new Zerc20(token, Verifier(address(0)), 0);
        zerc20.deposit(100, bytes32(uint256(1)));
        bytes32 outRoot = bytes32(uint256(2));
        uint64 deadline = uint64(block.timestamp + 600);
        address agent = address(0xa6e47);
        bytes[] memory signatures = new bytes[](1);
        bytes32[] memory nullifiers = new bytes32[](1);
        nullifiers[0] = XmssSigner.key(secret(0), 3, 43, 4);

        // sold for 97 to an agent who never pays (here, who holds nothing)
        signatures[0] = sell(zerc20, nullifiers, outRoot, 97, deadline, 0);
        vm.prank(agent);
        vm.expectRevert();
        zerc20.spendPaid(nullifiers, outRoot, RECIPIENT, 97, deadline, 0, signatures);
        assertFalse(zerc20.nullifierUsed(nullifiers[0]), "unpaid, the notes stay");
        vm.expectRevert(); // a lower price is another message
        zerc20.spendPaid(nullifiers, outRoot, RECIPIENT, 96, deadline, 0, signatures);
        token.transfer(agent, 500);
        vm.warp(deadline + 1);
        vm.prank(agent);
        vm.expectRevert(bytes("EXPIRED"));
        zerc20.spendPaid(nullifiers, outRoot, RECIPIENT, 97, deadline, 0, signatures);

        // the same key signs another offer, with its next one-time key
        (outRoot, deadline) = (bytes32(uint256(3)), deadline + 600);
        signatures[0] = sell(zerc20, nullifiers, outRoot, 96, deadline, 1);
        bytes32 before = zerc20.chain();
        bytes memory call = abi.encodeCall(
            zerc20.spendPaid, (nullifiers, outRoot, RECIPIENT, 96, deadline, 0, signatures)
        );
        vm.prank(agent);
        console2.log("gas of a paid transfer of 1 note", sent(address(zerc20), call));
        assertEq(token.balanceOf(RECIPIENT), 96);
        assertEq(token.balanceOf(agent), 404);
        bytes32 link = sha256(abi.encodePacked(before, uint32(3), nullifiers[0], outRoot));
        assertEq(zerc20.chain(), link, "the notes of the sale");
        vm.prank(agent);
        vm.expectRevert(bytes("SPENT"));
        zerc20.spendPaid(nullifiers, outRoot, RECIPIENT, 96, deadline, 0, signatures);
    }

    /// The offer of the note of `secret(0)`, signed with its one-time key `leaf`.
    function sell(
        Zerc20 zerc20,
        bytes32[] memory nullifiers,
        bytes32 outRoot,
        uint64 payValue,
        uint64 deadline,
        uint256 leaf
    ) private view returns (bytes memory) {
        bytes32 message = keccak256(
            abi.encode(
                block.chainid,
                address(zerc20),
                nullifiers,
                outRoot,
                RECIPIENT,
                payValue,
                deadline,
                bytes32(0)
            )
        );
        return XmssSigner.sign(secret(0), message, 3, 43, 207, 4, leaf);
    }
}
