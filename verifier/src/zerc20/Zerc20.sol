// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {
    LeanVmGroupedTerminalVerifier as Verifier
} from "../leanvm/LeanVmGroupedTerminalVerifier.sol";
import { Wots } from "./Wots.sol";

interface IERC20 {
    function transfer(address to, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
}

/// zERC20: notes of a token, spent by one-time signatures, with no proof checked at a transfer.
/// The contract keeps the chain of what happened and who signed; that a transfer was valid is
/// proved off chain to whoever receives it, and to this contract only when it pays out
/// (leanvm/crates/rec_aggregation/zkdsl_implem/zerc20.py says what the proofs state).
///
/// It hashes with SHA-256 what proofs hash again (the chain, and what a payout pays) and with
/// Keccak what only it hashes (signatures); never in the field of the proofs. A link of the chain is
///   chain' = sha256(chain | uint32 kind | data)
///   1: data = uint64 value | commitment         a deposit
///   2: data = nullifier                         a transfer's nullifiers but for the last
///   3: data = the last nullifier | outRoot      a transfer
contract Zerc20 {
    /// Wots: digits of 3 bits, a target a signer reaches in 2^16 tries on average. Of the
    /// widths, this one costs the least gas to check (test/Wots.t.sol).
    uint256 private constant WOTS_BITS = 3;
    uint256 private constant WOTS_CHAINS = 43;
    uint256 private constant WOTS_TARGET = 207;
    uint256 private constant RECENT = 64;

    IERC20 public immutable TOKEN;
    Verifier public immutable VERIFIER;
    /// The step program and how securely its proofs are checked: what `VERIFIER.verify` returns
    /// for a proof of an exit.
    bytes32 public immutable PROGRAM_ID;

    bytes32 public chain;
    /// The number of events: deposits and transfers.
    uint64 public count;
    /// `recent[n % 64]` is the chain after `n` events, for the last 64 values of `n`.
    bytes32[RECENT] public recent;
    mapping(bytes32 => bool) public nullifierUsed;
    /// Who the withdrawal of a transfer pays, by the transfer's event; zero once paid.
    mapping(uint256 => address) public recipientOf;

    struct Payment {
        uint64 index;
        uint64 value;
    }

    event Deposited(uint256 indexed index, uint64 value, bytes32 commitment, bytes32 chain);
    event Spent(
        uint256 indexed index,
        bytes32[] nullifiers,
        bytes32 outRoot,
        address recipient,
        bytes32 data,
        bytes32 chain
    );
    event Paid(uint256 indexed index, address recipient, uint64 value);

    constructor(IERC20 token, Verifier verifier, bytes32 programId) {
        TOKEN = token;
        VERIFIER = verifier;
        PROGRAM_ID = programId;
    }

    function record(bytes32 next) private returns (uint256 index) {
        index = count;
        chain = next;
        count = uint64(index + 1);
        recent[(index + 1) % RECENT] = next;
    }

    /// `commitment` says who may spend the note (4 bytes an element), not its value: the note is
    /// of whatever is deposited here. Copies of a commitment are not refused: its owner spends
    /// one of them, and picks which.
    function deposit(uint64 value, bytes32 commitment) external {
        require(value != 0, "VALUE");
        require(TOKEN.transferFrom(msg.sender, address(this), value), "TOKEN");
        bytes32 next = sha256(abi.encodePacked(chain, uint32(1), value, commitment));
        emit Deposited(record(next), value, commitment, next);
    }

    /// A transfer: spends the notes of `nullifiers`, each the hash of a one-time key that signs
    /// here, and makes the notes of `outRoot`. No proof is checked: whoever receives a note
    /// checks the transfer's. `data` is whatever else the keys sign (where the proof and the
    /// encrypted notes are). If the transfer withdraws, `recipient` is who `claim` pays.
    function spend(
        bytes32[] calldata nullifiers,
        bytes32 outRoot,
        address recipient,
        bytes32 data,
        bytes[] calldata signatures
    ) external {
        bytes32 message = keccak256(
            abi.encode(block.chainid, address(this), nullifiers, outRoot, recipient, data)
        );
        uint256 index = consume(nullifiers, outRoot, message, signatures);
        if (recipient != address(0)) recipientOf[index] = recipient;
        emit Spent(index, nullifiers, outRoot, recipient, data, chain);
    }

    /// A transfer that whoever sends it pays for: it lands, with the notes of `outRoot`, as the
    /// sender pays `payValue` of the token to `payTo`, or not at all. This is how a note is
    /// sold for the token at once: `outRoot` holds a note for an agent, who checks the
    /// transfer's proof off chain, sends this, and later withdraws many such notes in one go.
    /// After `deadline` it lands unpaid, for anyone, with the notes of `refundRoot` instead
    /// (the seller's own): the keys sign once, so a signature nobody acts on must not leave
    /// the notes spent for nothing or unspendable.
    function spendPaid(
        bytes32[] calldata nullifiers,
        bytes32 outRoot,
        bytes32 refundRoot,
        address payTo,
        uint64 payValue,
        uint64 deadline,
        bytes32 data,
        bytes[] calldata signatures
    ) external {
        // nine words before the nullifiers, where `spend` signs six: no message is of both
        bytes32 message = keccak256(
            abi.encode(
                block.chainid,
                address(this),
                nullifiers,
                outRoot,
                refundRoot,
                payTo,
                payValue,
                deadline,
                data
            )
        );
        bool paid = block.timestamp <= deadline;
        bytes32 root = paid ? outRoot : refundRoot;
        uint256 index = consume(nullifiers, root, message, signatures);
        emit Spent(index, nullifiers, root, address(0), data, chain);
        if (paid) require(TOKEN.transferFrom(msg.sender, payTo, payValue), "TOKEN");
    }

    /// Spends the notes of `nullifiers`, whose keys sign `message`, and adds the transfer to
    /// the chain.
    function consume(
        bytes32[] calldata nullifiers,
        bytes32 outRoot,
        bytes32 message,
        bytes[] calldata signatures
    ) private returns (uint256 index) {
        uint256 last = nullifiers.length - 1;
        require(signatures.length == last + 1, "SIGNATURES");
        bytes32 next = chain;
        for (uint256 i; i <= last; ++i) {
            bytes32 nullifier = nullifiers[i];
            require(!nullifierUsed[nullifier], "SPENT");
            nullifierUsed[nullifier] = true;
            require(
                Wots.recover(message, signatures[i], WOTS_BITS, WOTS_CHAINS, WOTS_TARGET)
                    == nullifier,
                "SIGNATURE"
            );
            next = i < last
                ? sha256(abi.encodePacked(next, uint32(2), nullifier))
                : sha256(abi.encodePacked(next, uint32(3), nullifier, outRoot));
        }
        index = record(next);
    }

    /// Pays what transfers withdraw. `proof` is of an exit: that under the chain as it was
    /// after `anchor` events (one of the last 64), each event `index` is a valid transfer that
    /// withdraws `value`. Anyone may call: the transfer named who is paid. A payment already
    /// made is passed over, so that paying one of a batch first does not stop the batch.
    function claim(
        uint256 anchor,
        Payment[] calldata payments,
        Verifier.Program calldata program,
        Verifier.Proof calldata proof
    ) external {
        require(anchor <= count && count - anchor < RECENT, "ANCHOR");
        // what the exit states: the chain, then each payment, hashed as the proof hashes them
        bytes32 digest = recent[anchor % RECENT];
        for (uint256 i; i < payments.length; ++i) {
            digest = sha256(abi.encodePacked(digest, payments[i].index, payments[i].value));
        }
        for (uint256 k; k < 8; ++k) {
            // 30 bits of each word: an element of the proof's field
            require(
                proof.applicationRoot[k] == (uint256(digest) >> (224 - 32 * k)) & 0x3fffffff,
                "STATEMENT"
            );
        }
        require(VERIFIER.verify(program, proof) == PROGRAM_ID, "PROGRAM");
        for (uint256 i; i < payments.length; ++i) {
            (uint256 index, uint64 value) = (payments[i].index, payments[i].value);
            address recipient = recipientOf[index];
            if (recipient == address(0)) continue; // paid, or the transfer named no one
            delete recipientOf[index];
            require(TOKEN.transfer(recipient, value), "TOKEN");
            emit Paid(index, recipient, value);
        }
    }
}
