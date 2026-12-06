//! zERC20 as the application of a chain of steps: what `zkdsl_implem/zerc20.py` checks,
//! computed natively, and the witness of a step of each kind (of a transfer, of the history, of
//! an exit). That file says what a proof states, and what the contract hashes.
use std::collections::BTreeMap;

use backend::{PrimeCharacteristicRing, PrimeField32, poseidon_hash_slice, poseidon16_compress_pair};
use lean_vm::{DIGEST_LEN, F};

use crate::{AggregationError, StepHint, StepProgram, StepProof};

pub type Digest = [F; DIGEST_LEN];
/// 32 bytes as the contract holds them: a chain, a nullifier, a digest of SHA-256.
pub type Bytes32 = [u8; 32];

const TAG_TO: usize = 1;
const TAG_NOTE: usize = 2;
const TAG_DEPOSIT: usize = 3;
const TAG_SPEND: usize = 4;
const TAG_LEAF: usize = 5;
const TAG_OUT: usize = 6;
const TAG_ACC: usize = 7;
const TAG_TX: usize = 8;
const TAG_HIST: usize = 9;
const TAG_EXIT: usize = 10;
const TAG_COMMIT: usize = 11;
const LINK_DEPOSIT: usize = 1;
const LINK_NULLIFIER: usize = 2;
const LINK_SPEND: usize = 3;
const STEP_TRANSFER: usize = 0;
const STEP_HISTORY: usize = 1;
const STEP_EXIT: usize = 2;
const STEP_FOLD: usize = 3;
/// What `StepProgram::compile` takes for `zerc20`: the program is padded past 2^17
/// instructions, as the terminal node wants of the program whose lift it reads.
pub const CONSTANTS: [(&str, usize); 1] = [("BYTECODE_PAD_PLACEHOLDER", 60_000)];
/// The depth of the tree of what happened on chain.
pub const TREE_DEPTH: usize = 32;
const N_LIMBS: usize = 4;
/// Notes spent in one step, and notes a transfer makes.
pub const MAX_NOTES: usize = 8192;

/// The hash of a chunk `[tag, second, 0...]` followed by `parts`.
fn tagged(tag: usize, second: usize, parts: &[&[F]]) -> Digest {
    let mut data = vec![F::from_usize(tag), F::from_usize(second)];
    data.resize(DIGEST_LEN, F::ZERO);
    parts.iter().for_each(|part| data.extend_from_slice(part));
    poseidon_hash_slice(&data)
}

fn limbs(value: u64) -> [u64; N_LIMBS] {
    std::array::from_fn(|k| (value >> (16 * k)) & 0xffff)
}

/// An amount as the guest holds it: 4 limbs of 16 bits in a chunk.
pub fn amount(value: u64) -> Digest {
    let limbs = limbs(value);
    std::array::from_fn(|k| limbs.get(k).map_or(F::ZERO, |&limb| F::from_u64(limb)))
}

/// SHA-256: all the contract hashes the chain with.
pub fn sha256(message: &[u8]) -> Bytes32 {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
        0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
        0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
        0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
        0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
        0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut state: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut padded = message.to_vec();
    padded.push(0x80);
    padded.resize((padded.len() + 8).next_multiple_of(64) - 8, 0);
    padded.extend((8 * message.len() as u64).to_be_bytes());
    for block in padded.chunks(64) {
        let mut w = [0u32; 64];
        for (word, bytes) in w.iter_mut().zip(block.chunks(4)) {
            *word = u32::from_be_bytes(bytes.try_into().unwrap());
        }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        for t in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add((e & f) ^ (!e & g))
                .wrapping_add(K[t])
                .wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let t2 = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
        }
        for (word, add) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *word = word.wrapping_add(add);
        }
    }
    let bytes: Vec<u8> = state.iter().flat_map(|word| word.to_be_bytes()).collect();
    bytes.try_into().unwrap()
}

/// Bytes as the guest takes them: 2 bytes a number.
fn halves(bytes: &[u8]) -> Vec<F> {
    bytes
        .chunks(2)
        .map(|half| F::from_usize(256 * half[0] as usize + half[1] as usize))
        .collect()
}

/// A commitment or an `out_root` as the chain holds it: 4 bytes an element.
pub fn bytes(digest: &Digest) -> Bytes32 {
    let bytes: Vec<u8> = digest
        .iter()
        .flat_map(|element| element.as_canonical_u32().to_be_bytes())
        .collect();
    bytes.try_into().unwrap()
}

/// The nullifier that proofs hold, of the 32 bytes the chain holds (the hash of the key that
/// signs the transfer).
pub fn nullifier(on_chain: &Bytes32) -> Digest {
    let halves = halves(on_chain);
    poseidon16_compress_pair(halves[..8].try_into().unwrap(), halves[8..].try_into().unwrap())
}

/// The chain after a link.
pub fn link(chain: &Bytes32, kind: usize, data: &[u8]) -> Bytes32 {
    sha256(&[chain, &(kind as u32).to_be_bytes()[..], data].concat())
}

/// What happens on chain.
#[derive(Debug, Clone)]
pub enum Event {
    /// `commitment` is of who may spend it ([`Note::commitment`]); the value is the chain's
    Deposit { value: u64, commitment: Digest },
    /// a transfer: the nullifiers of the notes it spends, as the chain holds them
    Spend { nullifiers: Vec<Bytes32>, out_root: Digest },
}

impl Event {
    pub fn tx_leaf(&self) -> Digest {
        match self {
            Self::Deposit { value, commitment } => tagged(TAG_DEPOSIT, 0, &[&amount(*value), commitment]),
            Self::Spend { nullifiers, out_root } => {
                let nullifiers: Vec<_> = nullifiers.iter().map(nullifier).collect();
                spend(&chain_nullifiers([F::ZERO; DIGEST_LEN], &nullifiers), out_root)
            }
        }
    }

    /// The links it adds to the chain: the kind and the data of each.
    fn links(&self) -> Vec<(usize, Vec<u8>)> {
        match self {
            Self::Deposit { value, commitment } => {
                vec![(LINK_DEPOSIT, [&value.to_be_bytes()[..], &bytes(commitment)].concat())]
            }
            Self::Spend { nullifiers, out_root } => {
                let (last, others) = nullifiers.split_last().expect("a transfer spends a note");
                let mut links: Vec<_> = others.iter().map(|other| (LINK_NULLIFIER, other.to_vec())).collect();
                links.push((LINK_SPEND, [&last[..], &bytes(out_root)].concat()));
                links
            }
        }
    }
}

/// Who may spend a note: whoever knows `secret`, under `nullifier`.
pub fn address(secret: &Digest, nullifier: &Digest) -> Digest {
    tagged(TAG_TO, 0, &[secret, nullifier])
}

#[derive(Debug, Clone)]
pub struct Note {
    pub to: Digest,
    pub value: u64,
    pub salt: Digest,
}

impl Note {
    pub fn hash(&self) -> Digest {
        tagged(TAG_NOTE, 0, &[&self.to, &amount(self.value), &self.salt])
    }

    /// What a deposit of this note puts on chain: who may spend it, not its value, which is
    /// whatever the contract took.
    pub fn commitment(&self) -> Digest {
        tagged(TAG_COMMIT, 0, &[&self.to, &self.salt])
    }

    /// The deposit that makes this note.
    pub fn deposit(&self) -> Event {
        Event::Deposit {
            value: self.value,
            commitment: self.commitment(),
        }
    }
}

/// The `tx_leaf` of a transfer.
pub fn spend(nullifiers: &Digest, out_root: &Digest) -> Digest {
    tagged(TAG_SPEND, 0, &[nullifiers, out_root])
}

/// `nullifiers`, chained after `so_far` (zero for none).
pub fn chain_nullifiers<'a>(so_far: Digest, nullifiers: impl IntoIterator<Item = &'a Digest>) -> Digest {
    nullifiers.into_iter().fold(so_far, |chained, nullifier| {
        poseidon16_compress_pair(&chained, nullifier)
    })
}

/// Where a leaf is in a tree: its index and the siblings from it to the root.
#[derive(Debug, Clone)]
pub struct Path {
    pub index: usize,
    pub siblings: Vec<Digest>,
}

/// The root of the tree of `depth` over `leaves` and zeros, and the siblings of leaf `index`.
fn merkle(leaves: &[Digest], depth: usize, index: usize) -> (Digest, Path) {
    let mut level = leaves.to_vec();
    let mut empty = [F::ZERO; DIGEST_LEN];
    let mut siblings = vec![];
    for height in 0..depth {
        siblings.push(level.get((index >> height) ^ 1).copied().unwrap_or(empty));
        level = level
            .chunks(2)
            .map(|pair| poseidon16_compress_pair(&pair[0], pair.get(1).unwrap_or(&empty)))
            .collect();
        empty = poseidon16_compress_pair(&empty, &empty);
    }
    (level.first().copied().unwrap_or(empty), Path { index, siblings })
}

fn out_depth(n_notes: usize) -> usize {
    n_notes.next_power_of_two().ilog2() as usize
}

/// What a transfer says of its outputs: zero for none, else the tagged root of their tree.
pub fn out_root(notes: &[Note]) -> Digest {
    if notes.is_empty() {
        return [F::ZERO; DIGEST_LEN];
    }
    let hashes: Vec<_> = notes.iter().map(Note::hash).collect();
    let depth = out_depth(notes.len());
    tagged(TAG_OUT, depth, &[&merkle(&hashes, depth, 0).0])
}

/// Where output `index` of a transfer is among its outputs: what its receiver keeps.
pub fn out_path(notes: &[Note], index: usize) -> Path {
    let hashes: Vec<_> = notes.iter().map(Note::hash).collect();
    merkle(&hashes, out_depth(notes.len()), index).1
}

/// What the proof of a transfer states.
pub fn transfer_statement(root: &Digest, nullifiers: &Digest, out_root: &Digest, withdrawn: u64) -> Digest {
    tagged(TAG_TX, 0, &[root, nullifiers, out_root, &amount(withdrawn)])
}

fn accumulator_statement(root: &Digest, nullifiers: &Digest, sum: u64) -> Digest {
    tagged(TAG_ACC, 0, &[root, nullifiers, &amount(sum)])
}

/// What happened on chain: the events, and the tree of them, where each leaf holds the root
/// before it.
/// ponytail: recomputed from all leaves at every call; keep the frontier when chains get long.
#[derive(Debug, Clone, Default)]
pub struct History {
    events: Vec<Event>,
    tx_leaves: Vec<Digest>,
    leaves: Vec<Digest>,
    /// `roots_before[i]` is the root before event `i`
    roots_before: Vec<Digest>,
}

impl History {
    pub fn count(&self) -> usize {
        self.events.len()
    }

    pub fn root(&self) -> Digest {
        merkle(&self.leaves, TREE_DEPTH, 0).0
    }

    /// The links of the chain: the event each is of, its kind and its data.
    fn links(&self) -> Vec<(usize, usize, Vec<u8>)> {
        let links =
            |(index, event): (usize, &Event)| event.links().into_iter().map(move |(kind, data)| (index, kind, data));
        self.events.iter().enumerate().flat_map(links).collect()
    }

    /// The number of links: what a proof of the whole history follows.
    pub fn n_links(&self) -> usize {
        self.links().len()
    }

    /// The chain, which is all the contract keeps.
    pub fn chain(&self) -> Bytes32 {
        self.links()
            .iter()
            .fold([0; 32], |chain, (_, kind, data)| link(&chain, *kind, data))
    }

    /// Records an event; returns its index.
    pub fn push(&mut self, event: Event) -> usize {
        let root = self.root();
        let tx_leaf = event.tx_leaf();
        self.leaves.push(tagged(TAG_LEAF, 0, &[&tx_leaf, &root]));
        self.roots_before.push(root);
        self.tx_leaves.push(tx_leaf);
        self.events.push(event);
        self.leaves.len() - 1
    }

    /// The history as it was after `count` events.
    pub fn prefix(&self, count: usize) -> Self {
        Self {
            events: self.events[..count].to_vec(),
            tx_leaves: self.tx_leaves[..count].to_vec(),
            leaves: self.leaves[..count].to_vec(),
            roots_before: self.roots_before[..count].to_vec(),
        }
    }

    /// The root before event `index`, and where the event is now.
    pub fn event(&self, index: usize) -> (Digest, Path) {
        (self.roots_before[index], merkle(&self.leaves, TREE_DEPTH, index).1)
    }

    /// The event that followed `root`, to show that `root` is of this tree's past.
    pub fn past(&self, root: &Digest) -> Option<(Digest, Path)> {
        let index = self.roots_before.iter().position(|before| before == root)?;
        Some((self.tx_leaves[index], self.event(index).1))
    }
}

/// A note to spend.
#[derive(Debug, Clone)]
pub struct Spent {
    pub secret: Digest,
    pub nullifier: Digest,
    pub value: u64,
    pub salt: Digest,
    /// the event that made it: [`History::event`]
    pub event: (Digest, Path),
    /// the transfer that made it; none for a deposit
    pub made_by: Option<MadeBy>,
}

/// The transfer that made a note.
#[derive(Debug, Clone)]
pub struct MadeBy {
    pub proof: StepProof,
    /// the root and the nullifiers its proof states
    pub root: Digest,
    pub nullifiers: Digest,
    /// what it withdrew, which its proof states too
    pub withdrawn: u64,
    /// the note among its outputs: [`out_path`]
    pub output: Path,
    /// its root in the tree: [`History::past`]
    pub past: (Digest, Path),
}

/// What a chain of steps has spent, with the proof of its last step.
#[derive(Debug, Clone)]
pub struct Spending {
    pub proof: StepProof,
    pub nullifiers: Digest,
    pub sum: u64,
}

/// One step of a transfer: spends `inputs` after `previous`, and, as the last step, makes the
/// outputs and withdraws the amount of `last`.
#[derive(Debug)]
pub struct Step<'a> {
    pub root: Digest,
    pub previous: Option<&'a Spending>,
    pub inputs: &'a [Spent],
    pub last: Option<(&'a [Note], u64)>,
}

/// The amount 4 sums of limbs make, with the carries the guest checks it by.
fn normalize(sums: [u64; N_LIMBS]) -> (Vec<F>, Vec<F>) {
    let (mut amount, mut carries, mut carry) = (vec![], vec![], 0);
    for sum in sums {
        amount.push(F::from_u64((sum + carry) & 0xffff));
        carry = (sum + carry) >> 16;
        carries.push(F::from_u64(carry));
    }
    amount.resize(DIGEST_LEN, F::ZERO);
    (amount, carries)
}

fn add_limbs(sums: &mut [u64; N_LIMBS], value: u64) {
    sums.iter_mut().zip(limbs(value)).for_each(|(sum, limb)| *sum += limb);
}

/// Proves a step. A step the rule refuses (notes that are not in the tree or not the
/// spender's, amounts that do not balance) fails in the guest.
pub fn prove_step(program: &StepProgram, step: &Step<'_>) -> Result<Spending, AggregationError> {
    let mut hints = Hinted::of(STEP_TRANSFER);
    let flags = [
        step.previous.is_some() as usize,
        step.inputs.len(),
        step.last.is_some() as usize,
    ];
    hints.add("zerc20_step", flags.map(F::from_usize).to_vec());
    hints.add("zerc20_root", step.root.to_vec());
    let mut children = vec![];
    let mut sums = [0; N_LIMBS];
    if let Some(previous) = step.previous {
        hints.add("zerc20_previous", [previous.nullifiers, amount(previous.sum)].concat());
        add_limbs(&mut sums, previous.sum);
        children.push(previous.proof.clone());
    }
    for input in step.inputs {
        hints.add("zerc20_input_owner", [input.secret, input.nullifier].concat());
        hints.add("zerc20_input_note", [amount(input.value), input.salt].concat());
        hints.add(
            "zerc20_input_kind",
            vec![F::from_usize(input.made_by.is_some() as usize)],
        );
        if let Some(made_by) = &input.made_by {
            hints.add("zerc20_made_by", [made_by.root, made_by.nullifiers].concat());
            hints.add("zerc20_made_by_withdrawn", amount(made_by.withdrawn).to_vec());
            hints.add("zerc20_out_depth", vec![F::from_usize(made_by.output.siblings.len())]);
            hints.path(&made_by.output);
            hints.add("zerc20_past_event", made_by.past.0.to_vec());
            hints.path(&made_by.past.1);
            children.push(made_by.proof.clone());
        }
        hints.add("zerc20_root_before", input.event.0.to_vec());
        hints.path(&input.event.1);
        add_limbs(&mut sums, input.value);
    }
    let (spent, carries) = normalize(sums);
    hints.add("zerc20_amount", spent);
    hints.add("zerc20_carries", carries);

    let previous = step.previous.map_or(([F::ZERO; DIGEST_LEN], 0), |previous| {
        (previous.nullifiers, previous.sum)
    });
    let nullifiers = chain_nullifiers(previous.0, step.inputs.iter().map(|input| &input.nullifier));
    let sum = step
        .inputs
        .iter()
        .fold(previous.1, |sum, input| sum.wrapping_add(input.value));
    let statement = match step.last {
        None => accumulator_statement(&step.root, &nullifiers, sum),
        Some((outputs, withdrawn)) => {
            hints.add("zerc20_withdrawn", amount(withdrawn).to_vec());
            hints.add("zerc20_n_outputs", vec![F::from_usize(outputs.len())]);
            let mut made = limbs(withdrawn);
            if !outputs.is_empty() {
                hints.add("zerc20_out_depth", vec![F::from_usize(out_depth(outputs.len()))]);
            }
            for output in outputs {
                hints.add("zerc20_output", [output.to, amount(output.value), output.salt].concat());
                add_limbs(&mut made, output.value);
            }
            let (total, carries) = normalize(made);
            hints.add("zerc20_amount", total);
            hints.add("zerc20_carries", carries);
            transfer_statement(&step.root, &nullifiers, &out_root(outputs), withdrawn)
        }
    };
    let proof = hints.prove(program, &children, statement)?;
    Ok(Spending { proof, nullifiers, sum })
}

/// What the proof of the history states: `nullifiers` chains those of a transfer whose last
/// link is to come, and is zero between events.
pub fn history_statement(chain: &Bytes32, root: &Digest, count: usize, nullifiers: &Digest) -> Digest {
    tagged(TAG_HIST, 0, &[&halves(chain), root, &chunk(count), nullifiers])
}

/// The history up to some link, with the proof of it (the root-transition proof).
#[derive(Debug, Clone)]
pub struct ProvedHistory {
    pub proof: StepProof,
    pub links: usize,
    pub chain: Bytes32,
    pub root: Digest,
    /// the number of events
    pub count: usize,
    pub nullifiers: Digest,
}

/// Proves the first `links` links of `history`, after `previous`, a proof of fewer of them.
pub fn prove_history(
    program: &StepProgram,
    history: &History,
    previous: Option<&ProvedHistory>,
    links: usize,
) -> Result<ProvedHistory, AggregationError> {
    let zero = [F::ZERO; DIGEST_LEN];
    let (from, mut chain, mut count, mut nullifiers) = previous.map_or((0, [0; 32], 0, zero), |previous| {
        (previous.links, previous.chain, previous.count, previous.nullifiers)
    });
    let mut hints = Hinted::of(STEP_HISTORY);
    hints.add("zerc20_n_links", vec![F::from_usize(links - from)]);
    if let Some(previous) = previous {
        hints.add(
            "zerc20_history",
            [&halves(&chain)[..], &previous.root, &chunk(count), &nullifiers].concat(),
        );
    }
    for (event, kind, data) in &history.links()[from..links] {
        hints.add("zerc20_link", vec![F::from_usize(*kind)]);
        hints.add("zerc20_bytes", halves(data));
        chain = link(&chain, *kind, data);
        if *kind == LINK_NULLIFIER {
            nullifiers = chain_nullifiers(nullifiers, [&nullifier(data[..].try_into().unwrap())]);
        } else {
            // the place the event takes, in the tree before it
            hints.path(&merkle(&history.leaves[..*event], TREE_DEPTH, *event).1);
            (count, nullifiers) = (count + 1, zero);
        }
    }
    let root = history.prefix(count).root();
    let children: Vec<_> = previous.map(|previous| previous.proof.clone()).into_iter().collect();
    let proof = hints.prove(program, &children, history_statement(&chain, &root, count, &nullifiers))?;
    Ok(ProvedHistory {
        proof,
        links,
        chain,
        root,
        count,
        nullifiers,
    })
}

/// A transfer for the contract to pay, with what its proof states, and which event it is.
#[derive(Debug, Clone)]
pub struct Withdrawal {
    pub proof: StepProof,
    pub root: Digest,
    pub nullifiers: Digest,
    pub out_root: Digest,
    pub withdrawn: u64,
    pub index: usize,
}

/// What an exit hands to the contract so far, with the proof of its last step: the digest of
/// what is folded in, and the item that is not yet (an event's index, and what it withdraws).
#[derive(Debug, Clone)]
pub struct Exit {
    pub proof: StepProof,
    pub digest: Bytes32,
    pub item: Option<(usize, u64)>,
}

/// `digest` (the chain, for nothing yet), then the event `index`, which withdraws this much.
pub fn pay(digest: &Bytes32, index: usize, withdrawn: u64) -> Bytes32 {
    sha256(&[&digest[..], &(index as u64).to_be_bytes(), &withdrawn.to_be_bytes()].concat())
}

/// What the last fold of an exit states, and so what `applicationRoot` the contract wants:
/// 30 bits of each word of the digest.
pub fn packed(digest: &Bytes32) -> Digest {
    std::array::from_fn(|k| F::from_u32(u32::from_be_bytes(digest[4 * k..4 * k + 4].try_into().unwrap()) & 0x3fff_ffff))
}

fn item_chunk(item: Option<(usize, u64)>) -> Digest {
    let Some((index, withdrawn)) = item else {
        return [F::ZERO; DIGEST_LEN];
    };
    let limbs = limbs(withdrawn);
    let numbers = [
        (index >> 16) as u64,
        (index & 0xffff) as u64,
        limbs[3],
        limbs[2],
        limbs[1],
        limbs[0],
        1,
        0,
    ];
    numbers.map(F::from_u64)
}

/// What the proof of an exit states before its last fold.
pub fn exit_statement(chain: &Bytes32, root: &Digest, digest: &Bytes32, item: Option<(usize, u64)>) -> Digest {
    tagged(TAG_EXIT, 0, &[&halves(chain), root, &halves(digest), &item_chunk(item)])
}

/// One step of an exit under `proved`, a proof of some of `history`: first, or after
/// `previous` (folded), reads the transfer of `withdrawal` and leaves it as the item.
pub fn prove_exit(
    program: &StepProgram,
    history: &History,
    proved: &ProvedHistory,
    previous: Option<&Exit>,
    withdrawal: &Withdrawal,
) -> Result<Exit, AggregationError> {
    let tree = history.prefix(proved.count);
    let mut hints = Hinted::of(STEP_EXIT);
    hints.add("zerc20_exit_first", vec![F::from_usize(previous.is_none() as usize)]);
    hints.add(
        "zerc20_exit_before",
        [&halves(&proved.chain)[..], &proved.root].concat(),
    );
    let (first, digest) = match previous {
        None => {
            hints.add("zerc20_exit_count", chunk(proved.count).to_vec());
            (&proved.proof, proved.chain)
        }
        Some(previous) => {
            hints.add("zerc20_exit_digest", halves(&previous.digest));
            (&previous.proof, previous.digest)
        }
    };
    let Withdrawal {
        proof,
        root,
        nullifiers,
        out_root,
        withdrawn,
        index,
    } = withdrawal;
    hints.add(
        "zerc20_exit_transfer",
        [*root, *nullifiers, *out_root, amount(*withdrawn)].concat(),
    );
    let same_root = *root == proved.root;
    hints.add("zerc20_exit_same_root", vec![F::from_usize(same_root as usize)]);
    // what the tree does not have gets a path that leads nowhere, and the guest refuses
    let nowhere = Path {
        index: 0,
        siblings: vec![[F::ZERO; DIGEST_LEN]; TREE_DEPTH],
    };
    if !same_root {
        let (event, path) = tree.past(root).unwrap_or(([F::ZERO; DIGEST_LEN], nowhere.clone()));
        hints.add("zerc20_past_event", event.to_vec());
        hints.path(&path);
    }
    let (root_before, path) = if *index < tree.count() {
        tree.event(*index)
    } else {
        ([F::ZERO; DIGEST_LEN], nowhere)
    };
    hints.add("zerc20_root_before", root_before.to_vec());
    hints.path(&path);
    let item = Some((*index, *withdrawn));
    let statement = exit_statement(&proved.chain, &proved.root, &digest, item);
    let proof = hints.prove(program, &[first.clone(), proof.clone()], statement)?;
    Ok(Exit { proof, digest, item })
}

/// Folds the item of `exit` into its digest. The `last` fold states the digest: its proof is
/// the one to lift for the contract.
pub fn prove_fold(
    program: &StepProgram,
    proved: &ProvedHistory,
    exit: &Exit,
    last: bool,
) -> Result<Exit, AggregationError> {
    let (index, withdrawn) = exit.item.expect("an exit with an item to fold");
    let mut hints = Hinted::of(STEP_FOLD);
    hints.add(
        "zerc20_fold",
        [
            &halves(&proved.chain)[..],
            &proved.root,
            &halves(&exit.digest),
            &item_chunk(exit.item),
        ]
        .concat(),
    );
    hints.add("zerc20_fold_last", vec![F::from_usize(last as usize)]);
    let digest = pay(&exit.digest, index, withdrawn);
    let statement = if last {
        packed(&digest)
    } else {
        exit_statement(&proved.chain, &proved.root, &digest, None)
    };
    let proof = hints.prove(program, std::slice::from_ref(&exit.proof), statement)?;
    Ok(Exit {
        proof,
        digest,
        item: None,
    })
}

/// A chunk that is one number.
fn chunk(number: usize) -> Digest {
    std::array::from_fn(|k| if k == 0 { F::from_usize(number) } else { F::ZERO })
}

/// What the rule of a step reads, by label, in the order it reads.
struct Hinted(BTreeMap<&'static str, Vec<Vec<F>>>);

impl Hinted {
    fn of(kind: usize) -> Self {
        Self(BTreeMap::from([("zerc20_kind", vec![vec![F::from_usize(kind)]])]))
    }

    fn add(&mut self, label: &'static str, buffer: Vec<F>) {
        self.0.entry(label).or_default().push(buffer);
    }

    fn path(&mut self, path: &Path) {
        let sides = (0..path.siblings.len()).map(|level| F::from_usize((path.index >> level) & 1));
        self.add("zerc20_path_sides", sides.collect());
        self.add("zerc20_path_siblings", path.siblings.concat());
    }

    /// Proves the step. One the rule refuses fails in the guest, before any proving.
    fn prove(
        self,
        program: &StepProgram,
        children: &[StepProof],
        statement: Digest,
    ) -> Result<StepProof, AggregationError> {
        let hints: Vec<StepHint> = self.0.into_iter().collect();
        program.prove(children, statement, &hints)
    }
}
