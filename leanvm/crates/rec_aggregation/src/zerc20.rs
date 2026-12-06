//! zERC20 transfers as the application of a chain of steps: what `zkdsl_implem/zerc20.py`
//! checks, computed natively, and the witness of a step. That file says what a proof states.
use std::collections::BTreeMap;

use backend::{PrimeCharacteristicRing, poseidon_hash_slice, poseidon16_compress_pair};
use lean_vm::{DIGEST_LEN, F};

use crate::{AggregationError, StepHint, StepProgram, StepProof};

pub type Digest = [F; DIGEST_LEN];

const TAG_TO: usize = 1;
const TAG_NOTE: usize = 2;
const TAG_DEPOSIT: usize = 3;
const TAG_SPEND: usize = 4;
const TAG_LEAF: usize = 5;
const TAG_OUT: usize = 6;
const TAG_ACC: usize = 7;
const TAG_TX: usize = 8;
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

    /// The `tx_leaf` of the deposit that makes this note.
    pub fn deposit(&self) -> Digest {
        tagged(TAG_DEPOSIT, 0, &[&amount(self.value), &self.hash()])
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

/// The tree of what happened on chain. Each leaf holds the root before it.
/// ponytail: recomputed from all leaves at every call; keep the frontier when chains get long.
#[derive(Debug, Clone)]
pub struct History {
    pub depth: usize,
    leaves: Vec<Digest>,
    /// `roots_before[i]` is the root before event `i`
    roots_before: Vec<Digest>,
    events: Vec<Digest>,
}

impl History {
    pub fn new(depth: usize) -> Self {
        Self {
            depth,
            leaves: vec![],
            roots_before: vec![],
            events: vec![],
        }
    }

    pub fn root(&self) -> Digest {
        merkle(&self.leaves, self.depth, 0).0
    }

    /// Records an event (a `tx_leaf`); returns its index.
    pub fn push(&mut self, tx_leaf: Digest) -> usize {
        let root = self.root();
        self.leaves.push(tagged(TAG_LEAF, 0, &[&tx_leaf, &root]));
        self.roots_before.push(root);
        self.events.push(tx_leaf);
        self.leaves.len() - 1
    }

    /// The root before event `index`, and where the event is now.
    pub fn event(&self, index: usize) -> (Digest, Path) {
        (self.roots_before[index], merkle(&self.leaves, self.depth, index).1)
    }

    /// The event that followed `root`, to show that `root` is of this tree's past.
    pub fn past(&self, root: &Digest) -> Option<(Digest, Path)> {
        let index = self.roots_before.iter().position(|before| before == root)?;
        Some((self.events[index], self.event(index).1))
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
    let mut hints: BTreeMap<&'static str, Vec<Vec<F>>> = BTreeMap::new();
    let mut hint = |label, buffer: Vec<F>| hints.entry(label).or_default().push(buffer);
    let path = |hint: &mut dyn FnMut(&'static str, Vec<F>), path: &Path| {
        let sides = (0..path.siblings.len())
            .map(|level| F::from_usize((path.index >> level) & 1))
            .collect();
        hint("zerc20_path_sides", sides);
        hint("zerc20_path_siblings", path.siblings.concat());
    };

    let flags = [
        step.previous.is_some() as usize,
        step.inputs.len(),
        step.last.is_some() as usize,
    ];
    hint("zerc20_step", flags.map(F::from_usize).to_vec());
    hint("zerc20_root", step.root.to_vec());
    let mut children = vec![];
    let mut sums = [0; N_LIMBS];
    if let Some(previous) = step.previous {
        hint("zerc20_previous", [previous.nullifiers, amount(previous.sum)].concat());
        add_limbs(&mut sums, previous.sum);
        children.push(previous.proof.clone());
    }
    for input in step.inputs {
        hint("zerc20_input_owner", [input.secret, input.nullifier].concat());
        hint("zerc20_input_note", [amount(input.value), input.salt].concat());
        hint(
            "zerc20_input_kind",
            vec![F::from_usize(input.made_by.is_some() as usize)],
        );
        if let Some(made_by) = &input.made_by {
            hint("zerc20_made_by", [made_by.root, made_by.nullifiers].concat());
            hint("zerc20_made_by_withdrawn", amount(made_by.withdrawn).to_vec());
            hint("zerc20_out_depth", vec![F::from_usize(made_by.output.siblings.len())]);
            path(&mut hint, &made_by.output);
            hint("zerc20_past_event", made_by.past.0.to_vec());
            path(&mut hint, &made_by.past.1);
            children.push(made_by.proof.clone());
        }
        hint("zerc20_root_before", input.event.0.to_vec());
        path(&mut hint, &input.event.1);
        add_limbs(&mut sums, input.value);
    }
    let (spent, carries) = normalize(sums);
    hint("zerc20_amount", spent);
    hint("zerc20_carries", carries);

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
            hint("zerc20_withdrawn", amount(withdrawn).to_vec());
            hint("zerc20_n_outputs", vec![F::from_usize(outputs.len())]);
            let mut made = limbs(withdrawn);
            if !outputs.is_empty() {
                hint("zerc20_out_depth", vec![F::from_usize(out_depth(outputs.len()))]);
            }
            for output in outputs {
                hint("zerc20_output", [output.to, amount(output.value), output.salt].concat());
                add_limbs(&mut made, output.value);
            }
            let (total, carries) = normalize(made);
            hint("zerc20_amount", total);
            hint("zerc20_carries", carries);
            transfer_statement(&step.root, &nullifiers, &out_root(outputs), withdrawn)
        }
    };
    let hints: Vec<StepHint> = hints.into_iter().collect();
    let proof = program.prove(&children, statement, &hints)?;
    Ok(Spending { proof, nullifiers, sum })
}
