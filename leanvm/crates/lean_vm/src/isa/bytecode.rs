//! Bytecode representation and management

use backend::*;

use crate::{DIMENSION, F, FileId, FunctionName, Hint, N_INSTRUCTION_COLUMNS, SourceLocation};

use super::Instruction;
use super::encoder::field_representation;
use std::collections::BTreeMap;
use std::fmt::{Display, Formatter};

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CodeEntry {
    pub hints: Box<[Hint]>, // executed before the instruction
    pub instruction: Instruction,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct BytecodeDebugInfo {
    pub function_locations: BTreeMap<SourceLocation, FunctionName>,
    pub filepaths: BTreeMap<FileId, String>,
    pub source_code: BTreeMap<FileId, String>,
    /// Maps each pc to its source location
    pub pc_to_location: Vec<SourceLocation>,
}

/// `instructions_multilinear`, `hash`, and `ending_pc` must be checked at initialization to match `code`: only
/// `deserialize_hashed` takes a hash as given.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bytecode {
    unpadded_size: usize,
    code: Vec<CodeEntry>,
    hint_name_to_index: BTreeMap<String, usize>,
    instructions_multilinear: Vec<F>,
    starting_frame_memory: usize,
    ending_pc: usize, // always `code.len() - 1`
    hash: [F; DIGEST_ELEMS],
    debug_info: BytecodeDebugInfo,
}

/// As what it is built from: a bytecode that is read computes `instructions_multilinear` and
/// `hash` again, so they match its `code`.
impl serde::Serialize for Bytecode {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let parts = (
            &self.code,
            self.unpadded_size,
            self.starting_frame_memory,
            &self.hint_name_to_index,
            &self.debug_info,
        );
        serde::Serialize::serialize(&parts, serializer)
    }
}

impl<'de> serde::Deserialize<'de> for Bytecode {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Self::of(Self::parts(deserializer)?, None))
    }
}

/// What a bytecode is built from, in the order it is written.
type Parts = (Vec<CodeEntry>, usize, usize, BTreeMap<String, usize>, BytecodeDebugInfo);

impl Bytecode {
    pub fn new(
        code: Vec<CodeEntry>,
        unpadded_size: usize,
        starting_frame_memory: usize,
        hint_name_to_index: BTreeMap<String, usize>,
        debug_info: BytecodeDebugInfo,
    ) -> Self {
        assert!(
            code.len().is_power_of_two(),
            "bytecode must be padded to a power of two"
        );
        assert!(unpadded_size <= code.len());
        assert_eq!(debug_info.pc_to_location.len(), code.len());
        let parts = (
            code,
            unpadded_size,
            starting_frame_memory,
            hint_name_to_index,
            debug_info,
        );
        Self::of(parts, None)
    }

    /// A bytecode read as `Deserialize` reads one, with `hash` taken for the hash of its code
    /// and not computed: hashing is nearly all of the time that reading a bytecode takes. For
    /// whoever holds the hash from where it holds the bytecode, and trusts the two alike: the
    /// hash is what binds a proof to its program, so one that is not the code's has this
    /// bytecode prove and check for another program than its code.
    pub fn deserialize_hashed<'de, D: serde::Deserializer<'de>>(
        deserializer: D,
        hash: [F; DIGEST_ELEMS],
    ) -> Result<Self, D::Error> {
        Ok(Self::of(Self::parts(deserializer)?, Some(hash)))
    }

    /// The parts that a bytecode was written as, if they are a bytecode's: what `new` asserts.
    fn parts<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<Parts, D::Error> {
        let parts: Parts = serde::Deserialize::deserialize(deserializer)?;
        let (code, unpadded_size, _, _, debug_info) = &parts;
        if !code.len().is_power_of_two() || *unpadded_size > code.len() || debug_info.pc_to_location.len() != code.len()
        {
            return Err(serde::de::Error::custom("not a bytecode"));
        }
        Ok(parts)
    }

    /// The bytecode of `parts`, which are a bytecode's, with what follows from its code: the
    /// hash is `hash`, or computed where none is given.
    fn of(parts: Parts, hash: Option<[F; DIGEST_ELEMS]>) -> Self {
        let (code, unpadded_size, starting_frame_memory, hint_name_to_index, debug_info) = parts;
        let encoded: Vec<[F; N_INSTRUCTION_COLUMNS]> =
            parallel::par_map_collect(code.len(), |i| field_representation(&code[i].instruction));
        let row_width = N_INSTRUCTION_COLUMNS.next_power_of_two();
        let mut instructions_multilinear = F::zero_vec(code.len() * row_width);
        for (row, fields) in instructions_multilinear.chunks_exact_mut(row_width).zip(&encoded) {
            row[..N_INSTRUCTION_COLUMNS].copy_from_slice(fields);
        }
        let hash = hash.unwrap_or_else(|| poseidon_hash_slice(&instructions_multilinear));
        let ending_pc = code.len() - 1;

        Self {
            unpadded_size,
            code,
            hint_name_to_index,
            instructions_multilinear,
            starting_frame_memory,
            ending_pc,
            hash,
            debug_info,
        }
    }

    /// Number of instructions before padding to a power of two.
    #[inline]
    pub fn unpadded_size(&self) -> usize {
        self.unpadded_size
    }

    #[inline]
    pub fn code(&self) -> &[CodeEntry] {
        &self.code
    }

    #[inline]
    pub fn instructions_multilinear(&self) -> &[F] {
        &self.instructions_multilinear
    }

    #[inline]
    pub fn starting_frame_memory(&self) -> usize {
        self.starting_frame_memory
    }

    #[inline]
    pub fn ending_pc(&self) -> usize {
        self.ending_pc
    }

    /// Poseidon (sponge) hash of `instructions_multilinear`; binds the Fiat-Shamir transcript to the program.
    #[inline]
    pub fn hash(&self) -> &[F; DIGEST_ELEMS] {
        &self.hash
    }

    #[inline]
    pub fn n_hint_slots(&self) -> usize {
        self.hint_name_to_index.len()
    }

    pub fn has_hint(&self, name: &str) -> bool {
        self.hint_name_to_index.contains_key(name)
    }

    #[inline]
    pub fn debug_info(&self) -> &BytecodeDebugInfo {
        &self.debug_info
    }

    #[inline]
    pub fn size(&self) -> usize {
        self.code.len()
    }

    pub fn padded_size(&self) -> usize {
        self.size().next_power_of_two()
    }

    pub fn log_size(&self) -> usize {
        log2_ceil_usize(self.size())
    }

    pub fn hint_slot(&self, name: &str) -> usize {
        *self
            .hint_name_to_index
            .get(name)
            .unwrap_or_else(|| panic!("hint '{name}' is not declared by the program"))
    }

    pub fn cumulated_n_vars(&self) -> usize {
        self.log_size() + log2_ceil_usize(N_INSTRUCTION_COLUMNS)
    }

    pub fn bytecode_claim_size(&self) -> usize {
        (self.cumulated_n_vars() + 1) * DIMENSION
    }
}

impl Display for Bytecode {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        for (pc, entry) in self.code.iter().enumerate() {
            for hint in entry.hints.iter() {
                if !matches!(hint, Hint::LocationReport { .. }) {
                    writeln!(f, "hint: {hint}")?;
                }
            }
            writeln!(f, "{pc:>4}: {}", entry.instruction)?;
        }
        Ok(())
    }
}
