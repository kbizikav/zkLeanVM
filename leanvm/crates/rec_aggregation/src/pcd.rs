//! Proof-carrying data: a program whose masked proofs it reads itself
//! (`zkdsl_implem/pcd_step.py`). Every proof of a chain has one shape, so that a step compiled
//! for that shape reads any of them, and so that the shape tells nothing of what a step did.
use std::collections::BTreeMap;

use backend::{
    ArenaVec, Evaluation, MultilinearPoint, PrimeCharacteristicRing, ProofError, arena_vec, poseidon_hash_slice,
};
use lean_compiler::{ProgramSource, compile_program};
use lean_prover::{
    ProverError, WhirExecutionProfile,
    prove_execution::{ExecutionProof, prove_execution_with_profile},
    verify_execution::verify_execution_with_profile,
};
use lean_vm::{ALL_TABLES, Bytecode, DIGEST_LEN, EF, ExecutionWitness, F, Hints, try_execute_bytecode};
use rand::RngExt;

use crate::binary_recursion::{
    LiftedExecutionInfo, LiftedExecutionProof, RECURSIVE_VERIFIER_PREAMBLE_MEMORY_LEN, lifted_info_data,
    recursion_hints, require_valid_claim,
};
use crate::bytecode_claims::{
    PCD_REDUCTION_DOMAIN, ReductionNonce, compute_bytecode_value_at_for, flatten_bytecode_claim,
    reduce_bytecode_claims, reduce_evaluations_for_bytecode_with_cap,
};
use crate::compilation::{
    RecursiveChildShape, RecursiveVerifierOptions, compile_recursive_entry_for_fixed_shape,
    compile_recursive_entry_for_fixed_shape_with_modules,
};
use crate::{AggregationError, InnerVerified};

const STEP_INFO_DOMAIN: u32 = 1_346_585_649; // ASCII "PCD1".
const REDUCTION_NONCE: &str = "pcd_reduction_nonce";
const REDUCTION_DOMAIN_KEY: &str = "PCD_REDUCTION_DOMAIN_PLACEHOLDER";

/// The step program of one profile and one proof shape.
#[derive(Debug)]
pub struct StepProgram {
    pub bytecode: Bytecode,
    pub profile: WhirExecutionProfile,
    pub shape: RecursiveChildShape,
    pub max_children: usize,
}

#[derive(Debug, Clone)]
pub struct StepProof {
    pub statement: [F; DIGEST_LEN],
    /// What the proofs below this one claim of the program's bytecode, reduced to one claim.
    /// A fresh private nonce randomizes each reduction. A leaf uses a random point directly.
    pub bytecode_claim: Evaluation<EF>,
    pub proof: ExecutionProof,
}

/// The buffers an application's rule reads under one label, in order.
pub type StepHint = (&'static str, Vec<Vec<F>>);

/// What the guest of one step runs on.
#[derive(Debug)]
pub struct PreparedStep {
    pub statement: [F; DIGEST_LEN],
    pub bytecode_claim: Evaluation<EF>,
    pub public_input: [F; DIGEST_LEN],
    pub witness: ExecutionWitness,
}

impl StepProgram {
    /// `profile` must mask the execution and the openings. A step that does not fit `shape`
    /// fails to prove. `application` is the module with the rule of a step (see pcd_step.py):
    /// one of `zkdsl_implem`, or, with `source`, a module of the caller's, which may import
    /// those. `constants` are the placeholders it has. One of the step's own,
    /// `BYTECODE_PAD_PLACEHOLDER`, adds that many instructions that never run: the statement node
    /// takes two step programs of the size of the lift, 2^17 instructions each.
    pub fn compile(
        profile: WhirExecutionProfile,
        options: RecursiveVerifierOptions,
        shape: RecursiveChildShape,
        max_children: usize,
        application: &str,
        source: Option<&str>,
        constants: &[(&str, usize)],
    ) -> Self {
        let modules: Vec<_> = source.map(|source| (application, source)).into_iter().collect();
        Self::compile_modules(profile, options, shape, max_children, application, &modules, constants)
    }

    /// `compile` for a rule of several modules of the caller's, each a name and its source:
    /// `application` is the one with `step_statement`, and it and the others import one another
    /// by name, as they do those of `zkdsl_implem`. A module of a name that `zkdsl_implem` has
    /// takes its place.
    pub fn compile_modules(
        profile: WhirExecutionProfile,
        options: RecursiveVerifierOptions,
        shape: RecursiveChildShape,
        max_children: usize,
        application: &str,
        modules: &[(&str, &str)],
        constants: &[(&str, usize)],
    ) -> Self {
        assert!(profile.zk, "PCD steps require a ZK profile");
        let mut replacements: BTreeMap<String, String> = constants
            .iter()
            .map(|(name, value)| (name.to_string(), value.to_string()))
            .collect();
        replacements
            .entry("BYTECODE_PAD_PLACEHOLDER".to_string())
            .or_insert("0".to_string());
        replacements.insert("MAX_CHILDREN_PLACEHOLDER".to_string(), max_children.to_string());
        replacements.insert(REDUCTION_DOMAIN_KEY.to_string(), PCD_REDUCTION_DOMAIN.to_string());
        replacements.insert(
            "STEP_APPLICATION_PLACEHOLDER".to_string(),
            format!("from {application} import *"),
        );
        let modules: BTreeMap<String, String> = modules
            .iter()
            .map(|(name, source)| (format!("{name}.py"), source.to_string()))
            .collect();
        let compile = |child: &Bytecode| {
            compile_recursive_entry_for_fixed_shape_with_modules(
                "pcd_step.py",
                child,
                replacements.clone(),
                &profile,
                options,
                &shape,
                modules.clone(),
            )
        };
        // The verifier is compiled for the size of the program whose proofs it reads: its own.
        let mut bytecode = compile(&compile_program(&ProgramSource::Raw(
            "def main():\n    return\n".into(),
        )));
        for _ in 0..10 {
            let next = compile(&bytecode);
            let fixed = next.log_size() == bytecode.log_size()
                && next.ending_pc() == bytecode.ending_pc()
                && next.instructions_multilinear()[0] == bytecode.instructions_multilinear()[0];
            bytecode = next;
            if fixed {
                return Self {
                    bytecode,
                    profile,
                    shape,
                    max_children,
                };
            }
        }
        panic!("the step program's size did not settle");
    }

    fn info(&self, statement: &[F; DIGEST_LEN], bytecode_claim: &Evaluation<EF>) -> Vec<F> {
        let mut info = vec![F::from_u32(STEP_INFO_DOMAIN)];
        info.resize(DIGEST_LEN, F::ZERO);
        info.extend(flatten_bytecode_claim(bytecode_claim));
        info.resize(info.len().next_multiple_of(DIGEST_LEN), F::ZERO);
        info.extend(self.profile.fiat_shamir_domain_sep(&self.bytecode));
        info.extend(statement);
        info
    }

    /// `statement` is what the application's rule computes for this step, and `hints` what it
    /// reads, by label, in the order it reads them.
    pub fn prove(
        &self,
        children: &[StepProof],
        statement: [F; DIGEST_LEN],
        hints: &[StepHint],
    ) -> Result<StepProof, AggregationError> {
        let PreparedStep {
            statement,
            bytecode_claim,
            public_input,
            witness,
        } = self.prepare(children, statement, hints)?;
        let proof = prove_execution_with_profile(&self.bytecode, &public_input, &witness, &self.profile, false)?;
        let proof = StepProof {
            statement,
            bytecode_claim,
            proof,
        };
        // A step that outgrew the shape has a proof, but no step could read it.
        let (_, shape) = self.check(&proof)?;
        let sizes = |shape: &RecursiveChildShape| [vec![shape.log_memory], shape.table_log_heights.to_vec()].concat();
        for (actual, max) in sizes(&shape).into_iter().zip(sizes(&self.shape)) {
            if actual != max {
                let what = "log size of a step's memory or table (in the order of the shape)";
                return Err(AggregationError::LimitExceeded { what, actual, max });
            }
        }
        Ok(proof)
    }

    /// The guest's public input and witness for a step over children that verify natively.
    /// Prepare afresh for each published proof. Reusing a prepared witness repeats its claim.
    pub fn prepare(
        &self,
        children: &[StepProof],
        statement: [F; DIGEST_LEN],
        application_hints: &[StepHint],
    ) -> Result<PreparedStep, AggregationError> {
        if !self.profile.zk {
            return Err(ProverError::InvalidWhirProfile("PCD steps require masked execution and openings").into());
        }
        if !self.bytecode.has_hint(REDUCTION_NONCE) {
            return Err(ProverError::Runner(lean_vm::RunnerError::InvalidHintArguments(
                "recompile the PCD step for private claim reduction".into(),
            ))
            .into());
        }
        if children.len() > self.max_children {
            return Err(AggregationError::LimitExceeded {
                what: "children of a step",
                actual: children.len(),
                max: self.max_children,
            });
        }
        let verified = children
            .iter()
            .map(|child| self.verify(child))
            .collect::<Result<Vec<_>, _>>()?;
        // as the guest: per child, the claim it carries, then the claim its proof leaves
        let claims: Vec<_> = children
            .iter()
            .zip(&verified)
            .flat_map(|(child, verified)| [child.bytecode_claim.clone(), verified.bytecode_evaluation.clone()])
            .collect();
        let reduction = (!claims.is_empty()).then(|| {
            // A public seed would let anyone with the child proofs predict the parent's claim.
            // The sizing run and the padded run must use the same private nonce.
            let nonce: ReductionNonce = rand::rng().random();
            let cap = self.profile.fiat_shamir_domain_sep(&self.bytecode);
            (
                reduce_bytecode_claims(&self.bytecode, &claims, cap, Some(&nonce)),
                nonce,
            )
        });
        let bytecode_claim = reduction.as_ref().map_or_else(
            || {
                // No proof below, so no claim to pass on. A fixed one would tell a first step
                // from the others: the step carries a true claim at a point of its own, as
                // uniform as the point a reduction ends at.
                let mut rng = rand::rng();
                let point = MultilinearPoint((0..self.bytecode.cumulated_n_vars()).map(|_| rng.random()).collect());
                let value = compute_bytecode_value_at_for(&self.bytecode, &point);
                Evaluation::new(point, value)
            },
            |(reduction, _)| reduction.final_claim.clone(),
        );
        let info = self.info(&statement, &bytecode_claim);
        let public_input = poseidon_hash_slice(&info);

        let code = &self.bytecode;
        let witness = |memory_padding: usize| {
            let mut hints = reduction.as_ref().map_or_else(Hints::default, |(reduction, _)| {
                recursion_hints(code, &verified, reduction)
            });
            hints.insert(code, "step_info", arena_vec![ArenaVec::from_slice(&info)]);
            hints.insert(
                code,
                "memory_padding",
                arena_vec![arena_vec![F::from_usize(memory_padding)]],
            );
            hints.insert(
                code,
                "n_children",
                arena_vec![arena_vec![F::from_usize(children.len())]],
            );
            let child_infos = verified
                .iter()
                .map(|child| ArenaVec::from_slice(&child.input_data))
                .collect();
            hints.insert(code, "child_info", child_infos);
            for (label, buffers) in application_hints {
                hints.insert(
                    code,
                    label,
                    buffers.iter().map(|buffer| ArenaVec::from_slice(buffer)).collect(),
                );
            }
            if let Some((_, nonce)) = &reduction {
                hints.insert(code, REDUCTION_NONCE, arena_vec![ArenaVec::from_slice(nonce)]);
            }
            ExecutionWitness {
                preamble_memory_len: RECURSIVE_VERIFIER_PREAMBLE_MEMORY_LEN,
                hints,
                min_table_log_n_rows: ALL_TABLES.into_iter().zip(self.shape.table_log_heights).collect(),
            }
        };
        // Run once to see how much memory the step uses, then pad it to the shape's: past half
        // of it, and no further, since the prover adds cells of its own before it rounds up.
        let used = try_execute_bytecode(code, &public_input, &witness(0), false)
            .map_err(ProverError::Runner)?
            .memory
            .0
            .len();
        let half = 1usize << (self.shape.log_memory - 1);
        let memory_padding = (half + 1).saturating_sub(used);
        Ok(PreparedStep {
            statement,
            bytecode_claim,
            public_input,
            witness: witness(memory_padding),
        })
    }

    /// The program that lifts the last proof of a chain for the terminal node
    /// (`zkdsl_implem/lift_step.py`). It is the lift of every step program of this one's size,
    /// shape and profile: it reads a step under the capacity its input has, and the terminal
    /// node compares that capacity with the program's.
    pub fn compile_lift(&self, options: RecursiveVerifierOptions) -> Bytecode {
        compile_recursive_entry_for_fixed_shape(
            "lift_step.py",
            &self.bytecode,
            BTreeMap::from([(REDUCTION_DOMAIN_KEY.to_string(), "1".to_string())]),
            &self.profile,
            options,
            &self.shape,
        )
    }

    /// Whether `other`'s chains are lifted by this program's lift: the lift is compiled for
    /// these and for nothing else of a step program.
    pub fn shares_lift_with(&self, other: &Self) -> bool {
        let (code, others) = (&self.bytecode, &other.bytecode);
        code.log_size() == others.log_size()
            && code.instructions_multilinear()[0] == others.instructions_multilinear()[0]
            && self.shape == other.shape
            && self.profile == other.profile
    }

    /// Lifts the last proof of a chain: the result is what the terminal node reads, with the
    /// proof's statement as its application digest. Whoever checks the terminal node's claims
    /// of the programs has checked the chain's claim of this one.
    /// ponytail: the lift is not padded to one shape, so its shape could differ between proofs,
    /// and the terminal node's program with it; pad it as a step is when that shows.
    pub fn lift(
        &self,
        lift_code: &Bytecode,
        proof: &StepProof,
        lift_profile: &WhirExecutionProfile,
    ) -> Result<LiftedExecutionProof, AggregationError> {
        let verified = self.verify(proof)?;
        // as the guest: the claim the proof carries, then the claim it leaves
        let claims = [proof.bytecode_claim.clone(), verified.bytecode_evaluation.clone()];
        let cap = self.profile.fiat_shamir_domain_sep(&self.bytecode);
        let reduction = reduce_evaluations_for_bytecode_with_cap(&self.bytecode, &claims, cap);
        let info = LiftedExecutionInfo {
            application_digest: proof.statement,
            child_bytecode_claim: reduction.final_claim.clone(),
        };
        let info_data = lifted_info_data(&self.bytecode, &info, Some(&self.profile))?;
        let public_input = poseidon_hash_slice(&info_data);
        let step_info = ArenaVec::from_slice(&verified.input_data);
        let mut hints = recursion_hints(lift_code, std::slice::from_ref(&verified), &reduction);
        hints.insert(lift_code, "leaf_info", arena_vec![ArenaVec::from_slice(&info_data)]);
        hints.insert(lift_code, "child_info", arena_vec![step_info]);
        let witness = ExecutionWitness {
            preamble_memory_len: RECURSIVE_VERIFIER_PREAMBLE_MEMORY_LEN,
            hints,
            min_table_log_n_rows: BTreeMap::new(),
        };
        let proof = prove_execution_with_profile(lift_code, &public_input, &witness, lift_profile, false)?;
        Ok(LiftedExecutionProof { info, proof })
    }

    /// What whoever receives a proof checks: the proof, that it is of this program under this
    /// profile and of the chain's shape, and that the claim it carries is true of the program.
    pub fn verify(&self, proof: &StepProof) -> Result<InnerVerified, ProofError> {
        let (verified, shape) = self.check(proof)?;
        if shape != self.shape {
            return Err(ProofError::InvalidProof);
        }
        Ok(verified)
    }

    fn check(&self, proof: &StepProof) -> Result<(InnerVerified, RecursiveChildShape), ProofError> {
        if !self.profile.zk {
            return Err(ProofError::InvalidProof);
        }
        require_valid_claim(&self.bytecode, &proof.bytecode_claim)?;
        let input_data = self.info(&proof.statement, &proof.bytecode_claim);
        let input_data_hash = poseidon_hash_slice(&input_data);
        let (verification, raw_proof) = verify_execution_with_profile(
            &self.bytecode,
            &input_data_hash,
            proof.proof.proof.clone(),
            &self.profile,
        )?;
        let shape = RecursiveChildShape::from_verified_raw_proof(&raw_proof)?;
        let verified = InnerVerified {
            input_data,
            input_data_hash,
            bytecode_evaluation: verification.bytecode_evaluation,
            raw_proof,
            sorted_table_perm: verification.sorted_table_perm,
            zk_pad_weights: verification.zk_pad_weights,
        };
        Ok((verified, shape))
    }
}
