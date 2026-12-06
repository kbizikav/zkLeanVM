//! Proof-carrying data: a program whose masked proofs it reads itself
//! (`zkdsl_implem/pcd_step.py`). Every proof of a chain has one shape, so that a step compiled
//! for that shape reads any of them, and so that the shape tells nothing of what a step did.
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

use crate::binary_recursion::{RECURSIVE_VERIFIER_PREAMBLE_MEMORY_LEN, recursion_hints, require_valid_claim};
use crate::bytecode_claims::{flatten_bytecode_claim, reduce_evaluations_for_bytecode_with_cap};
use crate::compilation::{RecursiveChildShape, RecursiveVerifierOptions, compile_recursive_entry_for_fixed_shape};
use crate::{AggregationError, InnerVerified};

const STEP_INFO_DOMAIN: u32 = 1_346_585_649; // ASCII "PCD1".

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
    pub bytecode_claim: Evaluation<EF>,
    pub proof: ExecutionProof,
}

/// What the guest of one step runs on.
#[derive(Debug)]
pub struct PreparedStep {
    pub statement: [F; DIGEST_LEN],
    pub bytecode_claim: Evaluation<EF>,
    pub public_input: [F; DIGEST_LEN],
    pub witness: ExecutionWitness,
}

impl StepProgram {
    /// `profile` must mask (`zk_piop`). Every step is padded to `shape`; one that does not fit
    /// fails to prove.
    pub fn compile(
        profile: WhirExecutionProfile,
        options: RecursiveVerifierOptions,
        shape: RecursiveChildShape,
        max_children: usize,
    ) -> Self {
        let replacements = [("MAX_CHILDREN_PLACEHOLDER".to_string(), max_children.to_string())];
        let compile = |child: &Bytecode| {
            compile_recursive_entry_for_fixed_shape(
                "pcd_step.py",
                child,
                replacements.clone().into(),
                &profile,
                options,
                &shape,
            )
        };
        // The verifier is compiled for the size of the program whose proofs it reads: its own.
        let mut bytecode = compile(&compile_program(&ProgramSource::Raw("def main():\n    return\n".into())));
        for _ in 0..10 {
            let next = compile(&bytecode);
            let fixed = next.log_size() == bytecode.log_size()
                && next.ending_pc() == bytecode.ending_pc()
                && next.instructions_multilinear()[0] == bytecode.instructions_multilinear()[0];
            bytecode = next;
            if fixed {
                return Self { bytecode, profile, shape, max_children };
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

    /// The statement of a step over `children` with the local values `local`.
    pub fn statement(&self, children: &[StepProof], local: &[F; DIGEST_LEN]) -> [F; DIGEST_LEN] {
        let mut preimage = vec![F::from_usize(children.len())];
        preimage.resize(DIGEST_LEN, F::ZERO);
        preimage.extend(children.iter().flat_map(|child| child.statement));
        preimage.resize((1 + self.max_children) * DIGEST_LEN, F::ZERO);
        preimage.extend(local);
        poseidon_hash_slice(&preimage)
    }

    pub fn prove(&self, children: &[StepProof], local: [F; DIGEST_LEN]) -> Result<StepProof, AggregationError> {
        let PreparedStep { statement, bytecode_claim, public_input, witness } = self.prepare(children, local)?;
        let proof = prove_execution_with_profile(&self.bytecode, &public_input, &witness, &self.profile, false)?;
        let proof = StepProof { statement, bytecode_claim, proof };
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
    pub fn prepare(&self, children: &[StepProof], local: [F; DIGEST_LEN]) -> Result<PreparedStep, AggregationError> {
        if children.len() > self.max_children {
            return Err(AggregationError::LimitExceeded {
                what: "children of a step",
                actual: children.len(),
                max: self.max_children,
            });
        }
        let verified = children.iter().map(|child| self.verify(child)).collect::<Result<Vec<_>, _>>()?;
        // as the guest: per child, the claim it carries, then the claim its proof leaves
        let claims: Vec<_> = children
            .iter()
            .zip(&verified)
            .flat_map(|(child, verified)| [child.bytecode_claim.clone(), verified.bytecode_evaluation.clone()])
            .collect();
        let reduction = (!claims.is_empty()).then(|| {
            let cap = self.profile.fiat_shamir_domain_sep(&self.bytecode);
            reduce_evaluations_for_bytecode_with_cap(&self.bytecode, &claims, cap)
        });
        let bytecode_claim = reduction.as_ref().map_or_else(
            || {
                let zero = MultilinearPoint(vec![EF::ZERO; self.bytecode.cumulated_n_vars()]);
                Evaluation::new(zero, EF::from(self.bytecode.instructions_multilinear()[0]))
            },
            |reduction| reduction.final_claim.clone(),
        );
        let statement = self.statement(children, &local);
        let info = self.info(&statement, &bytecode_claim);
        let public_input = poseidon_hash_slice(&info);

        let code = &self.bytecode;
        let witness = |memory_padding: usize| {
            let mut hints = reduction
                .as_ref()
                .map_or_else(Hints::default, |reduction| recursion_hints(code, &verified, reduction));
            hints.insert(code, "step_info", arena_vec![ArenaVec::from_slice(&info)]);
            hints.insert(code, "memory_padding", arena_vec![arena_vec![F::from_usize(memory_padding)]]);
            hints.insert(code, "n_children", arena_vec![arena_vec![F::from_usize(children.len())]]);
            let child_infos = verified.iter().map(|child| ArenaVec::from_slice(&child.input_data)).collect();
            hints.insert(code, "child_info", child_infos);
            hints.insert(code, "local", arena_vec![ArenaVec::from_slice(&local)]);
            ExecutionWitness {
                preamble_memory_len: RECURSIVE_VERIFIER_PREAMBLE_MEMORY_LEN,
                hints,
                min_table_log_n_rows: ALL_TABLES.into_iter().zip(self.shape.table_log_heights).collect(),
            }
        };
        // Run once to see how much memory the step uses, then pad it to the shape's.
        let used = try_execute_bytecode(code, &public_input, &witness(0), false)
            .map_err(ProverError::Runner)?
            .memory
            .0
            .len();
        let half = 1 << (self.shape.log_memory - 1);
        let memory_padding = if used > half { 0 } else { half - 1 };
        Ok(PreparedStep { statement, bytecode_claim, public_input, witness: witness(memory_padding) })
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
        require_valid_claim(&self.bytecode, &proof.bytecode_claim)?;
        let input_data = self.info(&proof.statement, &proof.bytecode_claim);
        let input_data_hash = poseidon_hash_slice(&input_data);
        let (verification, raw_proof) =
            verify_execution_with_profile(&self.bytecode, &input_data_hash, proof.proof.proof.clone(), &self.profile)?;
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
