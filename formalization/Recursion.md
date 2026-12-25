# From the terminal Node to execution trees

[Back to the README](README.md) · [Compiled programs](Guest.md) · [Proof guide](ProofGuide.md)

The terminal verifier gives a valid Node execution with two true claims. Each Node execution checks two Lift proofs, each Lift checks a Step proof, and each Step may check further Step proofs. This document describes when every checked proof in the chain corresponds to a valid execution.

All results here are existential: they prove that valid executions exist, not that they can be extracted efficiently.

## Deterministic layer

[`Programs`](LeanVM/Chain/Tree.lean) specifies the program chain (Node, Lift, and both Step programs), their rules, and what an execution observes (`Verified` for a checked proof, `Reads` for a record read, and `Reduced` for a claim reduction). `Programs.Spec` states how a valid execution uses those observations; [`Guest.spec`](Guest/Programs.lean) proves `Spec` for the compiled programs.

[`Programs.Ideal E rank`](LeanVM/Chain/Tree.lean) bundles four closure conditions on a set `E` of executions:

| Field | Requirement for every execution in `E` |
| --- | --- |
| `layer` | If it checks a proof with a true claim, then `E` contains a valid execution of the child program with strictly smaller rank. |
| `reduced` | If it reduces claims to a single true claim, then the original claims are true. |
| `hashStep_inj`, `hashLeaf_inj` | If two executions in `E` read records with the same hash, those records are equal. |

Given such a set, [`chain_sound`](LeanVM/Chain/Tree.lean) proves that the statement of any Node execution in `E` with true claims satisfies both Step rules. The rank drives induction and rules out cycles.

An application needs one set `E` covering all statements it accepts. Separate sets per statement do not suffice, because `Ideal` is not closed under unions.

The definitions below connect the terminal verifier's output to the recursive result:

| Definition | Meaning |
| --- | --- |
| [`NodeEvidence C e st`](LeanVM/Chain/Node.lean) | `e` is a valid Node execution for statement `st` with both claims true. |
| [`NodeWitness`](LeanVM/Chain/Node.lean) | Same, plus `e` matches the claims and public inputs of the submitted proof. |
| [`ExecutionTree N b`](Guest/ExecutionTree.lean) | A Node witness for `b`, both of its Lift executions, and a finite tree of Step executions beneath each Lift, with all claims true. |

## The recursion theorem

[`Results.execution_trees`](Results/Recursion.lean) uses the same terminal game as the terminal theorem, except that the prover is a [`TracedProver`](Guest/Node/Traced.lean) recording every Poseidon call it makes (newest first). For the checked Lift and Step parameters and the six claim-reduction keys of the compiled programs:

```text
Pr[accepted and no ExecutionTree]
  ≤ nodeError(23, 17, 8, Q)
  + Pr[ReaderFault] + Pr[ReductionFault] + Pr[CollisionFault]
  + Pr[accepted and Unlogged]
```

At `Q = 2^40`, `execution_trees_40` replaces the first term with `2^-61`.

The middle three terms are defined in [`FixedLog.lean`](LeanVM/Chain/FixedLog.lean) purely as events on the Poseidon call log:

| Term | Event in the call log |
| --- | --- |
| `ReaderFault` | An accepting run of the Lift or Step verifier with no earlier commitment in the log opening to a valid execution. |
| `ReductionFault` | A claim reduction under one of the six keys that maps a false claim to a true claim. |
| `CollisionFault` | Sponge calls for two distinct records that yield the same hash. |

These three are the named Poseidon assumptions. They are unproved for concrete Poseidon, though Lean proves that under a random permutation their combined probability over `q` calls is at most `logError(q)` (`Protocol.pr_local_fault`, via `Protocol.no_local_fault`, which rules out all three on any log that is good for a random permutation).

`Unlogged` holds when a valid Node execution exists, yet the log omits calls needed to check every such execution (`LoggedCalls`). Because a prover can evaluate Poseidon outside the logged interface, this is an assumption about the prover rather than Poseidon. It also covers mismatches between the in-guest verifier and the standalone verifier: for instance, if a compiled capacity differed from the capacity derived by the verifier, the log would not contain the verifier's run.

Neither bounded depth nor acyclicity is assumed; each child execution comes from a strictly shorter prefix of the call log, which provides the rank. [`LoggedCalls.tree_of_safe`](Guest/ExecutionTree.lean) handles the deterministic step: when none of the three faults occur and all calls are logged, the execution tree exists.

## For an application

[`Results.pr_not_coversAll`](Results/Application.lean) gives the same bound for any chain of programs whose claims refer to bytecode tables, allowing arbitrary functions of the outcome for the root executions and call log (including multiple roots). Its conclusion, `CoversAll C acc`, provides a single `Ideal` execution set containing a valid Node execution with true claims for every accepted statement, which is what an application needs to invoke `chain_sound` across all accepted statements at once.

That set is `Protocol.seenFrom`: the roots plus every execution opened by a commitment in the log. When the roots come from the terminal extractor, any hash collision among the records they read can be recovered from the prover's own output. [`Protocol.ideal_of_safe`](LeanVM/Chain/FixedLog.lean) is the deterministic step, assuming no faults and `CallsLogged` (the general form of `LoggedCalls`).
