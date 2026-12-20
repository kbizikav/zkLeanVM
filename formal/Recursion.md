# From the terminal Node to execution trees

[Back to the README](README.md) · [Compiled programs](Guest.md) · [Proof guide](ProofGuide.md)

The terminal verifier gives us a valid Node execution with two true claims. Each Node
execution checks two Lift proofs, and each Lift checks a Step proof, which may check more Step
proofs, and so on. We would like to know that behind every proof checked along the way there is
a valid execution. This page explains when that is true.

The results here show that the executions exist. They do not give an efficient way to find
them.

## The part without probabilities

[`Programs`](ZkLeanVM/Chain/Tree.lean) describes the chain of programs: the Node, the Lift and
the two Step programs, their rules, and what an execution reads (`Verified` for a checked
proof, `Reads` for a record, `Reduced` for a claim reduction). `Programs.Spec` says what a
valid execution of each program does with what it reads. [`ZkGuest.spec`](ZkGuest/Programs.lean)
proves `Spec` for the compiled programs.

[`Programs.Ideal E rank`](ZkLeanVM/Chain/Tree.lean) collects four assumptions about a set `E`
of executions:

| Field | What it requires for every execution in `E` |
| --- | --- |
| `layer` | If it checked a proof whose claim is true, then `E` contains a valid execution of the child program with a smaller rank. |
| `reduced` | If it reduced some claims to one claim and that claim is true, then the original claims are true. |
| `hashStep_inj`, `hashLeaf_inj` | If two executions in `E` read records with the same hash, the records are equal. |

Given such a set, [`chain_sound`](ZkLeanVM/Chain/Tree.lean) shows that the statement of any
Node execution in `E` with true claims satisfies both Step rules. The rank makes the induction
work and rules out cycles.

An application needs a single set `E` that works for every statement it has accepted. Having a
separate set for each statement is not enough, because the union of two such sets need not
satisfy `Ideal`.

These definitions describe what the terminal verifier gives and what the recursion produces:

| Definition | Meaning |
| --- | --- |
| [`NodeEvidence C e st`](ZkLeanVM/Chain/Node.lean) | `e` is a valid Node execution for statement `st`, and both of its claims are true. |
| [`NodeWitness`](ZkLeanVM/Chain/Node.lean) | The same, and `e` has the claims and public inputs of the submitted proof. |
| [`ExecutionTree N b`](ZkGuest/ExecutionTree.lean) | A Node witness for `b`, both of its Lift executions, and a finite tree of Step executions below each Lift, with every claim true. |

## The recursion theorem

[`Results.execution_trees`](Results/Recursion.lean) is about the same terminal game as the
terminal theorem. The prover is a [`TracedProver`](ZkGuest/Node/Traced.lean), which keeps a
list of every call it makes to Poseidon, newest first. For the Lift and Step parameters and
the six claim-reduction keys of the compiled programs, the theorem says:

```text
Pr[accepted and no ExecutionTree]
  ≤ nodeError(23, 17, 8, Q)
  + Pr[ReaderFault] + Pr[ReductionFault] + Pr[CollisionFault]
  + Pr[accepted and Unlogged]
```

At `Q = 2^40`, `execution_trees_40` replaces the first term with `2^-61`.

The next three terms are defined in [`FixedLog.lean`](ZkLeanVM/Chain/FixedLog.lean). Each one
is an event about the list of calls alone:

| Term | The list of calls contains |
| --- | --- |
| `ReaderFault` | An accepting run of the Lift or Step verifier, while no commitment made earlier in the list opens to a valid execution. |
| `ReductionFault` | A claim reduction, under one of the six keys, from a false claim to a true claim. |
| `CollisionFault` | Sponge calls for two different records that end in the same hash. |

These three are the named assumptions about Poseidon. Lean does not prove that they are
unlikely for the real Poseidon. It does prove that if Poseidon were a random permutation, the
three together would have probability at most `logError(q)` for `q` calls
(`Protocol.pr_local_fault`). The proof goes through `Protocol.no_local_fault`, which shows
that none of the three can happen on a log that is good for a random permutation.

`Unlogged` means that a valid Node execution exists, but for each one the list is missing some
of the calls needed to check it (`LoggedCalls`). A prover can compute Poseidon without
recording the call, so this term is an assumption about the prover, not about Poseidon. It
also covers the case where the verifier code inside the guest does not make the same calls as
the standalone verifier. For example, if a capacity compiled into a program differed from the
one the verifier derives, the list would not contain the verifier's run.

The theorem assumes nothing about the depth of the trees and does not assume they are acyclic.
Each child is found in a strictly shorter part of the list, and this ranks the executions.
[`LoggedCalls.tree_of_safe`](ZkGuest/ExecutionTree.lean) is the step without probabilities:
with none of the three faults and all calls logged, the tree exists.

## For an application

[`Results.pr_not_coversAll`](Results/Application.lean) gives the same bound for any chain of
programs whose claims are read as statements about bytecode tables. The starting executions
(the roots) and the list of calls can be any functions of the outcome, and there can be many
roots. The conclusion, `CoversAll C acc`, is a single set of executions that satisfies `Ideal`
and contains a Node execution with true claims for every accepted statement. This is what an
application needs in order to use `chain_sound` for all of its statements at once.

The set is `Protocol.seenFrom`: the roots, plus every execution that a commitment in the list
opens to. If the roots are the executions found by the terminal extractor, then any hash
collision among the records they read can be found from the prover's own output.
[`Protocol.ideal_of_safe`](ZkLeanVM/Chain/FixedLog.lean) is the step without probabilities. It
needs no fault and `CallsLogged`, which is the general form of `LoggedCalls`.
