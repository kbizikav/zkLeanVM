module

public import ZkStatement.Vm
public import ZkStatement.Poseidon
public import ZkLeanVM.Field

@[expose] public section

/-!
# A chain of proofs, down from the terminal node

The proofs of a chain (`rec_aggregation/src/pcd.rs`): a *step* program reads proofs of itself
and states what its application's rule gives of what they state; the *lift* reads the last step
of a chain; the *terminal node* reads the lifts of two chains, of two step programs, that state
the same, and states it. The node's proof is the one the terminal verifier reads.

A program that reads a proof does not check the claim the proof leaves of the program it is of:
it reduces the claims it meets to one and passes it on, and whoever checks the node's proof
checks the two claims the node has, of the lift and of the two step programs as one. Nor does a
step know its own Fiat–Shamir capacity: it reads its children under the one its input has, and
the node compares the capacity each lift read its chain under with the step program's.

Here: if the node has a valid execution whose two claims are true, then what it states is
derived, for each of the two step programs, by a finite tree of steps of its rule
(`chain_sound`).

Two kinds of hypotheses, apart:

* `Programs.Spec`, what the programs do, to be proved of their bytecode: what a valid execution of
  each of the three, in which the functions its `main` calls return (`Calls`), says of the
  proofs it read (`Verified`) and of the claims it reduced (`Reduced`).
* `Programs.Ideal`, what is assumed and not proved, of a set of executions `E`: a proof read by
  one of them, of a program whose claim is true, is of a valid execution of that program, in `E`
  and of lower rank; in each the functions a `main` calls return (**the layers compose**: the knowledge soundness of the verifier a program
  runs, applied through the layers, the rank making the tree finite); a reduction one of them
  made passes on a wrong claim if one it met was wrong (`Chain/Claims.lean` gives it outside
  bad challenges, the program's transcript apart); the infos they hash into public inputs do
  not collide. They hold of what an adversary can make only with high probability, and not of
  every valid execution: `E` is for the executions an extractor finds, and each hypothesis is
  of them and of the chain's programs only, so that it is not one that no `E` meets (a hash
  has collisions; a claim wrong of one table is true of another).
-/

namespace ZkLeanVM.Chain

open ZkStatement

/-- What a step, or its lift, hashes into its public input: the claim it passes on, the
capacity, and what it states. -/
structure StepInfo (Claim : Type) where
  claim : Claim
  cap : List F
  statement : List F

/-- **Derived by steps**: a step states `s` of what its children state, by the rule, and each
of the at most `maxChildren` children is derived so. -/
inductive Derivable (rule : List (List F) → List F → Prop) (maxChildren : ℕ) : List F → Prop
  | step {children : List (List F)} {s : List F} : children.length ≤ maxChildren →
      (∀ c ∈ children, Derivable rule maxChildren c) → rule children s →
      Derivable rule maxChildren s

/-- The programs of a chain, and what the hypotheses are stated with. -/
structure Programs (Claim : Type) where
  /-- The terminal node, the lift, and the two step programs as one. -/
  node : Program
  lift : Program
  pair : Program
  step : Fin 2 → Program
  /-- A step program's rule: what a step states, of what its children state. -/
  rule : Fin 2 → List (List F) → List F → Prop
  maxChildren : Fin 2 → ℕ
  /-- The Fiat–Shamir capacity a program's proofs are read under. -/
  capOf : Program → List F
  /-- A claim of a program's bytecode is true. -/
  TrueOf : Program → Claim → Prop
  /-- A claim of a step program, as one of the two as one. -/
  half : Fin 2 → Claim → Claim
  hashStep : StepInfo Claim → List F
  hashLeaf : StepInfo Claim → List F
  /-- The execution read a proof under a capacity, of a public input, that left a claim. -/
  Verified : Execution → List F → List F → Claim → Prop
  /-- The execution reduced claims to one. -/
  Reduced : Execution → List Claim → Claim → Prop
  /-- The two claims a node's execution has: of the lift, and of the two step programs. -/
  nodeLift : Execution → Claim
  nodePair : Execution → Claim
  /-- An info the execution hashes. -/
  Reads : Execution → StepInfo Claim → Prop
  /-- The functions the program's `main` calls return to it, in the execution. -/
  Calls : Program → Execution → Prop

variable {Claim : Type}

/-- **What the programs do.** -/
structure Programs.Spec (C : Programs Claim) : Prop where
  /-- A step: its children are read under its own capacity, it states what the rule gives of
  what they state, and with a child it passes on the reduction of, for each child, the claim
  the child passes on and the claim its proof leaves. -/
  step : ∀ i e x, Execution.Valid Poseidon.permute (C.step i) x e → C.Calls (C.step i) e →
    ∃ (info : StepInfo Claim) (children : List (StepInfo Claim × Claim)),
      C.hashStep info = x ∧ C.Reads e info ∧ children.length ≤ C.maxChildren i
      ∧ (∀ c ∈ children, c.1.cap = info.cap ∧ C.Reads e c.1
        ∧ C.Verified e info.cap (C.hashStep c.1) c.2)
      ∧ C.rule i (children.map (·.1.statement)) info.statement
      ∧ (children ≠ [] → C.Reduced e (children.flatMap fun c => [c.1.claim, c.2]) info.claim)
  /-- The lift: it reads a step under its own capacity, states what the step states, and passes
  on the reduction of the step's two claims. -/
  lift : ∀ e x, Execution.Valid Poseidon.permute C.lift x e → C.Calls C.lift e →
    ∃ (leaf step : StepInfo Claim) (c : Claim), C.hashLeaf leaf = x ∧ C.Reads e leaf
      ∧ C.Reads e step ∧ step.cap = leaf.cap
      ∧ step.statement = leaf.statement ∧ C.Verified e leaf.cap (C.hashStep step) c
      ∧ C.Reduced e [step.claim, c] leaf.claim
  /-- The node: it reads two lifts under the lift's capacity, the `i`-th of a chain read under
  the `i`-th step program's, both stating what it states; its claims are the reductions of the
  claims the lifts' proofs leave, and of the claims the lifts pass on as claims of the two
  step programs as one. -/
  node : ∀ e st, Execution.Valid Poseidon.permute C.node st e → C.Calls C.node e →
    ∃ (l : Fin 2 → StepInfo Claim) (c : Fin 2 → Claim),
      (∀ i, (l i).cap = C.capOf (C.step i) ∧ (l i).statement = st ∧ C.Reads e (l i)
        ∧ C.Verified e (C.capOf C.lift) (C.hashLeaf (l i)) (c i))
      ∧ C.Reduced e [c 0, c 1] (C.nodeLift e)
      ∧ C.Reduced e [C.half 0 (l 0).claim, C.half 1 (l 1).claim] (C.nodePair e)
  /-- A true claim of the two step programs as one is, at a half, a true claim of that one. -/
  half : ∀ i c, C.TrueOf C.pair (C.half i c) → C.TrueOf (C.step i) c

/-- **What is assumed** of the executions `E`. -/
structure Programs.Ideal (C : Programs Claim) (E : Execution → Prop) (rank : Execution → ℕ) : Prop where
  /-- The layers compose: a proof read under the capacity of the lift or of a step program, that
  left a true claim of it, is of a valid execution of it. -/
  layer : ∀ e, E e → ∀ P x c, (P = C.lift ∨ ∃ i, P = C.step i) →
    C.Verified e (C.capOf P) x c → C.TrueOf P c →
    ∃ e', E e' ∧ rank e' < rank e ∧ Execution.Valid Poseidon.permute P x e'
  /-- The functions a `main` calls return to it. -/
  calls : ∀ e, E e → ∀ P x, (P = C.node ∨ P = C.lift ∨ ∃ i, P = C.step i) →
    Execution.Valid Poseidon.permute P x e → C.Calls P e
  /-- A reduction passes on a wrong claim if one it met was wrong, of the lift, of a step
  program or of the two as one. -/
  reduced : ∀ e, E e → ∀ cs out, C.Reduced e cs out →
    ∀ P, (P = C.lift ∨ P = C.pair ∨ ∃ i, P = C.step i) → C.TrueOf P out →
    ∀ c ∈ cs, C.TrueOf P c
  /-- Two infos the executions hash do not collide. -/
  hashStep_inj : ∀ e e' a b, E e → E e' → C.Reads e a → C.Reads e' b →
    C.hashStep a = C.hashStep b → a = b
  hashLeaf_inj : ∀ e e' a b, E e → E e' → C.Reads e a → C.Reads e' b →
    C.hashLeaf a = C.hashLeaf b → a = b

/-- What a proof of a step states is derived, the proof read by an execution of `E` under the
step program's capacity, its claim and the one the step passes on true. -/
theorem derivable_of_verified (C : Programs Claim) {E : Execution → Prop} {rank : Execution → ℕ}
    (hS : C.Spec) (hI : C.Ideal E rank) (i : Fin 2) : ∀ (n : ℕ) (e : Execution), E e →
    rank e ≤ n → ∀ (info : StepInfo Claim) (c : Claim), C.Reads e info →
    info.cap = C.capOf (C.step i) →
    C.Verified e info.cap (C.hashStep info) c → C.TrueOf (C.step i) c →
    C.TrueOf (C.step i) info.claim → Derivable (C.rule i) (C.maxChildren i) info.statement
  | 0, e, hE, hr, info, c, _, hcap, hver, hc, _ => by
    obtain ⟨e', -, hlt, -⟩ := hI.layer e hE (C.step i) _ c (.inr ⟨i, rfl⟩) (hcap ▸ hver) hc
    exact absurd hlt (by omega)
  | n + 1, e, hE, hr, info, c, hread, hcap, hver, hc, hinfo => by
    obtain ⟨e', hE', hlt, hval⟩ :=
      hI.layer e hE (C.step i) _ c (.inr ⟨i, rfl⟩) (hcap ▸ hver) hc
    obtain ⟨info', children, hh, hread', hlen, hch, hrule, hred⟩ := hS.step i e' _ hval
      (hI.calls e' hE' _ _ (.inr (.inr ⟨i, rfl⟩)) hval)
    obtain rfl : info' = info := hI.hashStep_inj e' e _ _ hE' hE hread' hread hh
    refine .step (by rw [List.length_map]; exact hlen) (fun s hs => ?_) hrule
    obtain ⟨ch, hmem, rfl⟩ := List.mem_map.mp hs
    have htrue := hI.reduced e' hE' _ _ (hred (List.ne_nil_of_mem hmem)) (C.step i)
      (.inr (.inr ⟨i, rfl⟩)) hinfo
    have hin : ∀ x ∈ [ch.1.claim, ch.2],
        x ∈ children.flatMap fun c => [c.1.claim, c.2] := fun x hx =>
      List.mem_flatMap.mpr ⟨ch, hmem, hx⟩
    exact derivable_of_verified C hS hI i n e' hE' (by omega) ch.1 ch.2 (hch ch hmem).2.1
      ((hch ch hmem).1.trans hcap) (by rw [(hch ch hmem).1]; exact (hch ch hmem).2.2)
      (htrue _ (hin _ (by simp))) (htrue _ (hin _ (by simp)))

/-- **A chain is sound, down from the terminal node.** If the node has a valid execution, of
`E`, on what it states, and its two claims are true, of the lift and of the two step programs as
one, then what it states is derived by steps of each of the two step programs' rules. -/
theorem chain_sound (C : Programs Claim) {E : Execution → Prop} {rank : Execution → ℕ}
    (hS : C.Spec) (hI : C.Ideal E rank) {e : Execution} {st : List F} (hE : E e)
    (hv : Execution.Valid Poseidon.permute C.node st e) (hlift : C.TrueOf C.lift (C.nodeLift e))
    (hpair : C.TrueOf C.pair (C.nodePair e)) (i : Fin 2) :
    Derivable (C.rule i) (C.maxChildren i) st := by
  obtain ⟨l, c, hl, hredL, hredP⟩ := hS.node e st hv
    (hI.calls e hE _ _ (.inl rfl) hv)
  have hc : C.TrueOf C.lift (c i) :=
    hI.reduced e hE _ _ hredL C.lift (.inl rfl) hlift _ (by fin_cases i <;> simp)
  have hli : C.TrueOf (C.step i) (l i).claim :=
    hS.half i _ (hI.reduced e hE _ _ hredP C.pair (.inr (.inl rfl)) hpair _
      (by fin_cases i <;> simp))
  obtain ⟨hcap, hst, hread, hver⟩ := hl i
  obtain ⟨e₁, hE₁, -, hval₁⟩ := hI.layer e hE C.lift _ (c i) (.inl rfl) hver hc
  obtain ⟨leaf, step, c', hh, hrl, hrs, hscap, hsst, hver', hred'⟩ := hS.lift e₁ _ hval₁
    (hI.calls e₁ hE₁ _ _ (.inr (.inl rfl)) hval₁)
  obtain rfl : leaf = l i := hI.hashLeaf_inj e₁ e _ _ hE₁ hE hrl hread hh
  have ht := hI.reduced e₁ hE₁ _ _ hred' (C.step i) (.inr (.inr ⟨i, rfl⟩)) hli
  have h := derivable_of_verified C hS hI i (rank e₁) e₁ hE₁ le_rfl step c' hrs
    (hscap.trans hcap) (by rw [hscap]; exact hver') (ht _ (by simp)) (ht _ (by simp))
  rwa [hsst, hst] at h

/-- **What a valid execution of the node gives**: in a set of executions of which
`Programs.Ideal` holds, what it states is derived by steps of each of the two step programs'
rules. Of an execution in no such set it says nothing: that is what is not proved. -/
def Chained (C : Programs Claim) (e : Execution) (st : List F) : Prop :=
  ∀ (E : Execution → Prop) (rank : Execution → ℕ), C.Ideal E rank → E e →
    ∀ i, Derivable (C.rule i) (C.maxChildren i) st

end ZkLeanVM.Chain
