module

public import LeanVMStatement.Vm
public import LeanVMStatement.Poseidon
public import LeanVM.Field

@[expose] public section

/-!
# Derivations for two recursive Step programs

Each Step reads proofs of its own program. A Lift wraps the final Step on
each side. The terminal Node checks that the Lifts agree on the statement,
then reduces the deferred bytecode claims to one Lift claim and one claim
about the paired Step programs.

`Programs.Spec` describes calls made by a valid execution. `Guest.spec`
proves these properties for the compiled examples. To follow a call to a
child execution, `chain_sound` also needs `Programs.Ideal E rank` and
membership of the same parent in `E`. Strictly decreasing ranks make the
two derivations finite. `Chained` leaves this membership conditional.
-/

namespace LeanVM.Chain

open LeanVMStatement

/-- A Step record and a Lift leaf carry the same fields in separate hash domains. -/
structure StepInfo (Claim : Type) where
  claim : Claim
  cap : List F
  statement : List F

/-- A finite rule derivation bounds the number of children at each Step.
Its depth can vary with the statement. -/
inductive Derivable (rule : List (List F) → List F → Prop) (maxChildren : ℕ) : List F → Prop
  | step {children : List (List F)} {s : List F} : children.length ≤ maxChildren →
      (∀ c ∈ children, Derivable rule maxChildren c) → rule children s →
      Derivable rule maxChildren s

/-- The programs, record formats and relations used by `Spec` and `Ideal`. -/
structure Programs (Claim : Type) where
  /-- The Node uses one Lift table and a paired table for both Step programs. -/
  node : Program
  lift : Program
  pair : Program
  step : Fin 2 → Program
  /-- The rule relates the ordered child statements to the parent statement. -/
  rule : Fin 2 → List (List F) → List F → Prop
  maxChildren : Fin 2 → ℕ
  /-- Initial Fiat–Shamir capacity expected for the given program. -/
  capOf : Program → List F
  /-- Interpret a deferred claim against a specific bytecode table. -/
  TrueOf : Program → Claim → Prop
  /-- Embed a Step claim in the corresponding half of the paired bytecode table. -/
  half : Fin 2 → Claim → Claim
  hashStep : StepInfo Claim → List F
  hashLeaf : StepInfo Claim → List F
  /-- The reader ties a capacity and public input to the claim it returned. -/
  Verified : Execution → List F → List F → Claim → Prop
  /-- Reduction relates the ordered inputs of one call to its output claim. -/
  Reduced : Execution → List Claim → Claim → Prop
  /-- The Node publishes one claim about Lift bytecode and one about paired Step bytecode. -/
  nodeLift : Execution → Claim
  nodePair : Execution → Claim
  /-- Step records read by this execution delimit the scope of `hashStep_inj`. -/
  Reads : Execution → StepInfo Claim → Prop
  /-- A leaf need only occur under the leaf domain. A program can use
  the same predicate for both domains when it only records memory reads. -/
  ReadsLeaf : Execution → StepInfo Claim → Prop := Reads

variable {Claim : Type}

/-- Local obligations of the compiled programs. Each clause describes a single run. -/
structure Programs.Spec (C : Programs Claim) : Prop where
  /-- Children inherit the capacity in the parent record. For a nonempty
  child list the reduction takes the carried claim and the reader's claim
  for each child, in order. -/
  step : ∀ i e x, Execution.Valid Poseidon.permute (C.step i) x e →
    ∃ (info : StepInfo Claim) (children : List (StepInfo Claim × Claim)),
      C.hashStep info = x ∧ C.Reads e info ∧ children.length ≤ C.maxChildren i
      ∧ (∀ c ∈ children, c.1.cap = info.cap ∧ C.Reads e c.1
        ∧ C.Verified e info.cap (C.hashStep c.1) c.2)
      ∧ C.rule i (children.map (·.1.statement)) info.statement
      ∧ (children ≠ [] → C.Reduced e (children.flatMap fun c => [c.1.claim, c.2]) info.claim)
  /-- The Lift preserves the Step statement and capacity. Its leaf
  carries the reduction of the two Step claims. -/
  lift : ∀ e x, Execution.Valid Poseidon.permute C.lift x e →
    ∃ (leaf step : StepInfo Claim) (c : Claim), C.hashLeaf leaf = x ∧ C.ReadsLeaf e leaf
      ∧ C.Reads e step ∧ step.cap = leaf.cap
      ∧ step.statement = leaf.statement ∧ C.Verified e leaf.cap (C.hashStep step) c
      ∧ C.Reduced e [step.claim, c] leaf.claim
  /-- Both Lift proofs use the Lift capacity. Each leaf must carry its
  own side's Step capacity and the common public statement. The Node
  reduces reader claims separately from the two embedded Step claims. -/
  node : ∀ e st, Execution.Valid Poseidon.permute C.node st e →
    ∃ (l : Fin 2 → StepInfo Claim) (c : Fin 2 → Claim),
      (∀ i, (l i).cap = C.capOf (C.step i) ∧ (l i).statement = st ∧ C.ReadsLeaf e (l i)
        ∧ C.Verified e (C.capOf C.lift) (C.hashLeaf (l i)) (c i))
      ∧ C.Reduced e [c 0, c 1] (C.nodeLift e)
      ∧ C.Reduced e [C.half 0 (l 0).claim, C.half 1 (l 1).claim] (C.nodePair e)
  /-- A true embedded claim transfers to the corresponding Step table. -/
  half : ∀ i c, C.TrueOf C.pair (C.half i c) → C.TrueOf (C.step i) c

/-- Composition assumptions restricted to the executions in `E`. -/
structure Programs.Ideal (C : Programs Claim) (E : Execution → Prop) (rank : Execution → ℕ) : Prop where
  /-- A verified call with a true bytecode claim has a valid child in `E` of
  strictly smaller rank. -/
  layer : ∀ e, E e → ∀ P x c, (P = C.lift ∨ ∃ i, P = C.step i) →
    C.Verified e (C.capOf P) x c → C.TrueOf P c →
    ∃ e', E e' ∧ rank e' < rank e ∧ Execution.Valid Poseidon.permute P x e'
  /-- Truth of the reduced claim transfers to every input on the same table. -/
  reduced : ∀ e, E e → ∀ cs out, C.Reduced e cs out →
    ∀ P, (P = C.lift ∨ P = C.pair ∨ ∃ i, P = C.step i) → C.TrueOf P out →
    ∀ c ∈ cs, C.TrueOf P c
  /-- Injectivity is required only for records read by executions in `E`. -/
  hashStep_inj : ∀ e e' a b, E e → E e' → C.Reads e a → C.Reads e' b →
    C.hashStep a = C.hashStep b → a = b
  hashLeaf_inj : ∀ e e' a b, E e → E e' → C.ReadsLeaf e a → C.ReadsLeaf e' b →
    C.hashLeaf a = C.hashLeaf b → a = b

/-- Induct on the rank of the reader. Both the returned claim and the
claim carried by the Step record must be true for the same Step program. -/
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

/-- Derive the common statement on each side using an ideal family that
contains this specific Node execution. -/
theorem chain_sound (C : Programs Claim) {E : Execution → Prop} {rank : Execution → ℕ}
    (hS : C.Spec) (hI : C.Ideal E rank) {e : Execution} {st : List F} (hE : E e)
    (hv : Execution.Valid Poseidon.permute C.node st e) (hlift : C.TrueOf C.lift (C.nodeLift e))
    (hpair : C.TrueOf C.pair (C.nodePair e)) (i : Fin 2) :
    Derivable (C.rule i) (C.maxChildren i) st := by
  obtain ⟨l, c, hl, hredL, hredP⟩ := hS.node e st hv
  have hc : C.TrueOf C.lift (c i) :=
    hI.reduced e hE _ _ hredL C.lift (.inl rfl) hlift _ (by fin_cases i <;> simp)
  have hli : C.TrueOf (C.step i) (l i).claim :=
    hS.half i _ (hI.reduced e hE _ _ hredP C.pair (.inr (.inl rfl)) hpair _
      (by fin_cases i <;> simp))
  obtain ⟨hcap, hst, hread, hver⟩ := hl i
  obtain ⟨e₁, hE₁, -, hval₁⟩ := hI.layer e hE C.lift _ (c i) (.inl rfl) hver hc
  obtain ⟨leaf, step, c', hh, hrl, hrs, hscap, hsst, hver', hred'⟩ := hS.lift e₁ _ hval₁
  obtain rfl : leaf = l i := hI.hashLeaf_inj e₁ e _ _ hE₁ hE hrl hread hh
  have ht := hI.reduced e₁ hE₁ _ _ hred' (C.step i) (.inr (.inr ⟨i, rfl⟩)) hli
  have h := derivable_of_verified C hS hI i (rank e₁) e₁ hE₁ le_rfl step c' hrs
    (hscap.trans hcap) (by rw [hscap]; exact hver') (ht _ (by simp)) (ht _ (by simp))
  rwa [hsst, hst] at h

/-- The implication holds vacuously if no ideal family contains `e`.
A derivation therefore needs a separate proof of coverage. -/
def Chained (C : Programs Claim) (e : Execution) (st : List F) : Prop :=
  ∀ (E : Execution → Prop) (rank : Execution → ℕ), C.Ideal E rank → E e →
    ∀ i, Derivable (C.rule i) (C.maxChildren i) st

end LeanVM.Chain
