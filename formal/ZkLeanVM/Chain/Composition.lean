module

public import ZkLeanVM.Chain.Layer
public import ZkLeanVM.Chain.Transcript

@[expose] public section

/-!
# Constructing recursive coverage from a shared log

Only the witnesses of the program specifications must replay. In particular
a memory window that nobody hashed and a possible suffix of a run that
nobody called need not have made oracle queries. The rank of an execution
is the length of the shortest log in which we visit it. Neither an ideal
family nor a bound on depth is supplied by the prover.
-/

namespace ZkLeanVM.Fs

open ZkStatement.Rpm

theorem Reliable.tail {S : Type} {f : Family S} {E : Edges} (h : Reliable f E) :
    Reliable f E.tail := by
  cases E with
  | nil => exact h
  | cons _ _ => exact ⟨h.1.2.2, fun ha => h.2 (ha.cons h.1)⟩

end ZkLeanVM.Fs

namespace ZkLeanVM.Chain

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

/-- Fix the two verifiers and the reduction tables and capacities before
the game. Every use of one of them shares its family's error budget. -/
structure Protocol where
  lift : Layer
  step : Layer
  keys : List Reduction.Key

namespace Protocol

variable (D : Protocol) (C : Programs BClaim) (E : Edges) (root : Execution)

def Good : Prop :=
  Reliable D.lift.family E ∧ Reliable D.step.family E ∧ ∀ k ∈ D.keys, k.Good E

open Classical in
noncomputable def layer (P : Program) : Layer := if P = C.lift then D.lift else D.step

/-- A child may be visited only at a committed word of the shorter log,
under the same program and input as a checked call. -/
inductive Visit : Edges → Execution → Prop
  | node : Visit E root
  | child {cut e P x c e'} : Visit cut e → (P = C.lift ∨ ∃ i, P = C.step i) →
      C.Verified e (C.capOf P) x c → C.TrueOf P c →
      (D.layer C P).Checked cut P x → (D.layer C P).Candidate cut.tail P x e' →
      Execution.Valid Poseidon.permute P x e' → Visit cut.tail e'

def lengths (e : Execution) : Set ℕ := {m | ∃ cut, D.Visit C E root cut e ∧ cut.length = m}

def seen (e : Execution) : Prop := (D.lengths C E root e).Nonempty

noncomputable def rank (e : Execution) : ℕ := sInf (D.lengths C E root e)

/-- These restrictions retain the original calls, claims and hashes. A
specification for this record asks for a logged witness at each visited
execution. Unvisited executions keep the original relations. -/
def observed : Programs BClaim :=
  { C with
    Verified := fun e cap x c => C.Verified e cap x c ∧
      ∀ cut, D.Visit C E root cut e → ∀ P, (P = C.lift ∨ ∃ i, P = C.step i) →
        cap = C.capOf P → C.TrueOf P c → (D.layer C P).Checked cut P x
    Reduced := fun e cs out => C.Reduced e cs out ∧
      (D.seen C E root e → ∀ P, (P = C.lift ∨ P = C.pair ∨ ∃ i, P = C.step i) →
        C.TrueOf P out → ∃ k ∈ D.keys, k.table = P ∧ k.Checked E cs out)
    Reads := fun e a => C.Reads e a ∧
      (D.seen C E root e → ∃ tag, InfoHash E tag a (C.hashStep a))
    ReadsLeaf := fun e a => C.ReadsLeaf e a ∧
      (D.seen C E root e → ∃ tag, InfoHash E tag a (C.hashLeaf a)) }

variable {D C E root}

theorem Visit.reliable {cut e} (h : D.Visit C E root cut e) (hg : D.Good E) (P : Program) :
    Reliable (D.layer C P).family cut := by
  induction h with
  | node => unfold layer; split; exact hg.1; exact hg.2.1
  | child _ _ _ _ _ _ _ ih => exact ih.tail

theorem Visit.seen {cut e} (h : D.Visit C E root cut e) : D.seen C E root e :=
  ⟨cut.length, cut, h, rfl⟩

/-- In particular, an execution reached twice is ranked consistently. -/
theorem ideal (hT : C.TrueOf = trueOf) (hg : D.Good E) :
    (D.observed C E root).Ideal (D.seen C E root) (D.rank C E root) where
  layer e he P x c hp hv ht := by
    obtain ⟨cut, hcut, hl⟩ : ∃ cut, D.Visit C E root cut e ∧ cut.length = D.rank C E root e :=
      Nat.sInf_mem he
    have h := hv.2 cut hcut P hp rfl ht
    have hr := hcut.reliable hg P
    obtain ⟨hlt, e', hc, hval⟩ := (D.layer C P).extract_before hr.1 hr.2 h
    have h' := hcut.child hp hv.1 ht h hc hval
    refine ⟨e', h'.seen, ?_, hval⟩
    exact lt_of_le_of_lt (Nat.sInf_le (s := D.lengths C E root e') ⟨_, h', rfl⟩) (hlt.trans_eq hl)
  reduced e he cs out h P hp ht := by
    obtain ⟨k, hk, rfl, hc⟩ := h.2 he P hp ht
    change C.TrueOf k.table out at ht
    change ∀ c ∈ cs, C.TrueOf k.table c
    rw [hT] at ht ⊢
    exact Reduction.Key.sound (hg.2.2 k hk) hc ht
  hashStep_inj _ _ _ _ he he' ha hb hh := by
    obtain ⟨_, h₁⟩ := ha.2 he
    obtain ⟨_, h₂⟩ := hb.2 he'
    exact (InfoHash.inj hg.1.1 h₁ (hh.symm ▸ h₂)).2
  hashLeaf_inj _ _ _ _ he he' ha hb hh := by
    obtain ⟨_, h₁⟩ := ha.2 he
    obtain ⟨_, h₂⟩ := hb.2 he'
    exact (InfoHash.inj hg.1.1 h₁ (hh.symm ▸ h₂)).2

/-- The terminal execution and the replay have to agree. The rank and
the family that contains it are conclusions, not hypotheses. -/
theorem covered {st : List F} (hT : C.TrueOf = trueOf) (hg : D.Good E)
    (h : NodeEvidence C root st) (hr : (D.observed C E root).Spec) :
    Covered (D.observed C E root) st := by
  refine ⟨root, ⟨h.valid, h.lift, h.pair, ?_⟩, _, _, ideal hT hg, Visit.node.seen⟩
  exact fun _ _ hi he => chain_sound _ hr hi he h.valid h.lift h.pair

end Protocol

end ZkLeanVM.Chain
