module

public import LeanVM.Fs.Machine

@[expose] public section

/-!
# The runs of the verifier in the log

A *session* is a statement the verifier may be run on: its program, whose first group of
challenges is doomed for the session's bad endings, and its *seed*, the chain of permutations (a hash of the statement) that the sponge starts from. An
edge of the log has a *role* (`Role`) when a run of a session passes through it: it ends the
session's seed, or it follows an edge with a role, at that edge's capacity, by a move of the
machine. In a log without accident an edge has at most one role (`role_unique'`), the newest edge
is the last of the runs through it (`role_cons`), and roles are never changed by later edges
(`Role.cons`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier

/-- **A family of sessions.** The seed of a session is a chain of left steps from an initial
capacity that is not zero, and the seeds are separated: a seed followed by sponge steps is no
other session's seed followed by sponge steps. -/
structure Family (S : Type) where
  /-- The verifier's program, after the seed. -/
  prog : S → VP Bool
  /-- The escape bound. -/
  ε : ℚ
  ε_nonneg : 0 ≤ ε
  /-- The histories an acceptance on which is bad. -/
  B : S → List Ev → Prop
  /-- The program's first group of challenges is doomed: the argument is sound round by round. -/
  root : ∀ s, Doomed ε (B s) [] (prog s)
  /-- The program opens roots that were committed. -/
  opens : ∀ s {h root lh i pre k v}, Start (prog s) ⟨h, .opening root lh i pre k, v⟩ →
    (wordOf h root).isSome
  iv : S → List F
  c₀ : S → List F
  steps : S → List Step
  iv_form : ∀ s, IVform (iv s)
  iv_ne : ∀ s, iv s ≠ zeros
  left : ∀ s, ∀ st ∈ steps s, st.left = true
  sep : ∀ s s' (l l' : List (List F)), iv s = iv s' → c₀ s = c₀ s' →
    l.map absStep ++ steps s = l'.map absStep ++ steps s' → s = s'

variable {S : Type} (fam : Family S)

/-- A group of a session's run begins doomed. -/
def Family.G (s : S) : List Ev → VP Bool → Prop := Doomed fam.ε (fam.B s)

/-- **The role of an edge**: a session's run is in the state `st` after it. -/
inductive Role (E : Edges) : Edge → S → MState → Prop
  | seed {s : S} {e : Edge} : Chain E (fam.iv s) (fam.c₀ s) (fam.steps s) e →
      Role E e s ((MState.init (fam.prog s)).land (rateY e))
  | step {e' e : Edge} {s : S} {st st' : MState} {chunk : List F} : Role E e' s st → e ∈ E →
      e.1.toList = capY e' ++ chunk → advance (wordIn E) (fam.G s) st chunk = some st' →
      Role E e s (st'.land (rateY e))

variable {fam} {E : Edges} {e e₀ : Edge} {s s' : S} {st st' : MState}

theorem land_got (st : MState) (r : List F) : (st.land r).got = st.got := by
  unfold MState.land; split <;> rfl

theorem land_p (st : MState) (r : List F) : (st.land r).p = st.p := by
  unfold MState.land; split <;> rfl

theorem land_h (st : MState) (r : List F) : (st.land r).h = st.h := by
  unfold MState.land; split <;> rfl

theorem land_dm (st : MState) (r : List F) : (st.land r).dm = st.dm := by
  unfold MState.land; split <;> rfl

theorem land_v (st : MState) (r : List F) (h : st.got = []) :
    (st.land r).v = View.permuted r := by
  unfold MState.land; rw [ite_eq_left h]

theorem absStep_input (chunk : List F) (e' : Edge) :
    (absStep chunk).input e' = capY e' ++ chunk := by
  simp [Step.input, absStep, Sel.get]

/-- An edge with a role ends a chain: the session's seed, then sponge steps. -/
theorem Role.chain (h : Role fam E e s st) :
    ∃ l : List (List F), Chain E (fam.iv s) (fam.c₀ s) (l.map absStep ++ fam.steps s) e := by
  induction h with
  | seed hch => exact ⟨[], hch⟩
  | @step e' e s st st' chunk _ hmem hx _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨chunk :: l, .step hl hmem (by rw [absStep_input]; exact hx)⟩

theorem Role.mem (h : Role fam E e s st) : e ∈ E := by
  obtain ⟨l, hl⟩ := h.chain
  exact hl.mem

theorem left_steps (fam : Family S) (s : S) (l : List (List F)) :
    ∀ st ∈ l.map absStep ++ fam.steps s, st.left = true := by
  intro st hst
  rcases List.mem_append.mp hst with h | h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
  · exact fam.left s st h

/-- Roles are never changed by later edges. -/
theorem Role.cons (hE : NoFail (e₀ :: E)) (h : Role fam E e s st) :
    Role fam (e₀ :: E) e s st := by
  induction h with
  | seed hch => exact .seed (hch.mono fun _ h => List.mem_cons_of_mem _ h)
  | @step e' e s st st' chunk _ hmem hx hadv ih =>
    refine .step ih (List.mem_cons_of_mem _ hmem) hx ?_
    rw [← hadv]
    refine advance_congr (wordIn_cons hE (Or.inl (mem_allVals.mpr ⟨e, hmem, ?_⟩)))
    rw [← (capX_of_append hx (capOf_length _)).2]
    exact rateX_mem_vals e

/-- **A point with a role to take**: an edge at `x` would have the role `st'`, once landed. -/
def Vacant (fam : Family S) (E : Edges) (x : PoseidonState) (s : S) (st' : MState) : Prop :=
  (Pre E (fam.iv s) (fam.c₀ s) (fam.steps s) x ∧ st' = MState.init (fam.prog s)) ∨
    ∃ e' st chunk, Role fam E e' s st ∧ x.toList = capY e' ++ chunk ∧
      advance (wordIn E) (fam.G s) st chunk = some st'

/-- An edge at a point with a role to take takes it. -/
theorem Vacant.role (hE : NoFail (e₀ :: E)) (h : Vacant fam E e₀.1 s st') :
    Role fam (e₀ :: E) e₀ s (st'.land (rateY e₀)) := by
  rcases h with ⟨hpre, rfl⟩ | ⟨e', st, chunk, hr, hx, hadv⟩
  · exact .seed hpre.chain
  · refine .step (hr.cons hE) List.mem_cons_self hx ?_
    rw [← hadv]
    exact advance_congr (wordIn_cons hE
      (Or.inr (Or.inr (capX_of_append hx (capOf_length _)).2.symm)))

/-- **The newest edge is the last of the runs through it**: a role in a log without accident is
a role in the log before its newest edge, or the role the newest edge, a forward edge, takes. -/
theorem role_cons (hE : NoFail (e₀ :: E)) (h : Role fam (e₀ :: E) e s st) :
    Role fam E e s st ∨ (e = e₀ ∧ ¬ InvOK E e₀ ∧ FwdOK E e₀ ∧
      ∃ st', Vacant fam E e₀.1 s st' ∧ st = st'.land (rateY e₀)) := by
  induction h with
  | @seed s e hch =>
    rcases chain_cons hE (fam.iv_form s) hch with hch | ⟨heq, hni, hf, hpre⟩
    · exact Or.inl (.seed hch)
    · subst heq
      exact Or.inr ⟨rfl, hni, hf, _, Or.inl ⟨hpre, rfl⟩, rfl⟩
  | @step e' e s st st' chunk _ hmem hx hadv ih =>
    have hhalf := capX_of_append hx (capOf_length _)
    rcases ih with ih | ⟨heq, -, hf, -⟩
    · have he' : e' ∈ E := ih.mem
      rcases List.mem_cons.mp hmem with heq | hmem
      · subst heq
        have hni : ¬ InvOK E e := by
          intro hi
          refine (hi.2 _ he').1 ?_
          rw [hhalf.1]
          simp [vals, capY]
        have hadv' : advance (wordIn E) (fam.G s) st chunk = some st' := by
          rw [← hadv]
          exact (advance_congr (wordIn_cons hE (Or.inr (Or.inr hhalf.2.symm)))).symm
        exact Or.inr ⟨rfl, hni, hE.1.resolve_right hni, st', Or.inr ⟨e', st, chunk, ih, hx, hadv'⟩,
          rfl⟩
      · have hadv' : advance (wordIn E) (fam.G s) st chunk = some st' := by
          rw [← hadv]
          refine (advance_congr (wordIn_cons hE (Or.inl (mem_allVals.mpr ⟨e, hmem, ?_⟩)))).symm
          rw [← hhalf.2]
          exact rateX_mem_vals e
        exact Or.inl (.step ih hmem hx hadv')
    · exfalso
      subst heq
      have hnew : capY e' ∈ news e' := Sel.get_mem_news .capY e'
      rcases List.mem_cons.mp hmem with heq | hmem
      · subst heq
        exact (hf.1.1 _ hnew).2.1 hhalf.1.symm
      · refine hf.2 _ hmem _ hnew ?_
        rw [← hhalf.1]
        exact capX_mem_vals e

/-- An edge has a role in one session. -/
theorem role_session (hE : NoFail E) (h₁ : Role fam E e s st) (h₂ : Role fam E e s' st') :
    s = s' := by
  obtain ⟨l, hl⟩ := h₁.chain
  obtain ⟨l', hl'⟩ := h₂.chain
  obtain ⟨h1, h2, h3⟩ := chain_det_left hE (fam.iv_form s) (fam.iv_form s') (fam.iv_ne s) hl hl'
    (left_steps fam s l) (left_steps fam s' l')
  exact fam.sep s s' l l' h1 h2 h3

theorem role_unique (hE : NoFail E) (h₁ : Role fam E e s st) (h₂ : Role fam E e s st') :
    st = st' := by
  induction h₁ generalizing st' with
  | @seed s e hch =>
    cases h₂ with
    | seed _ => rfl
    | @step e' _ _ st₂ st₂' chunk hr hmem hx hadv =>
      exfalso
      obtain ⟨l, hl⟩ := hr.chain
      have hch₂ : Chain E (fam.iv s) (fam.c₀ s) ((chunk :: l).map absStep ++ fam.steps s) e :=
        .step hl hmem (by rw [absStep_input]; exact hx)
      have h3 := (chain_det_left hE (fam.iv_form s) (fam.iv_form s) (fam.iv_ne s) hch hch₂
        (fam.left s) (left_steps fam s _)).2.2
      have := congrArg List.length h3
      simp only [List.length_append, List.length_map, List.length_cons] at this
      omega
  | @step e₁' e s st₁ st₁' chunk hr hmem hx hadv ih =>
    cases h₂ with
    | seed hch =>
      exfalso
      obtain ⟨l, hl⟩ := hr.chain
      have hch₂ : Chain E (fam.iv s) (fam.c₀ s) ((chunk :: l).map absStep ++ fam.steps s) e :=
        .step hl hmem (by rw [absStep_input]; exact hx)
      have h3 := (chain_det_left hE (fam.iv_form s) (fam.iv_form s) (fam.iv_ne s) hch hch₂
        (fam.left s) (left_steps fam s _)).2.2
      have := congrArg List.length h3
      simp only [List.length_append, List.length_map, List.length_cons] at this
      omega
    | @step e₂' _ _ st₂ st₂' chunk' hr' hmem' hx' hadv' =>
      have happ := List.append_inj (hx.symm.trans hx')
        ((capOf_length _).trans (capOf_length _).symm)
      obtain ⟨l, hl⟩ := hr.chain
      obtain ⟨l', hl'⟩ := hr'.chain
      have hee : e₁' = e₂' := sel_inj hE (fam.iv_form s) (fam.iv_form s) hl hl'
        (s₁ := .capY) (s₂ := .capY) happ.1
      subst hee
      have hst := ih hr'
      subst hst
      rw [happ.2, hadv'] at hadv
      cases hadv
      rfl

/-- **An edge has one role**, in a log without accident. -/
theorem role_unique' (hE : NoFail E) (h₁ : Role fam E e s st) (h₂ : Role fam E e s' st') :
    s = s' ∧ st = st' := by
  have hs := role_session hE h₁ h₂
  subst hs
  exact ⟨rfl, role_unique hE h₁ h₂⟩

/-- A state with a role is between two messages, or in a `read`. -/
theorem Role.got (h : Role fam E e s st) : st.got = [] ∨ ∃ n k, st.p = .read (n + 1) k := by
  cases h with
  | seed _ => left; rw [land_got]; rfl
  | step _ _ _ hadv =>
    rcases advance_got hadv with h | ⟨n, k, h⟩
    · left; rw [land_got]; exact h
    · right; exact ⟨n, k, by rw [land_p]; exact h⟩

/-- A state with a role is one the protocol reaches. -/
theorem Role.reach (h : Role fam E e s st) : Start (fam.prog s) ⟨st.h, st.p, st.v⟩ := by
  induction h with
  | @seed s e hch =>
    refine ⟨rateH e.2, ?_⟩
    have hry : rateY e = List.ofFn (rateH e.2) := rateOf_eq e.2
    rw [land_h, land_p, land_v _ _ rfl, hry]
    exact Reach.start
  | @step e' e s st st' chunk _ hmem hx hadv ih =>
    obtain ⟨r₀, hr₀⟩ := ih
    refine ⟨r₀, ?_⟩
    have hry : rateY e = List.ofFn (rateH e.2) := rateOf_eq e.2
    have hc : chunk.length = 8 := by
      rw [← (capX_of_append hx (capOf_length _)).2]; exact rateOf_length _
    rw [hry]
    exact advance_reach hr₀ hc hadv (rateH e.2)

end LeanVM.Fs
