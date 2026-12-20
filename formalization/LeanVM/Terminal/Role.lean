module

public import LeanVM.Terminal.Feed

@[expose] public section

/-!
# The runs of the terminal verifier in the log

A *session* is a statement the verifier may be run on: the string its chain starts with (`seed`:
the profile's name, the capacity, and what the verifier absorbs of the statement), and its
program from there, whose first group of challenges is doomed for the session's bad endings. An
edge of the log has a *role* (`KRole`) when a run of a session passes through it: its string is
the session's seed, or the digest of an edge with a role, followed by the bytes the program holds
(`Feed`). In a log without accident an edge has at most one role (`krole_unique`), the newest
edge is the last of the runs through it (`krole_cons`), and roles are never changed by later
edges (`KRole.cons`).
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

/-- **Where a run is after a digest.** -/
structure KSt where
  /-- The group of challenges the run is in began doomed. -/
  dm : Prop
  /-- The history. -/
  h : List KEv
  /-- The program left. -/
  p : KP Bool
  /-- The digest's bytes left. -/
  b : Buf

/-- The state after the digest `d`, drawn at `k` from the history `h`. -/
def landK (dm : Prop) (h : List KEv) (k : UInt8 → KP Bool) (d : List UInt8) : KSt :=
  ⟨dm, h ++ [KEv.digest d], k (d.getD 31 0), ⟨d, 31⟩⟩

/-- **A family of sessions.** The seeds are strings of the chain's first form (three bytes more
than field elements'), and a first string is that of one session. -/
structure KFamily (S : Type) where
  /-- The verifier's program, after the seed. -/
  prog : S → KP Bool
  /-- The string the chain starts with. -/
  seed : S → List UInt8
  /-- The escape bound. -/
  ε : ℚ
  ε_nonneg : 0 ≤ ε
  ε_lt : ε < 1
  /-- The histories an acceptance on which is bad. -/
  B : S → List KEv → Prop
  /-- The program's first group of challenges is doomed: the argument is sound round by
  round. -/
  root : ∀ s, KDoomed ε (B s) [] (prog s)
  /-- The program opens roots that it has committed. -/
  opens : ∀ s, (prog s).wp (fun _ _ => True) fun _ => False
  seed_len : ∀ s, (seed s).length % 4 = 3
  /-- A string is the first of one session: its seed, and what its program reads up to the
  first digest. -/
  sep : ∀ {W : List F → Word} {s s' : S} {x x' : List UInt8} {h h' : List KEv}
    {k k' : UInt8 → KP Bool} {g g' : Option Prop}, seed s ++ x = seed s' ++ x' →
    Feed W (KDoomed ε (B s)) [] (prog s) Buf.empty x none h (.draw k) g →
    Feed W (KDoomed ε (B s')) [] (prog s') Buf.empty x' none h' (.draw k') g' → s = s'

variable {S : Type} (fam : KFamily S)

/-- A group of a session's run begins doomed. -/
def KFamily.G (s : S) : List KEv → KP Bool → Prop := KDoomed fam.ε (fam.B s)

/-- **The role of an edge**: a session's run is in the state `st` after it. -/
inductive KRole (E : HLog) : List UInt8 × List UInt8 → S → KSt → Prop
  | seed {s : S} {x d : List UInt8} {h' : List KEv} {k : UInt8 → KP Bool} {g' : Option Prop} :
      (fam.seed s ++ x, d) ∈ E →
      Feed (wordIn E) (fam.G s) [] (fam.prog s) Buf.empty x none h' (.draw k) g' →
      KRole E (fam.seed s ++ x, d) s (landK (g'.getD True) h' k d)
  | step {e' : List UInt8 × List UInt8} {s : S} {st : KSt} {x d : List UInt8} {h' : List KEv}
      {k : UInt8 → KP Bool} {g' : Option Prop} : KRole E e' s st → (e'.2 ++ x, d) ∈ E →
      Feed (wordIn E) (fam.G s) st.h st.p st.b x none h' (.draw k) g' →
      KRole E (e'.2 ++ x, d) s (landK (g'.getD st.dm) h' k d)

variable {fam} {E : HLog} {e e₀ : List UInt8 × List UInt8} {s s' : S} {st st' : KSt}

theorem KRole.mem (h : KRole fam E e s st) : e ∈ E := by
  cases h with
  | seed hm _ => exact hm
  | step _ hm _ => exact hm

/-! ## A string of the chain is no string of a tree -/

/-- An edge whose string is not one byte more than field elements' opens nothing. -/
theorem opens_cons_of_length (hl : e₀.1.length % 4 ≠ 1) {root : List F} {lh idx : ℕ}
    {leaf : List F} (h : Opens (e₀ :: E) root lh idx leaf) : Opens E root lh idx leaf := by
  induction h with
  | @leaf scalars D hm =>
    rcases List.mem_cons.mp hm with heq | hm
    · refine absurd ?_ hl
      rw [← heq, List.length_cons, length_flatMap_beBytes]
      omega
    · exact .leaf hm
  | @left cur sib l r D lh idx leaf _ hi hl' hr hm ih =>
    rcases List.mem_cons.mp hm with heq | hm
    · refine absurd ?_ hl
      rw [← heq]
      show (1 :: l ++ r).length % 4 = 1
      rw [List.length_append, List.length_cons, length_of_decode240 hl', length_of_decode240 hr]
    · exact .left ih hi hl' hr hm
  | @right cur sib l r D lh idx leaf _ hi hl' hr hm ih =>
    rcases List.mem_cons.mp hm with heq | hm
    · refine absurd ?_ hl
      rw [← heq]
      show (1 :: l ++ r).length % 4 = 1
      rw [List.length_append, List.length_cons, length_of_decode240 hl', length_of_decode240 hr]
    · exact .right ih hi hl' hr hm

theorem wordIn_cons_of_length (hE : NoAcc (e₀ :: E)) (hl : e₀.1.length % 4 ≠ 1)
    (root : List F) : wordIn (e₀ :: E) root = wordIn E root := by
  funext lh idx
  cases h : wordIn E root lh idx with
  | some leaf =>
    exact wordIn_spec hE ((opens_of_wordIn h).mono fun _ he => List.mem_cons_of_mem _ he)
  | none =>
    cases h' : wordIn (e₀ :: E) root lh idx with
    | none => rfl
    | some leaf =>
      rw [wordIn_spec hE.tail (opens_cons_of_length hl (opens_of_wordIn h'))] at h
      exact absurd h (by simp)

/-- A root held in a string of the log holds its word from then on. -/
theorem wordIn_cons_held (hE : NoAcc (e₀ :: E)) (he : e ∈ E) {x : List UInt8}
    (hx : x <:+: e.1) (root : List F) (hroot : root.flatMap leBytes <:+: x) :
    wordIn (e₀ :: E) root = wordIn E root :=
  wordIn_cons hE ⟨e, he, Or.inl (hroot.trans hx)⟩

/-! ## Roles and the newest edge -/

/-- Roles are never changed by later edges. -/
theorem KRole.cons (hE : NoAcc (e₀ :: E)) (h : KRole fam E e s st) :
    KRole fam (e₀ :: E) e s st := by
  induction h with
  | seed hm hf =>
    exact .seed (List.mem_cons_of_mem _ hm) (hf.congr fun root hroot =>
      (wordIn_cons_held hE hm (List.suffix_append _ _).isInfix root hroot).symm)
  | step _ hm hf ih =>
    exact .step ih (List.mem_cons_of_mem _ hm) (hf.congr fun root hroot =>
      (wordIn_cons_held hE hm (List.suffix_append _ _).isInfix root hroot).symm)

/-- **A string with a role to take**: an edge at `x` would be in a session's run, landing with
the doom `dm` at the draw `k` from the history `h'`. -/
def KVacant (fam : KFamily S) (E : HLog) (x : List UInt8) (s : S) (dm : Prop) (h' : List KEv)
    (k : UInt8 → KP Bool) : Prop :=
  (∃ x' g', x = fam.seed s ++ x' ∧
    Feed (wordIn E) (fam.G s) [] (fam.prog s) Buf.empty x' none h' (.draw k) g' ∧
    dm = g'.getD True) ∨
  ∃ e' st x' g', KRole fam E e' s st ∧ x = e'.2 ++ x' ∧
    Feed (wordIn E) (fam.G s) st.h st.p st.b x' none h' (.draw k) g' ∧ dm = g'.getD st.dm

variable {dm : Prop} {h' : List KEv} {k : UInt8 → KP Bool}

/-- A string with a role to take is one of the chain's. -/
theorem KVacant.length (hE : NoAcc E) {x : List UInt8} (h : KVacant fam E x s dm h' k) :
    x.length % 4 ≠ 1 := by
  rcases h with ⟨x', g', rfl, hf, -⟩ | ⟨e', st, x', g', hr, rfl, hf, -⟩
  · have := fam.seed_len s
    have := hf.length
    rw [List.length_append]
    omega
  · have := hf.length
    rw [List.length_append, hE.length e' hr.mem]
    omega

/-- An edge at a string with a role to take takes it. -/
theorem KVacant.role {x d : List UInt8} (hE : NoAcc ((x, d) :: E))
    (h : KVacant fam E x s dm h' k) : KRole fam ((x, d) :: E) (x, d) s (landK dm h' k d) := by
  have hlen := h.length hE.tail
  rcases h with ⟨x', g', rfl, hf, rfl⟩ | ⟨e', st, x', g', hr, rfl, hf, rfl⟩
  · exact .seed List.mem_cons_self
      (hf.congr fun root _ => (wordIn_cons_of_length hE hlen root).symm)
  · exact .step (hr.cons hE) List.mem_cons_self
      (hf.congr fun root _ => (wordIn_cons_of_length hE hlen root).symm)

/-- **The newest edge is the last of the runs through it**: a role in a log without accident is
a role in the log before its newest edge, or the role the newest edge takes. -/
theorem krole_cons (hE : NoAcc (e₀ :: E)) (h : KRole fam (e₀ :: E) e s st) :
    KRole fam E e s st ∨ (e = e₀ ∧ ∃ dm h' k, KVacant fam E e₀.1 s dm h' k ∧
      st = landK dm h' k e₀.2) := by
  induction h with
  | @seed s x d h' k g' hm hf =>
    rcases List.mem_cons.mp hm with heq | hm
    · subst heq
      have hlen : (fam.seed s ++ x).length % 4 ≠ 1 := by
        have := fam.seed_len s
        have := hf.length
        rw [List.length_append]
        omega
      exact Or.inr ⟨rfl, _, h', k, Or.inl ⟨x, g', rfl,
        hf.congr fun root _ => wordIn_cons_of_length hE hlen root, rfl⟩, rfl⟩
    · exact Or.inl (.seed hm (hf.congr fun root hroot =>
        wordIn_cons_held hE hm (List.suffix_append _ _).isInfix root hroot))
  | @step e' s st x d h' k g' _ hm hf ih =>
    rcases ih with ih | ⟨heq, -⟩
    · rcases List.mem_cons.mp hm with heq | hm
      · subst heq
        have hlen : (e'.2 ++ x).length % 4 ≠ 1 := by
          have := hf.length
          rw [List.length_append, hE.tail.length e' ih.mem]
          omega
        exact Or.inr ⟨rfl, _, h', k, Or.inr ⟨e', st, x, g', ih, rfl,
          hf.congr fun root _ => wordIn_cons_of_length hE hlen root, rfl⟩, rfl⟩
      · exact Or.inl (.step ih hm (hf.congr fun root hroot =>
          wordIn_cons_held hE hm (List.suffix_append _ _).isInfix root hroot))
    · subst heq
      exact absurd (List.prefix_append _ _).isInfix (hE.fresh.2.2.2 _ hm).1

/-- **An edge has one role**, in a log without accident. -/
theorem krole_unique (hE : NoAcc E) (h₁ : KRole fam E e s st) :
    ∀ {s' st'}, KRole fam E e s' st' → s = s' ∧ st = st' := by
  induction h₁ with
  | @seed s x d h' k g' hm hf =>
    intro s' st' h₂
    generalize he : (fam.seed s ++ x, d) = e at h₂
    cases h₂ with
    | @seed s₂ x₂ d₂ h₂' k₂ g₂ hm₂ hf₂ =>
      obtain ⟨e1, rfl⟩ := Prod.mk.inj he
      obtain rfl := fam.sep e1 hf hf₂
      obtain rfl := List.append_cancel_left e1
      obtain ⟨rfl, hp, rfl⟩ := hf.det hf₂
      cases hp
      exact ⟨rfl, rfl⟩
    | @step e₂' s₂ st₂ x₂ d₂ h₂' k₂ g₂ hr₂ hm₂ hf₂ =>
      exfalso
      have := congrArg List.length (Prod.mk.inj he).1
      rw [List.length_append, List.length_append, hE.length _ hr₂.mem] at this
      have := fam.seed_len s
      have := hf.length
      have := hf₂.length
      omega
  | @step e₁' s st₁ x d h' k g' hr₁ hm hf ih =>
    intro s' st' h₂
    generalize he : (e₁'.2 ++ x, d) = e at h₂
    cases h₂ with
    | @seed s₂ x₂ d₂ h₂' k₂ g₂ hm₂ hf₂ =>
      exfalso
      have := congrArg List.length (Prod.mk.inj he).1
      rw [List.length_append, List.length_append, hE.length _ hr₁.mem] at this
      have := fam.seed_len s'
      have := hf.length
      have := hf₂.length
      omega
    | @step e₂' s₂ st₂ x₂ d₂ h₂' k₂ g₂ hr₂ hm₂ hf₂ =>
      obtain ⟨e1, rfl⟩ := Prod.mk.inj he
      obtain ⟨e2, e3⟩ := List.append_inj e1
        ((hE.length _ hr₁.mem).trans (hE.length _ hr₂.mem).symm)
      have hee : e₁' = e₂' := hE.encode_inj _ hr₁.mem _ hr₂.mem (by rw [e2])
      subst hee
      subst e3
      obtain ⟨rfl, rfl⟩ := ih hr₂
      obtain ⟨rfl, hp, rfl⟩ := hf.det hf₂
      cases hp
      exact ⟨rfl, rfl⟩

end LeanVM.Terminal
