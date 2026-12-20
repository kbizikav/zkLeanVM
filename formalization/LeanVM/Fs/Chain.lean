module

public import LeanVM.Fs.Log

@[expose] public section

/-!
# Chains of edges

A sponge, a leaf's hash, a Merkle path and the verifier's seed are all *chains* in the log: the
first edge is at an initial capacity and a chunk, and each next edge is at a value the edge before
makes (its capacity, its rate or its digest) and a chunk, the value on the left (a sponge, a left
child) or on the right (a right child).

In a log without accident, the newest edge can only end a chain (`chain_cons`): so chains are
never changed by later edges, an edge that ends a chain is forward (`chain_sane`), two edges that
end chains make different values (`chain_news_ne`), and a chain is determined by its last edge
and its shape (`chain_det_shape`, `chain_det_left`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm

/-- A value an edge makes: the capacity of `π x`, its rate, or the digest. -/
inductive Sel where
  | capY
  | rateY
  | dig
  deriving DecidableEq

def Sel.get : Sel → Edge → List F
  | .capY, e => Fs.capY e
  | .rateY, e => Fs.rateY e
  | .dig, e => Fs.dig e

theorem Sel.get_mem_news (s : Sel) (e : Edge) : s.get e ∈ news e := by
  cases s <;> simp [Sel.get, news]

theorem dig_length (e : Edge) : (dig e).length = 8 := by
  simp [dig, capY, capX, capOf_length]

theorem Sel.get_length (s : Sel) (e : Edge) : (s.get e).length = 8 := by
  cases s
  · exact capOf_length _
  · exact rateOf_length _
  · exact dig_length _

theorem IVform.length {v : List F} (h : IVform v) : v.length = 8 := by
  obtain ⟨a, rfl⟩ := h
  simp

/-- The zero capacity. -/
def zeros : List F := List.replicate 8 0

theorem ivform_zeros : IVform zeros := ⟨0, rfl⟩

/-- A step of a chain: the value of the edge before, on the left or on the right of a chunk. -/
structure Step where
  sel : Sel
  left : Bool
  chunk : List F

/-- The point of a step's edge. -/
def Step.input (st : Step) (e : Edge) : List F :=
  if st.left then st.sel.get e ++ st.chunk else st.chunk ++ st.sel.get e

theorem halves_of_append {s : PoseidonState} {a b : List F} (h : s.toList = a ++ b)
    (ha : a.length = 8) : capOf s = a ∧ rateOf s = b := by
  unfold capOf rateOf
  rw [h]
  exact ⟨List.take_left' ha, List.drop_left' ha⟩

theorem capX_of_append {e : Edge} {a b : List F} (h : e.1.toList = a ++ b) (ha : a.length = 8) :
    capX e = a ∧ rateX e = b := halves_of_append h ha

theorem input_halves {e e' : Edge} {st : Step} (h : e.1.toList = st.input e') :
    (st.left = true → capX e = st.sel.get e' ∧ rateX e = st.chunk) ∧
      (st.left = false → capX e = st.chunk ∧ rateX e = st.sel.get e') := by
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · simp only [Step.input, hl, ↓reduceIte] at h
    exact halves_of_append h (Sel.get_length _ _)
  · simp only [Step.input, hl, Bool.false_eq_true, ↓reduceIte] at h
    have hlen := congrArg List.length h
    simp only [Vector.length_toList, List.length_append, Sel.get_length] at hlen
    exact halves_of_append h (by omega)

/-- The value a step takes is a half of its edge's point. -/
theorem sel_half {e e' : Edge} {st : Step} (h : e.1.toList = st.input e') :
    st.sel.get e' = capX e ∨ st.sel.get e' = rateX e := by
  cases hl : st.left
  · exact Or.inr ((input_halves h).2 hl).2.symm
  · exact Or.inl ((input_halves h).1 hl).1.symm

/-- **A chain in a log**, from an initial capacity `iv` and a first chunk `c`, by its steps (the
last first), to its last edge. -/
inductive Chain (E : Edges) (iv c : List F) : List Step → Edge → Prop
  | first {e : Edge} : e ∈ E → e.1.toList = iv ++ c → Chain E iv c [] e
  | step {steps : List Step} {e' e : Edge} {st : Step} :
      Chain E iv c steps e' → e ∈ E → e.1.toList = st.input e' → Chain E iv c (st :: steps) e

variable {E E' : Edges} {iv iv' c c' : List F} {steps steps' : List Step} {e e₀ e₁ e₂ : Edge}

theorem Chain.mem (h : Chain E iv c steps e) : e ∈ E := by
  cases h <;> assumption

theorem Chain.mono (hsub : ∀ e ∈ E, e ∈ E') (h : Chain E iv c steps e) : Chain E' iv c steps e := by
  induction h with
  | first hmem hx => exact .first (hsub _ hmem) hx
  | step _ hmem hx ih => exact .step ih (hsub _ hmem) hx

/-- A point that ends a chain of a log: a new edge at it would. -/
def Pre (E : Edges) (iv c : List F) : List Step → PoseidonState → Prop
  | [], x => x.toList = iv ++ c
  | st :: steps, x => ∃ e', Chain E iv c steps e' ∧ x.toList = st.input e'

theorem Pre.chain (h : Pre E iv c steps e₀.1) : Chain (e₀ :: E) iv c steps e₀ := by
  cases steps with
  | nil => exact .first List.mem_cons_self h
  | cons st steps =>
    obtain ⟨e', hch, hx⟩ := h
    exact .step (hch.mono fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self hx

/-- **The newest edge only ends chains**: a chain of a log without accident is a chain of the log
before its newest edge, or ends at the newest edge, which is then a forward edge. -/
theorem chain_cons (hE : NoFail (e₀ :: E)) (hiv : IVform iv) (h : Chain (e₀ :: E) iv c steps e) :
    Chain E iv c steps e ∨ (e = e₀ ∧ ¬ InvOK E e₀ ∧ FwdOK E e₀ ∧ Pre E iv c steps e₀.1) := by
  induction h with
  | @first e hmem hx =>
    rcases List.mem_cons.mp hmem with heq | hmem
    · subst heq
      have hcap : capX e = iv := (capX_of_append hx hiv.length).1
      have hni : ¬ InvOK E e := fun hi => hi.1 (hcap ▸ hiv)
      exact Or.inr ⟨rfl, hni, hE.1.resolve_right hni, hx⟩
    · exact Or.inl (.first hmem hx)
  | @step steps e' e st hch hmem hx ih =>
    rcases ih with ih | ⟨heq', -, hf, -⟩
    · rcases List.mem_cons.mp hmem with heq | hmem
      · subst heq
        have hni : ¬ InvOK E e := by
          intro hi
          have hv := hi.2 _ ih.mem
          rcases sel_half hx with h | h
          · exact hv.1 (h ▸ news_sub_vals (Sel.get_mem_news _ _))
          · exact hv.2 (h ▸ news_sub_vals (Sel.get_mem_news _ _))
        exact Or.inr ⟨rfl, hni, hE.1.resolve_right hni, _, ih, hx⟩
      · exact Or.inl (.step ih hmem hx)
    · exfalso
      subst heq'
      rcases List.mem_cons.mp hmem with heq | hmem
      · subst heq
        rcases sel_half hx with h | h
        · exact (hf.1.1 _ (Sel.get_mem_news _ _)).2.1 h
        · exact (hf.1.1 _ (Sel.get_mem_news _ _)).2.2 h
      · rcases sel_half hx with h | h
        · exact hf.2 _ hmem _ (Sel.get_mem_news _ _) (h ▸ capX_mem_vals _)
        · exact hf.2 _ hmem _ (Sel.get_mem_news _ _) (h ▸ rateX_mem_vals _)

/-- An edge that ends a chain is a forward edge: what it makes is new to itself. -/
theorem chain_sane : ∀ {E : Edges}, NoFail E → IVform iv → Chain E iv c steps e → Sane e
  | [], _, _, h => absurd h.mem (by simp)
  | _ :: _, hE, hiv, h => by
    rcases chain_cons hE hiv h with h | ⟨_, -, hf, -⟩
    · exact chain_sane hE.2.2 hiv h
    · subst_vars; exact hf.1

/-- Two edges that end chains make different values. -/
theorem chain_news_ne : ∀ {E : Edges}, NoFail E → IVform iv → IVform iv' →
    Chain E iv c steps e₁ → Chain E iv' c' steps' e₂ → e₁ ≠ e₂ →
    ∀ v ∈ news e₁, ∀ w ∈ news e₂, v ≠ w
  | [], _, _, _, h, _, _, _, _, _, _ => absurd h.mem (by simp)
  | _ :: _, hE, hiv, hiv', h₁, h₂, hne, v, hv, w, hw => by
    intro hvw
    rcases chain_cons hE hiv h₁ with g₁ | ⟨heq₁, -, hf, -⟩
    · rcases chain_cons hE hiv' h₂ with g₂ | ⟨heq₂, -, hf, -⟩
      · exact chain_news_ne hE.2.2 hiv hiv' g₁ g₂ hne v hv w hw hvw
      · subst heq₂
        exact hf.2 _ g₁.mem w hw (hvw ▸ news_sub_vals hv)
    · rcases chain_cons hE hiv' h₂ with g₂ | ⟨heq₂, -, -, -⟩
      · subst heq₁
        exact hf.2 _ g₂.mem v hv (hvw ▸ news_sub_vals hw)
      · exact hne (heq₁.trans heq₂.symm)

/-- The edge that makes a value is determined, among the edges that end chains. -/
theorem sel_inj (hE : NoFail E) (hiv : IVform iv) (hiv' : IVform iv')
    (h₁ : Chain E iv c steps e₁) (h₂ : Chain E iv' c' steps' e₂) {s₁ s₂ : Sel}
    (h : s₁.get e₁ = s₂.get e₂) : e₁ = e₂ := by
  by_contra hne
  exact chain_news_ne hE hiv hiv' h₁ h₂ hne _ (Sel.get_mem_news s₁ e₁) _ (Sel.get_mem_news s₂ e₂) h

theorem zipWith_add_self {l a : List F} (hl : l.length = 8) (ha : a.length = 8)
    (h : l = List.zipWith (· + ·) l a) : a = zeros := by
  apply List.ext_getElem
  · simp [zeros, ha]
  · intro i h₁ h₂
    have hi : i < l.length := by rw [hl, ← ha]; exact h₁
    have := congrArg (fun m => m[i]?) h
    simp only [List.getElem?_zipWith, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h₁,
      Option.some.injEq] at this
    simp only [zeros, List.getElem_replicate]
    exact left_eq_add.mp this

/-- Which value of an edge was taken is determined, when the edge's point has a capacity that is
not zero. -/
theorem sel_eq_of_get_eq (hs : Sane e) (h0 : capX e ≠ zeros) {s₁ s₂ : Sel}
    (h : s₁.get e = s₂.get e) : s₁ = s₂ := by
  have hcd : capY e ≠ dig e := fun h =>
    h0 (zipWith_add_self (capOf_length _) (capOf_length _) h)
  cases s₁ <;> cases s₂ <;> simp only [Sel.get] at h <;> first
    | rfl
    | exact absurd h hs.2.1
    | exact absurd h.symm hs.2.1
    | exact absurd h hs.2.2
    | exact absurd h.symm hs.2.2
    | exact absurd h hcd
    | exact absurd h.symm hcd

/-- On a chain of left steps from a capacity that is not zero, no edge's point has a zero
capacity. -/
theorem chain_capX_ne_zero (hE : NoFail E) (hiv : IVform iv) (h0 : iv ≠ zeros)
    (hl : ∀ st ∈ steps, st.left = true) (h : Chain E iv c steps e) : capX e ≠ zeros := by
  cases h with
  | first hmem hx =>
    rw [(capX_of_append hx hiv.length).1]; exact h0
  | step hch hmem hx =>
    rw [((input_halves hx).1 (hl _ List.mem_cons_self)).1]
    intro h
    exact ((chain_sane hE hiv hch).1 _ (Sel.get_mem_news _ _)).1 (h ▸ ivform_zeros)

/-- **Two chains to one edge agree in shape**: step by step they take the same value on the same
side, and the longer one goes on by left steps. -/
inductive Shape : List Step → List Step → Prop
  | nil_left {l : List Step} : (∀ st ∈ l, st.left = true) → Shape [] l
  | left_nil {l : List Step} : (∀ st ∈ l, st.left = true) → Shape l []
  | cons {a b : Step} {l l' : List Step} : a.sel = b.sel → a.left = b.left → Shape l l' →
      Shape (a :: l) (b :: l')

theorem append_eq_append_of_ivform {a b a' b' : List F} (ha : IVform a) (ha' : IVform a')
    (h : a ++ b = a' ++ b') : a = a' ∧ b = b' :=
  List.append_inj h (ha.length.trans ha'.length.symm)

/-- **A chain is determined by its last edge and its shape.** -/
theorem chain_det_shape (hE : NoFail E) (hiv : IVform iv) (hiv' : IVform iv')
    (h₁ : Chain E iv c steps e) (h₂ : Chain E iv' c' steps' e) (hs : Shape steps steps') :
    iv = iv' ∧ c = c' ∧ steps = steps' := by
  induction h₁ generalizing steps' with
  | @first e hmem hx =>
    cases h₂ with
    | first hmem' hx' =>
      obtain ⟨h1, h2⟩ := append_eq_append_of_ivform hiv hiv' (hx.symm.trans hx')
      exact ⟨h1, h2, rfl⟩
    | @step l' e'' _ st' hch' hmem' hx' =>
      exfalso
      have hl : st'.left = true := by
        cases hs with
        | nil_left h => exact h _ List.mem_cons_self
      have h1 := (capX_of_append hx hiv.length).1
      have h2 := ((input_halves hx').1 hl).1
      exact ((chain_sane hE hiv' hch').1 _ (Sel.get_mem_news st'.sel e'')).1
        (h2 ▸ h1 ▸ hiv)
  | @step l e₁' e st hch hmem hx ih =>
    cases h₂ with
    | first hmem' hx' =>
      exfalso
      have hl : st.left = true := by
        cases hs with
        | left_nil h => exact h _ List.mem_cons_self
      have h1 := (capX_of_append hx' hiv'.length).1
      have h2 := ((input_halves hx).1 hl).1
      exact ((chain_sane hE hiv hch).1 _ (Sel.get_mem_news st.sel e₁')).1 (h2 ▸ h1 ▸ hiv')
    | @step l' e₂' _ st' hch' hmem' hx' =>
      cases hs with
      | cons hsel hleft hs' =>
        have hget : st.sel.get e₁' = st'.sel.get e₂' ∧ st.chunk = st'.chunk := by
          cases hl : st.left
          · have a := (input_halves hx).2 hl
            have b := (input_halves hx').2 (hleft ▸ hl)
            exact ⟨a.2.symm.trans b.2, a.1.symm.trans b.1⟩
          · have a := (input_halves hx).1 hl
            have b := (input_halves hx').1 (hleft ▸ hl)
            exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩
        have heq : e₁' = e₂' := sel_inj hE hiv hiv' hch hch' hget.1
        subst heq
        obtain ⟨h1, h2, h3⟩ := ih hch' hs'
        refine ⟨h1, h2, ?_⟩
        rw [h3]
        congr 1
        cases st; cases st'
        simp only at hsel hleft hget
        simp [hsel, hleft, hget.2]

/-- **A chain of left steps from a capacity that is not zero is determined by its last edge**:
the values its steps take are read off the edges. -/
theorem chain_det_left (hE : NoFail E) (hiv : IVform iv) (hiv' : IVform iv') (h0 : iv ≠ zeros)
    (h₁ : Chain E iv c steps e) (h₂ : Chain E iv' c' steps' e)
    (hl : ∀ st ∈ steps, st.left = true) (hl' : ∀ st ∈ steps', st.left = true) :
    iv = iv' ∧ c = c' ∧ steps = steps' := by
  induction h₁ generalizing steps' with
  | @first e hmem hx =>
    cases h₂ with
    | first hmem' hx' =>
      obtain ⟨h1, h2⟩ := append_eq_append_of_ivform hiv hiv' (hx.symm.trans hx')
      exact ⟨h1, h2, rfl⟩
    | @step l' e'' _ st' hch' hmem' hx' =>
      exfalso
      have h1 := (capX_of_append hx hiv.length).1
      have h2 := ((input_halves hx').1 (hl' _ List.mem_cons_self)).1
      exact ((chain_sane hE hiv' hch').1 _ (Sel.get_mem_news st'.sel e'')).1 (h2 ▸ h1 ▸ hiv)
  | @step l e₁' e st hch hmem hx ih =>
    cases h₂ with
    | first hmem' hx' =>
      exfalso
      have h1 := (capX_of_append hx' hiv'.length).1
      have h2 := ((input_halves hx).1 (hl _ List.mem_cons_self)).1
      exact ((chain_sane hE hiv hch).1 _ (Sel.get_mem_news st.sel e₁')).1 (h2 ▸ h1 ▸ hiv')
    | @step l' e₂' _ st' hch' hmem' hx' =>
      have a := (input_halves hx).1 (hl _ List.mem_cons_self)
      have b := (input_halves hx').1 (hl' _ List.mem_cons_self)
      have hget : st.sel.get e₁' = st'.sel.get e₂' := a.1.symm.trans b.1
      have heq : e₁' = e₂' := sel_inj hE hiv hiv' hch hch' hget
      subst heq
      have hl₁ : ∀ st ∈ l, st.left = true := fun s hs => hl s (List.mem_cons_of_mem _ hs)
      have hsel : st.sel = st'.sel :=
        sel_eq_of_get_eq (chain_sane hE hiv hch) (chain_capX_ne_zero hE hiv h0 hl₁ hch) hget
      obtain ⟨h1, h2, h3⟩ := ih hch' hl₁ fun s hs => hl' s (List.mem_cons_of_mem _ hs)
      refine ⟨h1, h2, ?_⟩
      rw [h3]
      congr 1
      have hleft : st.left = st'.left :=
        (hl _ List.mem_cons_self).trans (hl' _ List.mem_cons_self).symm
      have hchunk : st.chunk = st'.chunk := a.2.symm.trans b.2
      cases st; cases st'
      simp only at hsel hleft hchunk
      simp [hsel, hleft, hchunk]

end LeanVM.Fs
