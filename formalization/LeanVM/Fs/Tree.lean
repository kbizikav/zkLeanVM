module

public import LeanVM.Fs.Chain
public import LeanVM.Fs.Interactive

@[expose] public section

/-!
# Merkle trees in the log

A Merkle path the verifier accepts is a chain in the log (`PathIn`): the leaf's hash, a sponge
from the capacity that holds the leaf's length, then one node an authentication step, the digest
below on the left or on the right of the sibling. In a log without accident a root, a height and
an index open at most one leaf (`pathIn_unique`), and an edge added after a root is used opens
nothing more under it (`pathIn_cons`). So a root holds a word (`wordIn`) from the moment it is
absorbed. Before that, an edge opens something new under a root only by making the root
(`pathIn_cons_new`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier

theorem chunks8_flatten (xs : List F) : (chunks8 xs).flatten = xs := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    rw [chunks8]
    split
    · split
      · next he => simp [List.isEmpty_iff.mp he]
      · simp
    · next hlt =>
      simp only [List.flatten_cons]
      rw [ih (xs.drop rate).length (by simp [rate] at hlt ⊢; omega) _ rfl, List.take_append_drop]

/-- A sponge's step: the capacity before, then a chunk. -/
def absStep (c : List F) : Step := ⟨.capY, true, c⟩

theorem absStep_injective : Function.Injective absStep := fun a b h => by
  simpa [absStep] using h

/-- The capacity a leaf's hash starts from: the number of its elements. -/
def leafIv (chunks : List (List F)) : List F :=
  natToF ((chunks.map List.length).foldl (· + ·) 0) :: List.replicate 7 0

theorem leafIv_form (chunks : List (List F)) : IVform (leafIv chunks) := ⟨_, rfl⟩

/-- The steps of a path's nodes, from the leaf to the root: the digest below is on the left at an
even index. -/
def nodeSteps : Bool → ℕ → List (List F) → List Step
  | _, _, [] => []
  | first, idx, sib :: sibs =>
    ⟨if first then .rateY else .dig, decide (idx % 2 = 0), sib⟩ :: nodeSteps false (idx / 2) sibs

theorem nodeSteps_length (first : Bool) (idx : ℕ) (sibs : List (List F)) :
    (nodeSteps first idx sibs).length = sibs.length := by
  induction sibs generalizing first idx with
  | nil => rfl
  | cons s sibs ih => simp [nodeSteps, ih]

/-- The steps of a path, the last first: the nodes, then the leaf's chunks after the first. -/
def leafSteps (sibs : List (List F)) (idx : ℕ) (rest : List (List F)) : List Step :=
  (nodeSteps true idx sibs).reverse ++ rest.reverse.map absStep

/-- **A path in the log**: `leaf` is opened at `index` under `root`, in a tree of height
`logHeight`. -/
def PathIn (E : Edges) (root : List F) (logHeight index : ℕ) (leaf : List F) : Prop :=
  ∃ (c : List F) (rest sibs : List (List F)) (e : Edge),
    (chunks8 leaf).reverse = c :: rest ∧ sibs.length = logHeight ∧
    Chain E (leafIv (chunks8 leaf).reverse) c (leafSteps sibs index rest) e ∧
    root = if logHeight = 0 then rateY e else dig e

variable {E : Edges} {e₀ : Edge} {root leaf leaf' : List F} {lh idx : ℕ}

theorem PathIn.mono {E' : Edges} (hsub : ∀ e ∈ E, e ∈ E') (h : PathIn E root lh idx leaf) :
    PathIn E' root lh idx leaf := by
  obtain ⟨c, rest, sibs, e, hc, hlen, hch, hroot⟩ := h
  exact ⟨c, rest, sibs, e, hc, hlen, hch.mono hsub, hroot⟩

theorem shape_abs (l l' : List (List F)) : Shape (l.map absStep) (l'.map absStep) := by
  induction l generalizing l' with
  | nil => exact .nil_left fun st hst => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hst; rfl
  | cons a l ih =>
    cases l' with
    | nil => exact .left_nil fun st hst => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hst; rfl
    | cons b l' => exact .cons rfl rfl (ih l')

theorem shape_append {A A' T T' : List Step}
    (h : List.Forall₂ (fun a b : Step => a.sel = b.sel ∧ a.left = b.left) A A')
    (hT : Shape T T') : Shape (A ++ T) (A' ++ T') := by
  induction h with
  | nil => exact hT
  | cons hab _ ih => exact .cons hab.1 hab.2 ih

theorem nodeSteps_forall₂ (first : Bool) (idx : ℕ) (sibs sibs' : List (List F))
    (h : sibs.length = sibs'.length) :
    List.Forall₂ (fun a b : Step => a.sel = b.sel ∧ a.left = b.left)
      (nodeSteps first idx sibs) (nodeSteps first idx sibs') := by
  induction sibs generalizing first idx sibs' with
  | nil =>
    cases sibs' with
    | nil => exact .nil
    | cons _ _ => simp at h
  | cons s sibs ih =>
    cases sibs' with
    | nil => simp at h
    | cons s' sibs' =>
      exact .cons ⟨rfl, rfl⟩ (ih false (idx / 2) sibs' (by simpa using h))

/-- **A root, a height and an index open one leaf**, in a log without accident. -/
theorem pathIn_unique (hE : NoFail E) (h₁ : PathIn E root lh idx leaf)
    (h₂ : PathIn E root lh idx leaf') : leaf = leaf' := by
  obtain ⟨c, rest, sibs, e, hc, hlen, hch, hroot⟩ := h₁
  obtain ⟨c', rest', sibs', e', hc', hlen', hch', hroot'⟩ := h₂
  have hiv := leafIv_form (chunks8 leaf).reverse
  have hiv' := leafIv_form (chunks8 leaf').reverse
  have hee : e = e' := by
    by_cases h0 : lh = 0
    · rw [ite_eq_left h0] at hroot hroot'
      exact sel_inj hE hiv hiv' hch hch' (s₁ := .rateY) (s₂ := .rateY) (hroot.symm.trans hroot')
    · rw [ite_eq_right h0] at hroot hroot'
      exact sel_inj hE hiv hiv' hch hch' (s₁ := .dig) (s₂ := .dig) (hroot.symm.trans hroot')
  subst hee
  have hshape : Shape (leafSteps sibs idx rest) (leafSteps sibs' idx rest') :=
    shape_append (List.forall₂_reverse_iff.mpr
      (nodeSteps_forall₂ true idx sibs sibs' (hlen.trans hlen'.symm))) (shape_abs _ _)
  obtain ⟨-, hcc, hsteps⟩ := chain_det_shape hE hiv hiv' hch hch' hshape
  have hrest : rest = rest' := by
    have h := (List.append_inj hsteps (by simp [nodeSteps_length, hlen, hlen'])).2
    exact List.reverse_injective (List.map_injective_iff.mpr absStep_injective h)
  have hchunks : chunks8 leaf = chunks8 leaf' :=
    List.reverse_injective (by rw [hc, hc', hcc, hrest])
  rw [← chunks8_flatten leaf, hchunks, chunks8_flatten]

/-- **An edge added after a root is used opens nothing more under it.** -/
theorem pathIn_cons (hE : NoFail (e₀ :: E))
    (href : root ∈ allVals E ∨ root = capX e₀ ∨ root = rateX e₀) :
    PathIn (e₀ :: E) root lh idx leaf ↔ PathIn E root lh idx leaf := by
  refine ⟨fun h => ?_, PathIn.mono fun _ h => List.mem_cons_of_mem _ h⟩
  obtain ⟨c, rest, sibs, e, hc, hlen, hch, hroot⟩ := h
  rcases chain_cons hE (leafIv_form _) hch with hch | ⟨heq, -, hf, -⟩
  · exact ⟨c, rest, sibs, e, hc, hlen, hch, hroot⟩
  · exfalso
    subst heq
    have hnew : root ∈ news e := by
      rw [hroot]
      split
      · exact Sel.get_mem_news .rateY e
      · exact Sel.get_mem_news .dig e
    rcases href with h | h | h
    · obtain ⟨e', he', hv⟩ := mem_allVals.mp h
      exact hf.2 e' he' root hnew hv
    · exact (hf.1.1 root hnew).2.1 h
    · exact (hf.1.1 root hnew).2.2 h

/-- The newest edge opens a leaf under a root, that the log before it does not open, only if it
makes the root, and it is then no inverse edge without accident. -/
theorem pathIn_cons_new (hE : NoFail (e₀ :: E)) (h : PathIn (e₀ :: E) root lh idx leaf)
    (hn : ¬ PathIn E root lh idx leaf) : (root = rateY e₀ ∨ root = dig e₀) ∧ ¬ InvOK E e₀ := by
  obtain ⟨c, rest, sibs, e, hc, hlen, hch, hroot⟩ := h
  rcases chain_cons hE (leafIv_form _) hch with hch | ⟨heq, hni, -, -⟩
  · exact absurd ⟨c, rest, sibs, e, hc, hlen, hch, hroot⟩ hn
  · subst heq
    refine ⟨?_, hni⟩
    rw [hroot]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **The word a root holds** in a log: at a height and an index, the leaf a path opens. -/
noncomputable def wordIn (E : Edges) (root : List F) : Word := fun logHeight index =>
  open Classical in
  if ∃ leaf, PathIn E root logHeight index leaf then
    some (Classical.epsilon fun leaf => PathIn E root logHeight index leaf)
  else none

theorem wordIn_eq_some (hE : NoFail E) (h : PathIn E root lh idx leaf) :
    wordIn E root lh idx = some leaf := by
  have hex : ∃ leaf, PathIn E root lh idx leaf := ⟨leaf, h⟩
  unfold wordIn
  rw [ite_eq_left hex]
  exact congrArg some (pathIn_unique hE (Classical.epsilon_spec hex) h)

theorem wordIn_cons (hE : NoFail (e₀ :: E))
    (href : root ∈ allVals E ∨ root = capX e₀ ∨ root = rateX e₀) :
    wordIn (e₀ :: E) root = wordIn E root := by
  funext lh idx
  have : (fun leaf => PathIn (e₀ :: E) root lh idx leaf) = fun leaf => PathIn E root lh idx leaf :=
    funext fun leaf => propext (pathIn_cons hE href)
  unfold wordIn
  rw [this]

/-- Logs that open the same leaves under a root hold the same word under it. -/
theorem wordIn_congr {E' : Edges}
    (h : ∀ lh idx leaf, PathIn E root lh idx leaf ↔ PathIn E' root lh idx leaf) :
    wordIn E root = wordIn E' root := by
  funext lh idx
  have : (fun leaf => PathIn E root lh idx leaf) = fun leaf => PathIn E' root lh idx leaf :=
    funext fun leaf => propext (h lh idx leaf)
  unfold wordIn
  rw [this]

end LeanVM.Fs
