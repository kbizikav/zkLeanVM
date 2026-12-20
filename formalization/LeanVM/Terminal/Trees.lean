module

public import LeanVM.Terminal.Bytes

@[expose] public section

/-!
# A log without accidents, and the trees in it

The chain and the Merkle trees use a digest in three forms: whole, at the head of the next
string of the chain; as the bytes a node hashes for a child (`childBytes`); and as limbs written
as bytes, when a root is absorbed (`limbBytes`). A fresh digest is an *accident* (`Fresh` fails)
when one of these is already inside a string hashed, its own included, or when its limbs are
those of a digest before it. In a log without accident (`NoAcc`) a digest is used only by
strings hashed after it.

A Merkle path the verifier accepts is in the log (`Opens`): the leaf's hash, then one node an
authentication step. In a log without accident a root, a height and an index open at most one
leaf (`opens_unique`), and once a root is used by a string of the log, an edge added opens
nothing more under it (`opens_cons`). So a root holds a word (`wordIn`) from then on
(`wordIn_cons`).
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Verifier
open LeanVM.Fs (Word)

/-! ## Accidents -/

/-- A digest's limbs, as the bytes absorbed when it is a root. -/
def limbBytes (d : List UInt8) : List UInt8 := (encode240 d).flatMap leBytes

/-- A digest, as the bytes a node hashes for it. -/
def childBytes (d : List UInt8) : List UInt8 := (decode240 (encode240 d)).getD []

/-- **A fresh digest that is no accident**: 32 bytes, of a new string, with limbs no digest
before it has, and in none of its forms inside a string hashed so far, its own included. -/
def Fresh (E : HLog) (x d : List UInt8) : Prop :=
  d.length = 32 ∧ (∀ e ∈ E, e.1 ≠ x) ∧ (∀ e ∈ E, encode240 e.2 ≠ encode240 d) ∧
    ∀ e ∈ (x, d) :: E, ¬ d <:+: e.1 ∧ ¬ childBytes d <:+: e.1 ∧ ¬ limbBytes d <:+: e.1

/-- **A log without accident.** -/
def NoAcc : HLog → Prop
  | [] => True
  | (x, d) :: E => NoAcc E ∧ Fresh E x d

theorem NoAcc.tail {e₀ : List UInt8 × List UInt8} {E : HLog} (h : NoAcc (e₀ :: E)) : NoAcc E :=
  h.1

theorem NoAcc.fresh {e₀ : List UInt8 × List UInt8} {E : HLog} (h : NoAcc (e₀ :: E)) :
    Fresh E e₀.1 e₀.2 := h.2

theorem NoAcc.length : ∀ {E : HLog}, NoAcc E → ∀ e ∈ E, e.2.length = 32
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, hE, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hE.fresh.1
    · exact NoAcc.length hE.tail e h

/-- In a log without accident, two digests with the same limbs are of the same string. -/
theorem NoAcc.encode_inj : ∀ {E : HLog}, NoAcc E → ∀ e ∈ E, ∀ e' ∈ E,
    encode240 e.2 = encode240 e'.2 → e = e'
  | [], _, _, h, _, _, _ => absurd h List.not_mem_nil
  | _ :: _, hE, e, h, e', h', heq => by
    rcases List.mem_cons.mp h with rfl | h1 <;> rcases List.mem_cons.mp h' with rfl | h2
    · rfl
    · exact absurd heq.symm (hE.fresh.2.2.1 e' h2)
    · exact absurd heq (hE.fresh.2.2.1 e h1)
    · exact NoAcc.encode_inj hE.tail e h1 e' h2 heq

/-- A digest's limbs are limbs a node can hash, into its `childBytes`. -/
theorem decode240_encode240 (d : List UInt8) :
    decode240 (encode240 d) = some (childBytes d) := by
  have h := decode240_encode240_isSome d
  unfold childBytes
  cases hd : decode240 (encode240 d) with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some l => rfl

/-! ## Merkle paths in the log -/

/-- **A path of the log**: `leaf` is under the digest of limbs `root`, at `index` of a tree of
height `logHeight`. -/
inductive Opens (E : HLog) : List F → ℕ → ℕ → List F → Prop
  | leaf {scalars : List F} {D : List UInt8} : (0 :: scalars.flatMap beBytes, D) ∈ E →
      Opens E (encode240 D) 0 0 scalars
  | left {cur sib : List F} {l r D : List UInt8} {lh idx : ℕ} {leaf : List F} :
      Opens E cur lh idx leaf → idx < 2 ^ lh → decode240 cur = some l → decode240 sib = some r →
      (1 :: l ++ r, D) ∈ E → Opens E (encode240 D) (lh + 1) idx leaf
  | right {cur sib : List F} {l r D : List UInt8} {lh idx : ℕ} {leaf : List F} :
      Opens E cur lh idx leaf → idx < 2 ^ lh → decode240 sib = some l → decode240 cur = some r →
      (1 :: l ++ r, D) ∈ E → Opens E (encode240 D) (lh + 1) (idx + 2 ^ lh) leaf

theorem Opens.mono {E E' : HLog} (hE : ∀ e ∈ E, e ∈ E') {root : List F} {lh idx : ℕ}
    {leaf : List F} (h : Opens E root lh idx leaf) : Opens E' root lh idx leaf := by
  induction h with
  | leaf hm => exact .leaf (hE _ hm)
  | left _ hi hl hr hm ih => exact .left ih hi hl hr (hE _ hm)
  | right _ hi hl hr hm ih => exact .right ih hi hl hr (hE _ hm)

/-- What a path is made of. -/
theorem Opens.inv {E : HLog} {root : List F} {lh idx : ℕ} {leaf : List F}
    (h : Opens E root lh idx leaf) :
    (lh = 0 ∧ idx = 0 ∧ ∃ D, root = encode240 D ∧ (0 :: leaf.flatMap beBytes, D) ∈ E) ∨
    ∃ lh' cur sib l r D, lh = lh' + 1 ∧ root = encode240 D ∧ (1 :: l ++ r, D) ∈ E ∧
      ((idx < 2 ^ lh' ∧ Opens E cur lh' idx leaf ∧ decode240 cur = some l
          ∧ decode240 sib = some r) ∨
        ∃ idx', idx = idx' + 2 ^ lh' ∧ idx' < 2 ^ lh' ∧ Opens E cur lh' idx' leaf
          ∧ decode240 sib = some l ∧ decode240 cur = some r) := by
  cases h with
  | leaf hm => exact Or.inl ⟨rfl, rfl, _, rfl, hm⟩
  | left h hi hl hr hm => exact Or.inr ⟨_, _, _, _, _, _, rfl, rfl, hm, Or.inl ⟨hi, h, hl, hr⟩⟩
  | right h hi hl hr hm =>
    exact Or.inr ⟨_, _, _, _, _, _, rfl, rfl, hm, Or.inr ⟨_, rfl, hi, h, hl, hr⟩⟩

theorem length_of_decode240 {limbs : List F} {l : List UInt8} (h : decode240 limbs = some l) :
    l.length = 32 := by
  rw [(decode240_eq h).2.2]
  simp [length_beOfNat]

/-- **A root, a height and an index open at most one leaf.** -/
theorem opens_unique {E : HLog} (hE : NoAcc E) : ∀ {lh : ℕ} {root : List F} {idx : ℕ}
    {leaf leaf' : List F}, Opens E root lh idx leaf → Opens E root lh idx leaf' → leaf = leaf'
  | 0, root, idx, leaf, leaf', h, h' => by
    rcases h.inv with ⟨-, -, D, hD, hm⟩ | ⟨_, _, _, _, _, _, h0, _⟩
    · rcases h'.inv with ⟨-, -, D', hD', hm'⟩ | ⟨_, _, _, _, _, _, h0, _⟩
      · have := hE.encode_inj _ hm _ hm' (hD.symm.trans hD')
        exact flatMap_beBytes_inj (List.cons.inj (Prod.mk.inj this).1).2
      · exact absurd h0 (by omega)
    · exact absurd h0 (by omega)
  | lh + 1, root, idx, leaf, leaf', h, h' => by
    rcases h.inv with ⟨h0, _⟩ | ⟨lh₁, cur, sib, l, r, D, h1, hD, hm, hc⟩
    · exact absurd h0 (by omega)
    rcases h'.inv with ⟨h0, _⟩ | ⟨lh₂, cur', sib', l', r', D', h2, hD', hm', hc'⟩
    · exact absurd h0 (by omega)
    obtain rfl : lh₁ = lh := by omega
    obtain rfl : lh₂ = lh₁ := by omega
    have he := hE.encode_inj _ hm _ hm' (hD.symm.trans hD')
    have hin := (List.cons.inj (Prod.mk.inj he).1).2
    rcases hc with ⟨hi, ho, hl, hr⟩ | ⟨i, rfl, hi, ho, hl, hr⟩
    · rcases hc' with ⟨hi', ho', hl', hr'⟩ | ⟨i', hi', _⟩
      · have := (List.append_inj hin
          ((length_of_decode240 hl).trans (length_of_decode240 hl').symm)).1
        rw [decode240_inj hl (this ▸ hl')] at ho
        exact opens_unique hE ho ho'
      · exact absurd hi' (by omega)
    · rcases hc' with ⟨hi', _⟩ | ⟨i', hi', -, ho', hl', hr'⟩
      · exact absurd hi' (by omega)
      · obtain rfl : i = i' := by omega
        have := (List.append_inj hin
          ((length_of_decode240 hl).trans (length_of_decode240 hl').symm)).2
        rw [decode240_inj hr (this ▸ hr')] at ho
        exact opens_unique hE ho ho'

/-- **A digest of limbs `root` is used by the log**: a string hashed holds it, as a root
absorbed or as a node's child. -/
def Used (E : HLog) (root : List F) : Prop :=
  ∃ e ∈ E, root.flatMap leBytes <:+: e.1 ∨ ∃ l, decode240 root = some l ∧ l <:+: e.1

theorem Used.cons {E : HLog} {root : List F} (e₀ : List UInt8 × List UInt8) (h : Used E root) :
    Used (e₀ :: E) root := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, List.mem_cons_of_mem _ he, h⟩

/-- In a log without accident, the newest digest is not used by the strings before it. -/
theorem not_used_newest {x d : List UInt8} {E : HLog} (hE : NoAcc ((x, d) :: E)) :
    ¬ Used E (encode240 d) := by
  rintro ⟨e, he, h | ⟨l, hl, h⟩⟩
  · exact (hE.fresh.2.2.2 e (List.mem_cons_of_mem _ he)).2.2 h
  · rw [decode240_encode240] at hl
    exact (hE.fresh.2.2.2 e (List.mem_cons_of_mem _ he)).2.1 (Option.some.inj hl ▸ h)

/-- **An edge added opens nothing more under a digest the log uses.** -/
theorem opens_cons {e₀ : List UInt8 × List UInt8} {E : HLog} (hE : NoAcc (e₀ :: E))
    {root : List F} {lh idx : ℕ} {leaf : List F} (h : Opens (e₀ :: E) root lh idx leaf)
    (hu : Used E root) : Opens E root lh idx leaf := by
  induction h with
  | @leaf scalars D hm =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd hu (not_used_newest hE)
    · exact .leaf hm
  | @left cur sib l r D lh idx leaf _ hi hl hr hm ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd hu (not_used_newest hE)
    · exact .left (ih ⟨_, hm, Or.inr ⟨l, hl, (List.infix_append' [1] l r)⟩⟩) hi hl hr hm
  | @right cur sib l r D lh idx leaf _ hi hl hr hm ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd hu (not_used_newest hE)
    · exact .right (ih ⟨_, hm, Or.inr ⟨r, hr, ⟨1 :: l, [], by simp⟩⟩⟩) hi hl hr hm

/-! ## The word a root holds -/

open Classical in
/-- **The word under a root in a log**: at a height and an index, the leaf a path of the log
opens, if any. -/
noncomputable def wordIn (E : HLog) (root : List F) : Word := fun lh idx =>
  if h : ∃ leaf, Opens E root lh idx leaf then some (Classical.choose h) else none

theorem wordIn_spec {E : HLog} (hE : NoAcc E) {root : List F} {lh idx : ℕ} {leaf : List F}
    (h : Opens E root lh idx leaf) : wordIn E root lh idx = some leaf := by
  unfold wordIn
  split
  · next hex => exact congrArg some (opens_unique hE (Classical.choose_spec hex) h)
  · next hne => exact absurd ⟨leaf, h⟩ hne

theorem opens_of_wordIn {E : HLog} {root : List F} {lh idx : ℕ} {leaf : List F}
    (h : wordIn E root lh idx = some leaf) : Opens E root lh idx leaf := by
  unfold wordIn at h
  split at h
  · next hex => exact Option.some.inj h ▸ Classical.choose_spec hex
  · exact absurd h (by simp)

/-- **A root the log uses holds its word from then on.** -/
theorem wordIn_cons {e₀ : List UInt8 × List UInt8} {E : HLog} (hE : NoAcc (e₀ :: E))
    {root : List F} (hu : Used E root) : wordIn (e₀ :: E) root = wordIn E root := by
  funext lh idx
  cases h : wordIn E root lh idx with
  | some leaf =>
    exact wordIn_spec hE ((opens_of_wordIn h).mono fun _ he => List.mem_cons_of_mem _ he)
  | none =>
    cases h' : wordIn (e₀ :: E) root lh idx with
    | none => rfl
    | some leaf =>
      rw [wordIn_spec hE.tail (opens_cons hE (opens_of_wordIn h') hu)] at h
      exact absurd h (by simp)

end LeanVM.Terminal
