module

public import LeanVM.Fs.Prog

@[expose] public section

/-!
# The verifier's program as a public-coin protocol

The second reading of a program (`VP`): the prover sends field elements (`read`) and trees
(`commit`: a root, and the word the tree holds), the sponge's rate after a permutation is eight
uniform field elements, drawn when the verifier first looks at it (`sample`, `peek`), and an
opening is answered by the word committed under its root. A run is a history (`List Ev`).

Soundness is stated on this reading by doom: a move of the prover is doomed if each of its
messages is followed by a group of challenges that escapes, to a bad acceptance or to a move that
is not doomed, with probability at most `ε` (`esc`, `Doomed`). A program whose first group is
doomed is round-by-round sound, the challenges between two prover messages taken together (as in
leanEthereum/leanVM's `LeanVM.Protocol.Compile.Prog`); the bad acceptances (`B`) are those of
histories from which nothing valid is extracted.

A proof of work needs no operation of its own: the prover sends a nonce, the verifier tests the
rate after it (`peek`), and absorbs zeros before the next challenge. The test passes with
probability `2^-bits`, which the escape probability of the group after the nonce counts.
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Verifier

/-- **What a tree holds**: at a height and an index, a leaf, if any. -/
abbrev Word : Type := ℕ → ℕ → Option (List F)

/-- An event of an interactive run. -/
inductive Ev where
  /-- The prover sent `values`. -/
  | read (values : List F)
  /-- The prover committed `word` under `root`. -/
  | commit (root : List F) (word : Word)
  /-- The verifier looked at the rate `rate` of a permutation. -/
  | rate (rate : List F)

/-- The word first committed under `root` in a history. -/
def wordOf (h : List Ev) (root : List F) : Option Word :=
  h.findSome? fun
    | .commit r w => if r = root then some w else none
    | _ => none

/-- The leaf an opening is answered with: the word committed under the root, at the height and
index. -/
def answer (h : List Ev) (root : List F) (logHeight index : ℕ) : Option (List F) :=
  (wordOf h root).bind fun w => w logHeight index

/-- **The sponge, as the protocol sees it**: the rate of the last permutation, whether the
verifier has looked at it (until then it is not drawn), and whether it may still be sampled. -/
structure View where
  rate : List F
  seen : Bool
  fresh : Bool

/-- The sponge after a permutation whose rate is `r`. -/
def View.permuted (r : List F) : View := ⟨r, false, true⟩

/-- The sponge a verification starts from: a zero rate, not to be sampled. -/
def View.start : View := ⟨List.replicate Verifier.rate 0, true, false⟩

/-- The history once the verifier has looked at the rate. -/
def look (h : List Ev) (v : View) : List Ev := if v.seen then h else h ++ [Ev.rate v.rate]

/-- The eight-element lists, as functions. -/
abbrev Rate : Type := Fin 8 → F

/-- **The escape probability of a group**, for the bound `ε` and the bad endings `B`, the last
permutation's rate being `v.rate`: from the history `h` at the program `p`, the probability over
the rates of the permutations to come that the run accepts on a bad history, or reaches a move of
the prover that is not doomed: one some message of which is followed by a group that escapes with
probability more than `ε`. An opening is answered from the words of `h`; an opening of a root not
committed, and a rejection, escape nothing. -/
noncomputable def esc (ε : ℚ) (B : List Ev → Prop) : List Ev → VP Bool → View → ℚ
  | h, .ret true, _ => open Classical in if B h then 1 else 0
  | _, .ret false, _ => 0
  | _, .fail, _ => 0
  | h, .absorb _ k, _ =>
    (∑ r : Rate, esc ε B h k (View.permuted (List.ofFn r))) / (Fintype.card Rate : ℚ)
  | h, .sample k, v => if v.fresh then esc ε B (look h v) (k v.rate) ⟨v.rate, true, false⟩ else 0
  | h, .peek k, v => esc ε B (look h v) (k (v.rate.getD 0 0)) ⟨v.rate, true, v.fresh⟩
  | h, .read 0 k, v => esc ε B h (k []) v
  | h, .read (n + 1) k, _ => open Classical in
    if ∀ values : List F, values.length = n + 1 →
      (∑ r : Rate, esc ε B (h ++ [Ev.read values]) (k values) (View.permuted (List.ofFn r)))
        / (Fintype.card Rate : ℚ) ≤ ε then 0 else 1
  | h, .commit k, _ => open Classical in
    if ∀ (root : List F) (word : Word), root.length = 8 →
      (∑ r : Rate, esc ε B (h ++ [Ev.commit root word]) (k root) (View.permuted (List.ofFn r)))
        / (Fintype.card Rate : ℚ) ≤ ε then 0 else 1
  | h, .opening root lh i pre k, v =>
    match answer h root lh i with
    | some leaf => if pre leaf then esc ε B h (k leaf) v else 0
    | none => 0
  | h, .consumed k, v => esc ε B h k v

/-- The escape probability of the group after a permutation whose rate is not drawn yet. -/
noncomputable def escNew (ε : ℚ) (B : List Ev → Prop) (h : List Ev) (p : VP Bool) : ℚ :=
  (∑ r : Rate, esc ε B h p (View.permuted (List.ofFn r))) / (Fintype.card Rate : ℚ)

/-- **A group of challenges begins doomed**: it escapes with probability at most `ε`. A program
whose first group is doomed is what a round-by-round argument certifies: from every doomed move
of the prover, every message is followed by a doomed group. -/
def Doomed (ε : ℚ) (B : List Ev → Prop) (h : List Ev) (p : VP Bool) : Prop := escNew ε B h p ≤ ε

theorem esc_read (ε : ℚ) (B : List Ev → Prop) (h : List Ev) (n : ℕ) (k : List F → VP Bool)
    (v : View) : esc ε B h (.read (n + 1) k) v = open Classical in
      if ∀ values : List F, values.length = n + 1 →
        Doomed ε B (h ++ [Ev.read values]) (k values) then 0 else 1 := by
  rw [esc]
  rfl

theorem esc_commit (ε : ℚ) (B : List Ev → Prop) (h : List Ev) (k : List F → VP Bool) (v : View) :
    esc ε B h (.commit k) v = open Classical in
      if ∀ (root : List F) (word : Word), root.length = 8 →
        Doomed ε B (h ++ [Ev.commit root word]) (k root) then 0 else 1 := by
  rw [esc]
  rfl

/-- **Where a run is**: a history, the program left, and the sponge. -/
structure Config where
  history : List Ev
  prog : VP Bool
  view : View

/-- **The runs of a program** as a protocol, from a configuration: every move of the prover,
every rate, every opening answered from the words committed. -/
inductive Reach (c₀ : Config) : Config → Prop
  | start : Reach c₀ c₀
  | absorb {h chunk k v} : Reach c₀ ⟨h, .absorb chunk k, v⟩ → (r : Rate) →
      Reach c₀ ⟨h, k, View.permuted (List.ofFn r)⟩
  | sample {h k v} : Reach c₀ ⟨h, .sample k, v⟩ → v.fresh = true →
      Reach c₀ ⟨look h v, k v.rate, ⟨v.rate, true, false⟩⟩
  | peek {h k v} : Reach c₀ ⟨h, .peek k, v⟩ →
      Reach c₀ ⟨look h v, k (v.rate.getD 0 0), ⟨v.rate, true, v.fresh⟩⟩
  | readNone {h k v} : Reach c₀ ⟨h, .read 0 k, v⟩ → Reach c₀ ⟨h, k [], v⟩
  | read {h n k v} : Reach c₀ ⟨h, .read (n + 1) k, v⟩ → (values : List F) →
      values.length = n + 1 → (r : Rate) →
      Reach c₀ ⟨h ++ [Ev.read values], k values, View.permuted (List.ofFn r)⟩
  | commit {h k v} : Reach c₀ ⟨h, .commit k, v⟩ → (root : List F) → root.length = 8 →
      (word : Word) → (r : Rate) →
      Reach c₀ ⟨h ++ [Ev.commit root word], k root, View.permuted (List.ofFn r)⟩
  | opening {h root lh i pre k v leaf} : Reach c₀ ⟨h, .opening root lh i pre k, v⟩ →
      answer h root lh i = some leaf → pre leaf = true → Reach c₀ ⟨h, k leaf, v⟩
  | consumed {h k v} : Reach c₀ ⟨h, .consumed k, v⟩ → Reach c₀ ⟨h, k, v⟩

/-- A run of the program `p₀` is at a configuration, from a sponge just permuted. -/
def Start (p₀ : VP Bool) (c : Config) : Prop :=
  ∃ r : Rate, Reach ⟨[], p₀, View.permuted (List.ofFn r)⟩ c

end LeanVM.Fs
