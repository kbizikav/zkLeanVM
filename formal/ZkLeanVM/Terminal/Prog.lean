module

public import ZkLeanVM.Terminal.Transcript
public import ZkLeanVM.Fs.Interactive

@[expose] public section

/-!
# The terminal verifier as a program of transcript operations

As for the sponge (`Fs/Prog.lean`, `Fs/Interactive.lean`), the Fiat-Shamir argument reads the
terminal verifier twice, and both readings need it as a tree of the transcript's operations:
`KP`.

* As code (`KP.run`): each operation is the Keccak transcript's (`Transcript.lean`). `absorb` is
  what the verifier absorbs of its own, `draw` a byte of the digest (`drawByte`), `read` elements
  of the proof, absorbed (`readBase`), `commit` a root of the proof (`readRoot`), `opening` the
  next opening of the proof, its leaf tested, then checked against a root, and `consumed` that
  the proof was read whole.
* As a public-coin protocol (`kesc`, `KDoomed`): the prover sends elements and trees (a root,
  and the word the tree holds), a digest is 32 uniform bytes, drawn when the verifier needs a
  byte and has none left, and an opening is answered by the word committed under its root. A
  move of the prover is doomed if each of its messages is followed by challenges that escape, to
  a bad acceptance or to a move that is not doomed, with probability at most `ε`.

Unlike the sponge, the chain hashes only when a byte is drawn: what the prover sends and what
the verifier absorbs are held until then.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier
open ZkLeanVM.Fs (Word)

variable {α β γ : Type}

/-- **A terminal verifier's program**: a tree of the Keccak transcript's operations. -/
inductive KP (α : Type) : Type where
  | ret (a : α) : KP α
  | fail : KP α
  | absorb (scalars : List F) (k : KP α) : KP α
  | draw (k : UInt8 → KP α) : KP α
  | read (n : ℕ) (k : List F → KP α) : KP α
  | commit (k : List F → KP α) : KP α
  | opening (root : List F) (logHeight index : ℕ) (pre : List F → Bool) (k : List F → KP α) : KP α
  | consumed (k : KP α) : KP α

namespace KP

/-- Sequencing. -/
def bind : KP α → (α → KP β) → KP β
  | ret a, f => f a
  | fail, _ => fail
  | absorb s k, f => absorb s (k.bind f)
  | draw k, f => draw fun r => (k r).bind f
  | read n k, f => read n fun r => (k r).bind f
  | commit k, f => commit fun r => (k r).bind f
  | opening root h i pre k, f => opening root h i pre fun r => (k r).bind f
  | consumed k, f => consumed (k.bind f)

instance : Monad KP where
  pure := ret
  bind := bind

@[simp] theorem pure_eq (a : α) : (pure a : KP α) = ret a := rfl

@[simp] theorem bind_eq (p : KP α) (f : α → KP β) : p >>= f = p.bind f := rfl

section Run

variable {m : Type → Type} [Monad m] (hash : List UInt8 → m (List UInt8))

/-- **The program as the verifier's code**: each operation is the transcript's. -/
def run : KP α → KM m α
  | ret a => pure a
  | fail => failure
  | absorb s k => do Terminal.absorb s; k.run
  | draw k => do let b ← drawByte hash; (k b).run
  | read n k => do let v ← readBase n; (k v).run
  | commit k => do let v ← readRoot; (k v).run
  | opening root h i pre k => do
    let o ← nextOpening
    need (pre o.leafData)
    verifyPath hash root h i o
    (k o.leafData).run
  | consumed k => do Terminal.consumed; k.run

/-- Running a sequence is the sequence of the runs. -/
theorem run_bind [LawfulMonad m] (p : KP α) (f : α → KP β) :
    (p.bind f).run hash = p.run hash >>= fun a => (f a).run hash := by
  induction p with
  | ret a => simp [bind, run]
  | fail => simp [bind, run]
  | absorb s k ih => simp [bind, run, ih]
  | draw k ih => simp [bind, run, ih]
  | read n k ih => simp [bind, run, ih]
  | commit k ih => simp [bind, run, ih]
  | opening root h i pre k ih => simp [bind, run, ih]
  | consumed k ih => simp [bind, run, ih]

end Run

theorem bind_ret (p : KP α) : p.bind ret = p := by
  induction p <;> simp [bind, *]

theorem bind_assoc (p : KP α) (f : α → KP β) (g : β → KP γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p <;> simp [bind, *]

/-- The roots committed so far. -/
abbrev _root_.ZkLeanVM.Terminal.KRoots : Type := List F → Prop

/-- **A program opens committed roots alone**, and `Q` holds of what it returns and the roots
committed then: from the roots `R` committed, a commitment adds its root, an opening needs its
root. -/
def wp : KP α → (α → KRoots → Prop) → KRoots → Prop
  | ret a, Q, R => Q a R
  | fail, _, _ => True
  | absorb _ k, Q, R => k.wp Q R
  | draw k, Q, R => ∀ b, (k b).wp Q R
  | read _ k, Q, R => ∀ v, (k v).wp Q R
  | commit k, Q, R => ∀ v, (k v).wp Q fun r => R r ∨ r = v
  | opening root _ _ _ k, Q, R => R root ∧ ∀ leaf, (k leaf).wp Q R
  | consumed k, Q, R => k.wp Q R

theorem wp_mono {Q Q' : α → KRoots → Prop} (h : ∀ a R, Q a R → Q' a R) :
    ∀ (p : KP α) (R : KRoots), p.wp Q R → p.wp Q' R := by
  intro p
  induction p with
  | ret a => exact fun R hp => h a R hp
  | fail => exact fun _ _ => trivial
  | absorb c k ih => exact fun R hp => ih R hp
  | draw k ih => exact fun R hp b => ih b R (hp b)
  | read n k ih => exact fun R hp v => ih v R (hp v)
  | commit k ih => exact fun R hp v => ih v _ (hp v)
  | opening root lh i pre k ih => exact fun R hp => ⟨hp.1, fun leaf => ih leaf R (hp.2 leaf)⟩
  | consumed k ih => exact fun R hp => ih R hp

theorem wp_bind (p : KP α) (f : α → KP β) (Q : β → KRoots → Prop) :
    ∀ R : KRoots, (p.bind f).wp Q R ↔ p.wp (fun a R' => (f a).wp Q R') R := by
  induction p with
  | ret a => exact fun R => Iff.rfl
  | fail => exact fun R => Iff.rfl
  | absorb c k ih => exact fun R => ih R
  | draw k ih => exact fun R => forall_congr' fun b => ih b R
  | read n k ih => exact fun R => forall_congr' fun v => ih v R
  | commit k ih => exact fun R => forall_congr' fun v => ih v _
  | opening root lh i pre k ih =>
    exact fun R => and_congr Iff.rfl (forall_congr' fun leaf => ih leaf R)
  | consumed k ih => exact fun R => ih R

instance : LawfulMonad KP := LawfulMonad.mk'
  (id_map := fun x => bind_ret x)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc)

instance : Alternative KP where
  failure := fail
  orElse p _ := p

end KP

/-! ## The transcript's operations, as programs -/

/-- Rejects unless `condition`. -/
def needP (condition : Bool) : KP Unit := if condition then pure () else failure

/-- Absorbs elements. -/
def absorbP (scalars : List F) : KP Unit := .absorb scalars (.ret ())

/-- A byte of the digest. -/
def drawByteP : KP UInt8 := .draw .ret

/-- Reads `n` elements of the proof, absorbed. -/
def readBaseP (n : ℕ) : KP (List F) := .read n .ret

/-- Reads a root of the proof, absorbed. -/
def readRootP : KP (List F) := .commit .ret

/-- The next opening of the proof, its leaf tested, then checked against a root: the leaf. -/
def openingP (root : List F) (logHeight index : ℕ) (pre : List F → Bool) : KP (List F) :=
  .opening root logHeight index pre .ret

/-- The proof was read whole. -/
def consumedP : KP Unit := .consumed (.ret ())

/-! ## The program as a public-coin protocol -/

/-- An event of an interactive run. -/
inductive KEv where
  /-- The prover sent `values`. -/
  | read (values : List F)
  /-- The prover committed `word` under `root`. -/
  | commit (root : List F) (word : Word)
  /-- The chain's next digest. -/
  | digest (bytes : List UInt8)

/-- The word first committed under `root` in a history. -/
def kwordOf (h : List KEv) (root : List F) : Option Word :=
  h.findSome? fun
    | .commit r w => if r = root then some w else none
    | _ => none

/-- The leaf an opening is answered with: the word committed under the root, at the height and
index. -/
def kanswer (h : List KEv) (root : List F) (logHeight index : ℕ) : Option (List F) :=
  (kwordOf h root).bind fun w => w logHeight index

/-- **The digest being read**: its bytes, and how many are left. -/
structure Buf where
  out : List UInt8
  rem : ℕ

/-- No byte left: the next one drawn is of a new digest. -/
def Buf.empty : Buf := ⟨[], 0⟩

/-- A digest, as its 32 bytes' values. -/
abbrev Digest : Type := Fin 32 → Fin 256

/-- A digest's bytes. -/
def Digest.bytes (D : Digest) : List UInt8 := List.ofFn fun i => UInt8.ofNat (D i).val

/-- **The escape probability**, for the bound `ε` and the bad endings `B`: from the history `h`
at the program `p`, the bytes left of the last digest being `b`'s, the probability over the
digests to come that the run accepts on a bad history, or reaches a move of the prover that is
not doomed: one some message of which is followed by challenges that escape with probability
more than `ε`. An opening is answered from the words of `h`; an opening of a root not committed,
and a rejection, escape nothing. -/
noncomputable def kesc (ε : ℚ) (B : List KEv → Prop) : List KEv → KP Bool → Buf → ℚ
  | h, .ret true, _ => open Classical in if B h then 1 else 0
  | _, .ret false, _ => 0
  | _, .fail, _ => 0
  | h, .absorb s k, b => kesc ε B h k (if s.isEmpty then b else Buf.empty)
  | h, .draw k, b =>
    if b.rem = 0 then
      (∑ D : Digest, kesc ε B (h ++ [KEv.digest D.bytes]) (k (D.bytes.getD 31 0)) ⟨D.bytes, 31⟩)
        / (256 : ℚ) ^ 32
    else kesc ε B h (k (b.out.getD (b.rem - 1) 0)) ⟨b.out, b.rem - 1⟩
  | h, .read 0 k, b => kesc ε B h (k []) b
  | h, .read (n + 1) k, _ => open Classical in
    if ∀ values : List F, values.length = n + 1 →
      kesc ε B (h ++ [KEv.read values]) (k values) Buf.empty ≤ ε then 0 else 1
  | h, .commit k, _ => open Classical in
    if ∀ (root : List F) (word : Word), root.length = 8 → (decode240 root).isSome →
      kesc ε B (h ++ [KEv.commit root word]) (k root) Buf.empty ≤ ε then 0 else 1
  | h, .opening root lh i pre k, b =>
    match kanswer h root lh i with
    | some leaf => if pre leaf then kesc ε B h (k leaf) b else 0
    | none => 0
  | h, .consumed k, b => kesc ε B h k b

/-- **A program is doomed from a history**: it escapes with probability at most `ε`. A program
doomed from the empty history is what a round-by-round argument certifies: from every doomed
move of the prover, every message is followed by doomed challenges. -/
def KDoomed (ε : ℚ) (B : List KEv → Prop) (h : List KEv) (p : KP Bool) : Prop :=
  kesc ε B h p Buf.empty ≤ ε

/-- The roots a history commits. -/
def kcommitted (h : List KEv) : KRoots := fun r => (kwordOf h r).isSome

theorem kcommitted_nil : kcommitted [] = fun _ => False := by
  funext r
  simp [kcommitted, kwordOf]

theorem kcommitted_read (h : List KEv) (values : List F) :
    kcommitted (h ++ [KEv.read values]) = kcommitted h := by
  funext r
  simp [kcommitted, kwordOf, List.findSome?_append]

theorem kcommitted_digest (h : List KEv) (bytes : List UInt8) :
    kcommitted (h ++ [KEv.digest bytes]) = kcommitted h := by
  funext r
  simp [kcommitted, kwordOf, List.findSome?_append]

theorem kcommitted_commit (h : List KEv) (root : List F) (word : Word) :
    kcommitted (h ++ [KEv.commit root word]) = fun r => kcommitted h r ∨ r = root := by
  funext r
  by_cases hr : root = r
  · subst hr
    simp [kcommitted, kwordOf, List.findSome?_append]
  · simp [kcommitted, kwordOf, List.findSome?_append, hr, Ne.symm hr]

/-- The word a history holds under a root was committed under it. -/
theorem kwordOf_mem {h : List KEv} {root : List F} {w : Word} (hw : kwordOf h root = some w) :
    KEv.commit root w ∈ h := by
  obtain ⟨ev, hev, hsome⟩ := List.exists_of_findSome?_eq_some hw
  cases ev with
  | read values => simp at hsome
  | digest bytes => simp at hsome
  | commit r w' =>
    by_cases hr : r = root
    · simp only [hr, ↓reduceIte, Option.some.injEq] at hsome
      rw [← hsome, ← hr]
      exact hev
    · simp [hr] at hsome

end ZkLeanVM.Terminal
