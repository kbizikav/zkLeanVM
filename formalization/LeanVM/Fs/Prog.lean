module

public import LeanVM.Run
public import LeanVMStatement.Verifier.Merkle

@[expose] public section

/-!
# The verifier as a program of transcript operations

The statement's verifier is monadic code over a state (`VerifierM`). The Fiat-Shamir argument
reads it twice: as that code, run on a proof with a permutation, and as a public-coin protocol
in which the prover sends field elements and trees and the verifier draws its challenges. Both
readings need the verifier as a tree of the transcript's operations: `VP`, with `VP.run` its
reading as the statement's code. The trees form a monad, so a verifier is written as a program the
way the statement writes it (`requireP`, `observeP`, `sampleRateP`, `readPaddedP`, `rootP`,
`openingP`).

* `absorb`: the sponge absorbs a chunk the verifier knows, of 8 elements (`observe`; `duplex`
  absorbs zeros);
* `sample`: the rate, once per permutation (`sampleRate`);
* `peek`: the rate's first element (the proof of work's test);
* `read`: elements of the proof, absorbed (`readPadded`);
* `commit`: a Merkle root of the proof, absorbed (`readPadded 8`);
* `opening`: the next opening of the proof, tested on its leaf, then against a root
  (`nextMerkleOpening`, `merkleVerifyPath`): the leaf;
* `consumed`: the proof was read whole (`fullyConsumed`).
-/

namespace LeanVM.Fs

open LeanVMStatement LeanVMStatement.Verifier

variable {α β γ : Type}

/-- A chunk as the sponge absorbs it: 8 elements. -/
def pad8 (c : List F) : List F := (c ++ List.replicate 8 0).take 8

theorem pad8_of_length {c : List F} (h : c.length = 8) : pad8 c = c := by
  unfold pad8
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem pad8_length (c : List F) : (pad8 c).length = 8 := by
  simp [pad8]

/-- **A verifier's program**: a tree of the transcript's operations. -/
inductive VP (α : Type) : Type where
  | ret (a : α) : VP α
  | fail : VP α
  | absorb (chunk : List F) (k : VP α) : VP α
  | sample (k : List F → VP α) : VP α
  | peek (k : F → VP α) : VP α
  | read (n : ℕ) (k : List F → VP α) : VP α
  | commit (k : List F → VP α) : VP α
  | opening (root : List F) (logHeight index : ℕ) (pre : List F → Bool) (k : List F → VP α) : VP α
  | consumed (k : VP α) : VP α

namespace VP

/-- Sequencing. -/
def bind : VP α → (α → VP β) → VP β
  | ret a, f => f a
  | fail, _ => fail
  | absorb c k, f => absorb c (k.bind f)
  | sample k, f => sample fun r => (k r).bind f
  | peek k, f => peek fun r => (k r).bind f
  | read n k, f => read n fun r => (k r).bind f
  | commit k, f => commit fun r => (k r).bind f
  | opening root h i pre k, f => opening root h i pre fun r => (k r).bind f
  | consumed k, f => consumed (k.bind f)

instance : Monad VP where
  pure := ret
  bind := bind

@[simp] theorem pure_eq (a : α) : (pure a : VP α) = ret a := rfl

@[simp] theorem bind_eq (p : VP α) (f : α → VP β) : p >>= f = p.bind f := rfl

section Run

variable {m : Type → Type} [Monad m] (π : List F → m (List F))

/-- **The program as the statement's code**: each operation is the transcript's. -/
def run : VP α → VerifierM m α
  | ret a => pure a
  | fail => failure
  | absorb c k => do observe π (pad8 c); k.run
  | sample k => do let r ← sampleRate; (k r).run
  | peek k => do let s ← get; (k (s.sponge.getD capacity 0)).run
  | read n k => do let v ← readPadded π n; (k v).run
  | commit k => do let v ← readPadded π 8; (k v).run
  | opening root h i pre k => do
    let o ← nextMerkleOpening
    require (pre o.leafData)
    merkleVerifyPath π root h i o
    (k o.leafData).run
  | consumed k => do fullyConsumed; k.run

theorem failure_bind [LawfulMonad m] (f : α → VerifierM m β) :
    (failure : VerifierM m α) >>= f = failure := by
  apply StateT.ext
  intro s
  simp [StateT.run_failure]

/-- Running a sequence is the sequence of the runs. -/
theorem run_bind [LawfulMonad m] (p : VP α) (f : α → VP β) :
    (p.bind f).run π = p.run π >>= fun a => (f a).run π := by
  induction p with
  | ret a => simp [bind, run]
  | fail => simp [bind, run]
  | absorb c k ih => simp [bind, run, ih]
  | sample k ih => simp [bind, run, ih]
  | peek k ih => simp [bind, run, ih]
  | read n k ih => simp [bind, run, ih]
  | commit k ih => simp [bind, run, ih]
  | opening root h i pre k ih => simp [bind, run, ih]
  | consumed k ih => simp [bind, run, ih]

end Run

end VP

/-! ## The programs form a monad -/

namespace VP

theorem bind_ret (p : VP α) : p.bind ret = p := by
  induction p <;> simp [bind, *]

theorem bind_assoc (p : VP α) (f : α → VP β) (g : β → VP γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p <;> simp [bind, *]

instance : LawfulMonad VP := LawfulMonad.mk'
  (id_map := fun x => bind_ret x)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc)

instance : Alternative VP where
  failure := fail
  orElse p _ := p

end VP

/-! ## The transcript's operations, as programs -/

/-- Rejects unless `condition`. -/
def requireP (condition : Bool) : VP Unit := if condition then pure () else failure

/-- Absorbs 8 elements. -/
def observeP (chunk : List F) : VP Unit := .absorb chunk (.ret ())

/-- Permutes with a zero rate. -/
def duplexP : VP Unit := observeP (List.replicate rate 0)

/-- The rate, once per permutation. -/
def sampleRateP : VP (List F) := .sample .ret

/-- The rate's first element, not drawn. -/
def peekP : VP F := .peek .ret

/-- Reads `n` elements of the proof, absorbed. -/
def readPaddedP (n : ℕ) : VP (List F) := .read n .ret

/-- Reads a Merkle root of the proof, absorbed. -/
def rootP : VP (List F) := .commit .ret

/-- The next opening of the proof, its leaf tested, then checked against a root: the leaf. -/
def openingP (root : List F) (logHeight index : ℕ) (pre : List F → Bool) : VP (List F) :=
  .opening root logHeight index pre .ret

/-- The proof was read whole. -/
def fullyConsumedP : VP Unit := .consumed (.ret ())

end LeanVM.Fs
