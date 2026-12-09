module

public import ZkLeanVM.Run
public import ZkStatement.Verifier.Merkle

@[expose] public section

/-!
# The verifier as a program of transcript operations

The statement's verifier is monadic code over a state (`VerifierM`). The Fiat-Shamir argument
reads it twice: as that code, run on a proof with a permutation, and as a public-coin protocol
in which the prover sends field elements and trees and the verifier draws its challenges. Both
readings need the verifier as a tree of the transcript's operations: `VP`, with `VP.run` its
reading as the statement's code. A computation of the statement is such a tree if it is built
from the transcript's operations alone (`Reif`).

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

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier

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

/-! ## Computations that are programs -/

/-- **A computation of the statement is a program**: for every monad and permutation, it is one
tree's reading. -/
def Reif (x : (m : Type → Type) → [Monad m] → (List F → m (List F)) → VerifierM m α) : Prop :=
  ∃ P : VP α, ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (π : List F → m (List F)),
    x m π = P.run π

namespace Reif

theorem pure (a : α) : Reif fun m _ _ => (Pure.pure a : VerifierM m α) :=
  ⟨.ret a, fun _ _ _ _ => rfl⟩

theorem failure : Reif fun m _ _ => (Alternative.failure : VerifierM m α) :=
  ⟨.fail, fun _ _ _ _ => rfl⟩

theorem bind {x : (m : Type → Type) → [Monad m] → (List F → m (List F)) → VerifierM m α}
    {f : α → (m : Type → Type) → [Monad m] → (List F → m (List F)) → VerifierM m β}
    (hx : Reif x) (hf : ∀ a, Reif (f a)) : Reif fun m _ π => x m π >>= fun a => f a m π := by
  obtain ⟨P, hP⟩ := hx
  choose Q hQ using hf
  refine ⟨P.bind Q, fun m _ _ π => ?_⟩
  show x m π >>= (fun a => f a m π) = _
  rw [VP.run_bind, hP]
  exact congrArg _ (funext fun a => hQ a m π)

theorem require (c : Bool) : Reif fun m _ _ => (Verifier.require c : VerifierM m Unit) := by
  unfold Verifier.require
  split
  · exact pure ()
  · exact failure

theorem observe (chunk : List F) (h : chunk.length = 8) :
    Reif fun _ _ π => Verifier.observe π chunk :=
  ⟨.absorb chunk (.ret ()), fun _ _ _ π => by simp [VP.run, pad8_of_length h]⟩

theorem sampleRate : Reif fun m _ _ => (Verifier.sampleRate : VerifierM m (List F)) :=
  ⟨.sample .ret, fun _ _ _ π => by simp [VP.run]⟩

theorem readPadded (n : ℕ) : Reif fun _ _ π => Verifier.readPadded π n :=
  ⟨.read n .ret, fun _ _ _ π => by simp [VP.run]⟩

theorem fullyConsumed : Reif fun m _ _ => (Verifier.fullyConsumed : VerifierM m Unit) :=
  ⟨.consumed (.ret ()), fun _ _ _ π => by simp [VP.run]⟩

end Reif

end ZkLeanVM.Fs
