module

public import LeanVM.Hiding.Seg
public import LeanVM.ZeroKnowledge.Security

@[expose] public section

/-!
# The masked argument's messages and challenges, in the verifier's order

The argument's view (`Piop.View`) is sent as `zkArgumentP` reads it: each line's coefficients,
its challenge, its values; each sumcheck's mask sum and rounds, every round's constant restored
from the running claim as `Batch.replay` does. A duplex comes where the verifier duplexes. The
challenges read are those the verifier samples.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge

namespace Seg

/-- One extension challenge (`sampleEFP`). -/
def ef : Seg EF := (efs 1).bind fun l => ret (l.headD 0)

/-- `n` extension elements (`nextEFsP`). -/
def sendEFs (n : ℕ) (xs : List EF) : Seg Unit := send (5 * n) (xs.flatMap EF.toList)

/-- Segments in turn, their reads in a list. -/
def seq {α : Type} : List (Seg α) → Seg (List α)
  | [] => ret []
  | s :: ss => s.bind fun a => (seq ss).bind fun as => ret (a :: as)

/-- A line (`lineP`): the coefficients, the challenge, the values. -/
def line {n d : ℕ} (m : Line.Coins n d EF) : Seg EF :=
  (sendEFs d (List.ofFn m.2)).bind fun _ => ef.bind fun t =>
    (sendEFs n (List.ofFn m.1)).bind fun _ => ret t

/-- Proof of work of `bits` bits (`checkPowGrindingP`), none for none. -/
def grind (bits : ℕ) : Seg Unit := if bits = 0 then ret () else act (.grind bits)

/-- Sumcheck rounds of degree `d` from the claim `target` (`verifySumcheckP`): each round's
coefficients, the constant restored, proof of work, and its challenge. -/
def rounds (d bits : ℕ) : List (List EF) → EF → Seg (List EF)
  | [], _ => ret []
  | tail :: rest, target =>
    let coeffs := Batch.restore target tail
    (sendEFs (d + 1) coeffs).bind fun _ => (grind bits).bind fun _ => ef.bind fun x =>
      (rounds d bits rest (evalUnivariate coeffs x)).bind fun xs => ret (x :: xs)

/-- A masked sumcheck (`zkSumcheckP`): a duplex, its multiplier, the mask sum, the rounds. -/
def batch {n d : ℕ} (m : Batch.View n d) : Seg (EF × List EF) :=
  (act .dup).bind fun _ => ef.bind fun eps => (sendEFs 1 [m.2]).bind fun _ =>
    (rounds d 0 (List.ofFn fun j => List.ofFn (m.1 j)) m.2).bind fun xs => ret (eps, xs)

/-- What a GKR layer reads: its multiplier, the sumcheck's, its point, the line's challenge, and
the next point's last coordinate. -/
abbrev LayerDraws := EF × EF × List EF × EF × EF

def layer {n : ℕ} (m : Batch.View n 3 × Line.Coins 4 2 EF) : Seg LayerDraws :=
  (act .dup).bind fun _ => ef.bind fun alpha => (batch m.1).bind fun ep =>
    (line m.2).bind fun t => ef.bind fun beta => ret (alpha, ep.1, ep.2, t, beta)

/-- What the argument reads after the buses' challenges. -/
structure ArgDraws where
  top : EF
  topPoint : List EF
  layers : List LayerDraws
  alpha : EF
  eps : EF
  point : List EF
  last : EF
  memory : List EF
  eta : EF

/-- The argument (`zkArgumentP`) on its view. -/
def argument {s : Piop.Shape} (v : Piop.View s) : Seg ArgDraws :=
  (line v.1).bind fun top => (efs 5).bind fun topPoint =>
  (seq ((List.finRange s.layers).map fun i => layer (v.2.1 i))).bind fun ls =>
  (seq ((List.ofFn v.2.2.1).map fun x => sendEFs 1 [x])).bind fun _ =>
  ef.bind fun alpha => (batch v.2.2.2.1).bind fun ep => (line v.2.2.2.2).bind fun last =>
  (efs 3).bind fun memory => (act .dup).bind fun _ => ef.bind fun eta =>
  ret ⟨top, topPoint, ls, alpha, ep.1, ep.2, last, memory, eta⟩

end Seg

theorem same_rounds (d bits : ℕ) : ∀ (ts ts' : List (List EF)) (target target' : EF),
    ts.length = ts'.length → Same (Seg.rounds d bits ts target) (Seg.rounds d bits ts' target')
  | [], [], _, _, _ => Same.refl _
  | _ :: ts, _ :: ts', _, _, h => (same_send _ _ _).bind fun _ => (Same.refl _).bind fun _ =>
      (Same.refl _).bind fun _ => (same_rounds d bits ts ts' _ _ (by simpa using h)).bind fun _ =>
        Same.refl _

theorem same_line {n d : ℕ} (m m' : Line.Coins n d EF) : Same (Seg.line m) (Seg.line m') :=
  (same_send _ _ _).bind fun _ => (Same.refl _).bind fun _ => (same_send _ _ _).bind fun _ =>
    Same.refl _

theorem same_batch {n d : ℕ} (m m' : Batch.View n d) : Same (Seg.batch m) (Seg.batch m') :=
  (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (same_send _ _ _).bind fun _ =>
    (same_rounds _ _ _ _ _ _ (by simp)).bind fun _ => Same.refl _

theorem same_layer {n : ℕ} (m m' : Batch.View n 3 × Line.Coins 4 2 EF) :
    Same (Seg.layer m) (Seg.layer m') :=
  (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (same_batch _ _).bind fun _ =>
    (same_line _ _).bind fun _ => (Same.refl _).bind fun _ => Same.refl _

theorem same_seq {α : Type} : ∀ (ss ss' : List (Seg α)), List.Forall₂ Same ss ss' →
    Same (Seg.seq ss) (Seg.seq ss')
  | [], [], _ => Same.refl _
  | _ :: ss, _ :: ss', .cons h hs => h.bind fun _ => (same_seq ss ss' hs).bind fun _ => Same.refl _

theorem same_argument {s : Piop.Shape} (v v' : Piop.View s) :
    Same (Seg.argument v) (Seg.argument v') := by
  unfold Seg.argument
  refine (same_line _ _).bind fun _ => (Same.refl _).bind fun _ => ?_
  refine (same_seq _ _ ?_).bind fun _ => ?_
  · simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun i _ => same_layer _ _
  refine (same_seq _ _ ?_).bind fun _ => ?_
  · rw [List.forall₂_iff_get]
    exact ⟨by simp, fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_map]; exact same_send _ _ _⟩
  exact (Same.refl _).bind fun _ => (same_batch _ _).bind fun _ => (same_line _ _).bind fun _ =>
    (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => Same.refl _

end LeanVM.Hiding

namespace LeanVM.Hiding
open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge

theorem full_ef : Full Seg.ef := (full_efs 1).bind' (fun _ => rfl) fun _ => full_ret _

theorem full_sendEFs (n : ℕ) (xs : List EF) : Full (Seg.sendEFs n xs) := full_send _ _

theorem seq_pat {α : Type} : ∀ (ss : List (Seg α)), (Seg.seq ss).pat = (ss.map Seg.pat).flatten
  | [] => rfl
  | s :: ss => by simp [Seg.seq, Seg.bind, seq_pat ss, Seg.ret]

theorem full_seq {α : Type} : ∀ (ss : List (Seg α)), (∀ s ∈ ss, Full s) → Full (Seg.seq ss)
  | [], _ => full_ret _
  | s :: ss, h => (h s (by simp)).bind' (fun _ => rfl) fun _ =>
      (full_seq ss fun s hs => h s (by simp [hs])).bind' (fun _ => rfl) fun _ => full_ret _

theorem full_line {n d : ℕ} (m : Line.Coins n d EF) : Full (Seg.line m) :=
  (full_sendEFs _ _).bind' (fun _ => rfl) fun _ => full_ef.bind' (fun _ => rfl) fun _ =>
    (full_sendEFs _ _).bind' (fun _ => rfl) fun _ => full_ret _

theorem full_grind (bits : ℕ) : Full (Seg.grind bits) := by
  unfold Seg.grind; split
  · exact full_ret _
  · exact full_act _

theorem rounds_pat (d bits : ℕ) : ∀ (ts : List (List EF)) (target target' : EF),
    (Seg.rounds d bits ts target).pat = (Seg.rounds d bits ts target').pat
  | [], _, _ => rfl
  | _ :: ts, _, _ => by
    simp only [Seg.rounds, Seg.bind, Seg.sendEFs, Seg.send, Seg.ret, rounds_pat d bits ts _ (0 : EF)]

theorem full_rounds (d bits : ℕ) : ∀ (ts : List (List EF)) (target : EF),
    Full (Seg.rounds d bits ts target)
  | [], _ => full_ret _
  | ts :: rest, target => (full_sendEFs _ _).bind' (fun _ => rfl) fun _ =>
      (full_grind _).bind' (fun _ => rfl) fun _ =>
      full_ef.bind' (fun _ => by simp only [Seg.bind, rounds_pat d bits rest _ 0]; rfl) fun _ =>
        (full_rounds d bits rest _).bind' (fun _ => rfl) fun _ => full_ret _

theorem full_batch {n d : ℕ} (m : Batch.View n d) : Full (Seg.batch m) :=
  (full_act _).bind' (fun _ => rfl) fun _ => full_ef.bind' (fun _ => rfl) fun _ =>
    (full_sendEFs _ _).bind' (fun _ => rfl) fun _ => (full_rounds _ _ _ _).bind' (fun _ => rfl)
      fun _ => full_ret _

theorem full_layer {n : ℕ} (m : Batch.View n 3 × Line.Coins 4 2 EF) : Full (Seg.layer m) :=
  (full_act _).bind' (fun _ => rfl) fun _ => full_ef.bind' (fun _ => rfl) fun _ =>
    (full_batch _).bind' (fun _ => rfl) fun _ => (full_line _).bind' (fun _ => rfl) fun _ =>
      full_ef.bind' (fun _ => rfl) fun _ => full_ret _

theorem full_argument {s : Piop.Shape} (v : Piop.View s) : Full (Seg.argument v) := by
  unfold Seg.argument
  refine (full_line _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_efs _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_seq _ ?_).bind' (fun _ => rfl) fun _ => ?_
  · simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact full_layer _
  refine (full_seq _ ?_).bind' (fun _ => rfl) fun _ => ?_
  · simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact full_sendEFs _ _
  refine full_ef.bind' (fun _ => rfl) fun _ => ?_
  refine (full_batch _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_line _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_efs _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_act _).bind' (fun _ => rfl) fun _ => ?_
  exact full_ef.bind' (fun _ => rfl) fun _ => full_ret _

end LeanVM.Hiding
