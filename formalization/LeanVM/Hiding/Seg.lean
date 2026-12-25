module

public import LeanVM.Hiding.Sched

@[expose] public section

/-!
# Moves on a schedule, written in order

A segment is a piece of a schedule, the moves on it given all its challenges, and what it reads
from them. Segments in turn (`bind`) split the challenges between them; when each segment's
moves are fixed by the challenges before them and the schedule of the next segment does not
depend on what the first read, the moves of the whole are too (`Full.bind`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

/-- A schedule, the moves on its challenges, and what is read from them. -/
structure Seg (α : Type) where
  pat : List Slot
  mv : List Half → List Move
  val : List Half → α

variable {α β : Type}

namespace Seg

def ret (a : α) : Seg α := ⟨[], fun _ => [], fun _ => a⟩

/-- Two segments in turn: the second chosen by what the first read. Its schedule is read off
the second for any challenges, so it must not depend on them. -/
def bind (s : Seg α) (f : α → Seg β) : Seg β :=
  let d := draws s.pat
  ⟨s.pat ++ (f (s.val (List.replicate d default))).pat,
   fun R => s.mv (R.take d) ++ (f (s.val (R.take d))).mv (R.drop d),
   fun R => (f (s.val (R.take d))).val (R.drop d)⟩

instance : Monad Seg where
  pure := ret
  bind := bind

/-- One move. -/
def act (x : Move) : Seg Unit := ⟨[.act x.cost], fun _ => [x], fun _ => ()⟩

/-- One challenge: the rate. -/
def draw : Seg Half := ⟨[.draw], fun _ => [], fun R => R.headD default⟩

end Seg

/-- The moves of a segment fill its schedule, each fixed by the challenges before it. -/
def Full (s : Seg α) : Prop := Causal s.pat s.mv ∧ ∀ R, (s.mv R).length = acts s.pat

theorem acts_append : ∀ p q : List Slot, acts (p ++ q) = acts p + acts q
  | [], _ => by simp [acts]
  | .draw :: p, q => by simp [acts, acts_append p q]
  | .act _ :: p, q => by simp [acts, acts_append p q]; omega

theorem full_ret (a : α) : Full (Seg.ret a) := ⟨fun _ => rfl, fun _ => rfl⟩

theorem full_act (x : Move) : Full (Seg.act x) :=
  ⟨.inr ⟨x, rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

theorem full_draw : Full Seg.draw := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- **Segments in turn fill the schedule** when the second's schedule is fixed. -/
theorem Seg.mv_bind (s : Seg α) (f : α → Seg β) (R : List Half) :
    (s.bind f).mv R = s.mv (R.take (draws s.pat)) ++
      (f (s.val (R.take (draws s.pat)))).mv (R.drop (draws s.pat)) := rfl

theorem Seg.val_bind (s : Seg α) (f : α → Seg β) (R : List Half) :
    (s.bind f).val R = (f (s.val (R.take (draws s.pat)))).val (R.drop (draws s.pat)) := rfl

theorem Full.bind {s : Seg α} {f : α → Seg β} {p : List Slot} (hs : Full s)
    (hp : ∀ a, (f a).pat = p) (hf : ∀ a, Full (f a)) : Full (s.bind f) := by
  have hc := causal_append (p₂ := p) s.pat s.mv (fun R₁ R₂ => (f (s.val R₁)).mv R₂) hs.1 hs.2
    fun R₁ => hp (s.val R₁) ▸ (hf (s.val R₁)).1
  refine ⟨by simpa only [Seg.bind, hp] using hc, fun R => ?_⟩
  simp only [Seg.bind, List.length_append, hs.2, (hf _).2, hp, acts_append]

namespace Seg

/-- `n` rates, a duplex between two (`sampleRatesP`). -/
def rates : ℕ → Seg (List F)
  | 0 => ret []
  | 1 => draw.bind fun r => ret (List.ofFn r)
  | n + 2 => (rates (n + 1)).bind fun first => (act .dup).bind fun _ => draw.bind fun r =>
      ret (first ++ List.ofFn r)

/-- `n` extension challenges: the first `5 n` elements of as many rates as hold them
(`sampleEFsP`). -/
def efs (n : ℕ) : Seg (List EF) :=
  (rates ((5 * n + rate - 1) / rate)).bind fun flat => ret (embedEF (flat.take (5 * n)))

end Seg

theorem full_rates : ∀ n, Full (Seg.rates n)
  | 0 => full_ret _
  | 1 => full_draw.bind (fun _ => rfl) fun _ => full_ret _
  | n + 2 => (full_rates (n + 1)).bind (p := [.act 1, .draw]) (fun _ => rfl) fun _ =>
      (full_act _).bind (fun _ => rfl) fun _ => full_draw.bind (fun _ => rfl) fun _ => full_ret _

theorem full_efs (n : ℕ) : Full (Seg.efs n) :=
  (full_rates _).bind (fun _ => rfl) fun _ => full_ret _

theorem chunks8_length_congr : ∀ (xs ys : List F), xs.length = ys.length →
    (chunks8 xs).length = (chunks8 ys).length := by
  intro xs
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    intro ys hy
    conv_lhs => rw [chunks8]
    conv_rhs => rw [chunks8]
    by_cases hx : xs.length ≤ rate
    · have hy' : ys.length ≤ rate := by omega
      simp only [hx, hy', dite_true]
      have : xs.isEmpty = ys.isEmpty := by
        cases xs <;> cases ys <;> first | rfl | (simp only [List.length_nil, List.length_cons] at hy h; omega)
      rw [this]; split <;> rfl
    · have hy' : ¬ ys.length ≤ rate := by omega
      simp only [hx, hy', dite_false, List.length_cons]
      exact congrArg (· + 1) (ih _ (by simp [rate] at hx ⊢; omega) _ rfl _ (by simp; omega))

/-- `xs` cut or padded with zeros to `n` elements. -/
def fitTo (n : ℕ) (xs : List F) : List F := (xs ++ List.replicate n 0).take n

theorem fitTo_length (n : ℕ) (xs : List F) : (fitTo n xs).length = n := by
  simp [fitTo]

namespace Seg

/-- A message of `n` elements: its slot depends on `n` alone. -/
def send (n : ℕ) (m : List F) : Seg Unit :=
  ⟨[.act (chunks8 (List.replicate n 0)).length], fun _ => [.send (fitTo n m)], fun _ => ()⟩

end Seg

theorem full_send (n : ℕ) (m : List F) : Full (Seg.send n m) :=
  ⟨.inr ⟨.send (fitTo n m), chunks8_length_congr _ _ (by rw [fitTo_length, List.length_replicate]),
    fun _ => rfl, fun _ => rfl⟩,
    fun _ => rfl⟩

/-- `Full.bind`, the second's schedule read off any one of its choices. -/
theorem Full.bind' {α β : Type} {s : Seg α} {f : α → Seg β} (hs : Full s)
    (hp : ∀ a, (f a).pat = (f (s.val (List.replicate (draws s.pat) default))).pat)
    (hf : ∀ a, Full (f a)) : Full (s.bind f) :=
  hs.bind hp hf

/-- Segments in turn whose second may stop: the moves stay fixed by the challenges before them. -/
theorem causal_bind {α β : Type} {s : Seg α} {f : α → Seg β} (hs : Full s)
    (hp : ∀ a, (f a).pat = (f (s.val (List.replicate (draws s.pat) default))).pat)
    (hf : ∀ a, Causal (f a).pat (f a).mv) : Causal (s.bind f).pat (s.bind f).mv := by
  have hc := causal_append (p₂ := (f (s.val (List.replicate (draws s.pat) default))).pat) s.pat s.mv
    (fun R₁ R₂ => (f (s.val R₁)).mv R₂) hs.1 hs.2 fun R₁ => hp (s.val R₁) ▸ hf (s.val R₁)
  simpa only [Seg.bind] using hc

/-- **A segment stops** where `ok` fails on what came before; it then makes no more moves. -/
theorem causal_guard {s : Seg α} (hs : Full s) (ok : Bool) :
    Causal s.pat fun R => if ok then s.mv R else [] := by
  cases ok
  · exact causal_nil s.pat
  · exact hs.1

/-! ## Segments that draw alike -/

/-- Two segments on one schedule that read the same from the challenges, whatever they send. -/
def Same {α : Type} (s t : Seg α) : Prop := s.pat = t.pat ∧ s.val = t.val

theorem Same.refl {α : Type} (s : Seg α) : Same s s := ⟨rfl, rfl⟩

theorem Same.bind {α β : Type} {s s' : Seg α} {f f' : α → Seg β} (hs : Same s s')
    (hf : ∀ a, Same (f a) (f' a)) : Same (s.bind f) (s'.bind f') := by
  obtain ⟨hp, hv⟩ := hs
  refine ⟨?_, ?_⟩
  · simp only [Seg.bind, hp, hv, (hf _).1]
  · funext R; simp only [Seg.bind, hp, hv, (hf _).2]

theorem same_act {x x' : Move} (h : x.cost = x'.cost) : Same (Seg.act x) (Seg.act x') :=
  ⟨by simp [Seg.act, h], rfl⟩

theorem same_send (n : ℕ) (m m' : List F) : Same (Seg.send n m) (Seg.send n m') := ⟨rfl, rfl⟩

/-! ## Rows put into the trees of a line of moves -/

/-- The rows of leaves `0, 1, …` as a tree of height `h` holds them: `2 ^ h` rows of `w`
elements. -/
def fitRows (w h : ℕ) (row : ℕ → List F) : List (List F) :=
  (List.range (2 ^ h)).map fun j => fitTo w (row j)

/-- The moves with the rows of tree `c` and of those after it read from `A`, by tree and leaf. -/
def withRows (A : ℕ → ℕ → List F) : ℕ → List Move → List Move
  | _, [] => []
  | c, .commit _ k n h :: ms => .commit (fitRows (8 * (n + 1) - k) h (A c)) k n h :: withRows A (c + 1) ms
  | c, x :: ms => x :: withRows A c ms

theorem reveals_withRows (A : ℕ → ℕ → List F) :
    ∀ (c : ℕ) (ms : List Move), reveals (withRows A c ms) = reveals ms
  | _, [] => rfl
  | c, .commit .. :: ms => by simp only [withRows, reveals, reveals_withRows A (c + 1) ms]
  | c, .send _ :: ms => by simp only [withRows, reveals, reveals_withRows A c ms]
  | c, .dup :: ms => by simp only [withRows, reveals, reveals_withRows A c ms]
  | c, .grind _ :: ms => by simp only [withRows, reveals, reveals_withRows A c ms]
  | c, .reveal _ _ :: ms => by simp only [withRows, reveals, reveals_withRows A c ms]

theorem fitRows_getD (w h : ℕ) {row row' : ℕ → List F} {j : ℕ} (hj : row j = row' j) :
    (fitRows w h row).getD j [] = (fitRows w h row').getD j [] := by
  simp only [fitRows, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hj' : j < 2 ^ h
  · rw [List.getElem?_range hj']; simp only [Option.map_some, Option.getD_some, hj]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- **Moves agree with themselves on other rows** that are the same at every leaf opened. -/
theorem agree_withRows (A B : ℕ → ℕ → List F) : ∀ (c : ℕ) (ms : List Move),
    (∀ t j, (t, j) ∈ reveals ms → A t j = B t j) →
    Agree c (withRows A c ms) (withRows B c ms)
  | _, [], _ => trivial
  | c, .commit _ k n h :: ms, hr => by
    refine ⟨rfl, rfl, rfl, by simp [fitRows], fun j hj => ?_, agree_withRows A B (c + 1) ms hr⟩
    by_cases hm : (c, j) ∈ reveals ms
    · exact fitRows_getD _ _ (hr c j hm)
    · exfalso
      simp only [opened, reveals_withRows, List.getD_eq_getElem?_getD, List.getElem?_map] at hj
      by_cases hj' : j < (fitRows (8 * (n + 1) - k) h (A c)).length
      · rw [List.getElem?_range hj'] at hj
        simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at hj
        exact hm hj
      · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)] at hj
        simp at hj
  | c, .send _ :: ms, hr => ⟨rfl, id, agree_withRows A B c ms hr⟩
  | c, .dup :: ms, hr => ⟨rfl, id, agree_withRows A B c ms hr⟩
  | c, .grind _ :: ms, hr => ⟨rfl, id, agree_withRows A B c ms hr⟩
  | c, .reveal i j :: ms, hr =>
    ⟨rfl, id, agree_withRows A B c ms fun t j' h => hr t j' (by simp [reveals, h])⟩

end LeanVM.Hiding
