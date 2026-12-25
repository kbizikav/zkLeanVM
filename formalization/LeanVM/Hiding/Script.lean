module

public import LeanVM.Hiding.Programming
public import LeanVM.Hiding.Shown

@[expose] public section

/-!
# The prover's script, step by step on given rates

A prover keeps the rate the sponge last showed (`Pr`): the verifier's challenges are read from it.
Its steps are those of the verifier, mirrored: an absorbed chunk is a message (`absorbT`), a
duplex is a message of zeros, proof of work is `Cmd.grind` followed by a duplex.

On given states (`skelWith`), a script runs step by step: its first part either stops, or ends
with a value, the events and steps so far, and the states left (`skelOut`), and the rest runs
from there (`skelWith_bind`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

variable {α β γ : Type}

/-! ## Running a script in parts -/

/-- Where the first part of a run on given states leaves off. -/
inductive Out (α : Type) where
  | stop (h : List Event) (st : List Step)
  | go (a : α) (h : List Event) (us : List PoseidonState) (st : List Step)

/-- Steps before those of an outcome. -/
def Out.after (st' : List Step) : Out α → Out α
  | .stop h st => .stop h (st' ++ st)
  | .go a h us st => .go a h us (st' ++ st)

/-- The run on the states `us`, up to the end of `t`. -/
def skelOut : Talk α → List Event → List PoseidonState → Comp (Out α)
  | .pure a, h, us => pure (.go a h us [])
  | .query (.call q) k, h, us => .query q fun x => skelOut (k x) h us
  | .query (.send _) _, h, [] => pure (.stop h [])
  | .query (.send c) k, h, v :: us =>
      skelOut (k (rateS v)) (h ++ [.sent c (rateS v)]) us >>= fun o =>
        pure (o.after [(c, rateS v, true)])
  | .query (.grind bits) k, h, us =>
      let r := searchL bits 0 (us.take P)
      r.1.elim (pure (.stop h r.2)) fun n =>
        skelOut (k n) (h ++ [.ground n]) (us.drop P) >>= fun o => pure (o.after r.2)
  | .query (.note x) k, h, us => skelOut (k ()) (h ++ [.noted x]) us

/-- The rest of a run, from where its first part leaves off. -/
def Out.rest (g : α → Talk β) : Out α → Comp (List Event × List Step)
  | .stop h st => pure (h, st)
  | .go a h us st => skelWith (g a) h us >>= fun r => pure (r.1, st ++ r.2)

theorem rest_after (g : α → Talk β) (st' : List Step) (o : Out α) :
    (o.after st').rest g = o.rest g >>= fun r => pure (r.1, st' ++ r.2) := by
  cases o with
  | stop h st => simp only [Out.after, Out.rest, pure_bind]
  | go a h us st =>
    simp only [Out.after, Out.rest, bind_assoc, pure_bind, List.append_assoc]

/-- **A run on given states, in two parts.** -/
theorem skelWith_bind (t : Talk α) (g : α → Talk β) :
    ∀ h us, skelWith (t >>= g) h us = skelOut t h us >>= Out.rest g := by
  induction t with
  | pure a =>
    intro h us
    show skelWith (g a) h us = pure (Out.go a h us []) >>= Out.rest g
    simp only [pure_bind, Out.rest, List.nil_append, Prod.mk.eta, bind_pure]
  | query cmd k ih =>
    intro h us
    cases cmd with
    | call q =>
      show Free.query q (fun x => skelWith (k x >>= g) h us) = Free.query q (fun x => skelOut (k x) h us) >>= _
      simp only [ih]
      rfl
    | send c =>
      cases us with
      | nil => rfl
      | cons v us =>
        show skelWith (k (rateS v) >>= g) _ us >>= _ = (skelOut (k (rateS v)) _ us >>= _) >>= _
        simp only [ih, bind_assoc, pure_bind, rest_after, List.singleton_append]
    | grind bits =>
      show (searchL bits 0 (us.take P)).1.elim _ _ = (searchL bits 0 (us.take P)).1.elim _ _ >>= _
      cases (searchL bits 0 (us.take P)).1 with
      | none => simp only [Option.elim, pure_bind, Out.rest]
      | some n =>
        simp only [Option.elim, bind_assoc, pure_bind, rest_after]
        have := ih n (h ++ [Event.ground n]) (us.drop P)
        rw [← bind_assoc, ← this]
        rfl
    | note x =>
      show skelWith (k () >>= g) _ us = skelOut (k ()) _ us >>= _
      exact ih () _ us

/-- The next part of a run, from where its first part leaves off. -/
def Out.next (g : α → Talk β) : Out α → Comp (Out β)
  | .stop h st => pure (.stop h st)
  | .go a h us st => skelOut (g a) h us >>= fun o => pure (o.after st)

theorem after_after (st st' : List Step) (o : Out α) : (o.after st').after st = o.after (st ++ st') := by
  cases o <;> simp [Out.after]

theorem next_after (g : α → Talk β) (st' : List Step) (o : Out α) :
    (o.after st').next g = o.next g >>= fun o' => pure (o'.after st') := by
  cases o with
  | stop h st => simp only [Out.after, Out.next, pure_bind]
  | go a h us st =>
    show (skelOut (g a) h us >>= fun o => pure (o.after (st' ++ st)))
      = (skelOut (g a) h us >>= fun o => pure (o.after st)) >>= fun o' => pure (o'.after st')
    simp only [bind_assoc, pure_bind, after_after]

/-- **The first part of a run, in two parts.** -/
theorem skelOut_bind (t : Talk α) (g : α → Talk β) :
    ∀ h us, skelOut (t >>= g) h us = skelOut t h us >>= Out.next g := by
  induction t with
  | pure a =>
    intro h us
    show skelOut (g a) h us = pure (Out.go a h us []) >>= Out.next g
    simp only [pure_bind, Out.next]
    conv_lhs => rw [← bind_pure (skelOut (g a) h us)]
    congr 1
    funext o
    cases o <;> simp [Out.after]
  | query cmd k ih =>
    intro h us
    cases cmd with
    | call q =>
      show Free.query q (fun x => skelOut (k x >>= g) h us) = Free.query q (fun x => skelOut (k x) h us) >>= _
      simp only [ih]
      rfl
    | send c =>
      cases us with
      | nil => rfl
      | cons v us =>
        show skelOut (k (rateS v) >>= g) _ us >>= _ = (skelOut (k (rateS v)) _ us >>= _) >>= _
        simp only [ih, bind_assoc, pure_bind, next_after]
    | grind bits =>
      show (searchL bits 0 (us.take P)).1.elim _ _ = (searchL bits 0 (us.take P)).1.elim _ _ >>= _
      cases (searchL bits 0 (us.take P)).1 with
      | none => simp only [Option.elim, pure_bind, Out.next]
      | some n =>
        simp only [Option.elim, bind_assoc, pure_bind, next_after]
        have := ih n (h ++ [Event.ground n]) (us.drop P)
        rw [← bind_assoc, ← this]
        rfl
    | note x =>
      show skelOut (k () >>= g) _ us = skelOut (k ()) _ us >>= _
      exact ih () _ us

/-! ## The prover's steps -/

/-- A prover's script: it keeps the rate the sponge last showed. -/
abbrev Pr := StateT Half Talk

/-- One command of the prover. -/
def cmdT (c : Cmd) : Pr c.Answer := StateT.lift (Free.query c Free.pure)

/-- A chunk absorbed, the permutation, and the rate it shows. -/
def absorbT (chunk : List F) : Pr Unit := do
  let y ← cmdT (.send (toHalf (pad8 chunk)))
  set y

/-- Elements absorbed by chunks of eight, the last padded with zeros (`readPadded`,
`observeMany`). -/
def readT (xs : List F) : Pr Unit := (chunks8 xs).forM absorbT

/-- Zeros absorbed (`duplex`). -/
def duplexT : Pr Unit := absorbT (List.replicate rate 0)

/-- Proof of work, then a duplex (`checkPowGrinding`). -/
def grindT (bits : ℕ) : Pr Unit :=
  if bits = 0 then pure () else do
    let _ ← cmdT (.grind bits)
    duplexT

/-- What a run on given states leaves when a script's part ends with a value. -/
def Goes (p : Pr α) (r : Half) (h : List Event) (us : List PoseidonState) (a : α) (r' : Half)
    (h' : List Event) (us' : List PoseidonState) (st : List Step) : Prop :=
  skelOut (p.run r) h us = pure (.go (a, r') h' us' st)

theorem goes_pure (a : α) (r : Half) (h : List Event) (us : List PoseidonState) :
    Goes (pure a : Pr α) r h us a r h us [] := rfl

theorem goes_bind {p : Pr α} {f : α → Pr β} {r r' r'' : Half} {h h' h'' : List Event}
    {us us' us'' : List PoseidonState} {a : α} {b : β} {st st' : List Step}
    (hp : Goes p r h us a r' h' us' st) (hf : Goes (f a) r' h' us' b r'' h'' us'' st') :
    Goes (p >>= f) r h us b r'' h'' us'' (st ++ st') := by
  unfold Goes at *
  rw [StateT.run_bind, skelOut_bind, hp, pure_bind]
  show skelOut ((f a).run r') h' us' >>= _ = _
  rw [hf, pure_bind]
  rfl

theorem goes_absorb (c : List F) (r : Half) (h : List Event) (v : PoseidonState)
    (us : List PoseidonState) :
    Goes (absorbT c) r h (v :: us) () (rateS v) (h ++ [.sent (toHalf (pad8 c)) (rateS v)]) us
      [(toHalf (pad8 c), rateS v, true)] := rfl

/-- The events of chunks absorbed on the states `vs`. -/
def sendsOf (cs : List (List F)) (vs : List PoseidonState) : List Event :=
  List.zipWith (fun c v => .sent (toHalf (pad8 c)) (rateS v)) cs vs

/-- Their steps. -/
def stepsOf (cs : List (List F)) (vs : List PoseidonState) : List Step :=
  List.zipWith (fun c v => (toHalf (pad8 c), rateS v, true)) cs vs

/-- The rate after absorbs on the states `vs`, `r` if none. -/
def lastRate (r : Half) (vs : List PoseidonState) : Half := (vs.getLast?.map rateS).getD r

theorem sendsOf_cons (c : List F) (cs : List (List F)) (v : PoseidonState) (vs : List PoseidonState) :
    sendsOf (c :: cs) (v :: vs) = .sent (toHalf (pad8 c)) (rateS v) :: sendsOf cs vs := rfl

theorem stepsOf_cons (c : List F) (cs : List (List F)) (v : PoseidonState) (vs : List PoseidonState) :
    stepsOf (c :: cs) (v :: vs) = (toHalf (pad8 c), rateS v, true) :: stepsOf cs vs := rfl

theorem sendsOf_append : ∀ (cs cs' : List (List F)) (vs : List PoseidonState),
    cs.length ≤ vs.length → sendsOf (cs ++ cs') vs = sendsOf cs vs ++ sendsOf cs' (vs.drop cs.length)
  | [], cs', vs, _ => by simp [sendsOf]
  | c :: cs, cs', v :: vs, h => by
    rw [List.cons_append, sendsOf_cons, sendsOf_cons, sendsOf_append cs cs' vs (by simp at h; omega)]
    rfl
  | _ :: _, _, [], h => by simp at h

theorem stepsOf_append : ∀ (cs cs' : List (List F)) (vs : List PoseidonState),
    cs.length ≤ vs.length → stepsOf (cs ++ cs') vs = stepsOf cs vs ++ stepsOf cs' (vs.drop cs.length)
  | [], cs', vs, _ => by simp [stepsOf]
  | c :: cs, cs', v :: vs, h => by
    rw [List.cons_append, stepsOf_cons, stepsOf_cons, stepsOf_append cs cs' vs (by simp at h; omega)]
    rfl
  | _ :: _, _, [], h => by simp at h

theorem lastRate_cons (r : Half) (v : PoseidonState) (vs : List PoseidonState) :
    lastRate r (v :: vs) = lastRate (rateS v) vs := by
  unfold lastRate
  cases ht : vs.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp ht]
    rfl
  | some w =>
    rw [List.getLast?_cons, ht]
    rfl

theorem lastRate_append (r : Half) (vs : List PoseidonState) (v : PoseidonState) :
    lastRate r (vs ++ [v]) = rateS v := by
  simp [lastRate]

theorem goes_forM : ∀ (cs : List (List F)) (r : Half) (h : List Event) (us : List PoseidonState),
    cs.length ≤ us.length →
    Goes (cs.forM absorbT) r h us () (lastRate r (us.take cs.length)) (h ++ sendsOf cs us)
      (us.drop cs.length) (stepsOf cs us)
  | [], r, h, us, _ => by
    simp only [List.length_nil, List.take_zero, lastRate, List.getLast?_nil,
      Option.map_none, Option.getD_none, sendsOf, stepsOf, List.zipWith_nil_left, List.append_nil,
      List.drop_zero]
    exact goes_pure () r h us
  | c :: cs, r, h, v :: us, hl => by
    change Goes (absorbT c >>= fun _ => cs.forM absorbT) _ _ _ _ _ _ _ _
    have h1 := goes_absorb c r h v us
    have h2 := goes_forM cs (rateS v) (h ++ [.sent (toHalf (pad8 c)) (rateS v)]) us
      (by simp only [List.length_cons] at hl; omega)
    have := goes_bind (f := fun _ => cs.forM absorbT) h1 h2
    rw [List.length_cons, List.take_succ_cons, lastRate_cons, List.drop_succ_cons, sendsOf_cons,
      stepsOf_cons]
    simpa only [List.append_assoc, List.singleton_append] using this
  | _ :: _, _, _, [], hl => by simp at hl

theorem goes_read (xs : List F) (r : Half) (h : List Event) (us : List PoseidonState)
    (hl : (chunks8 xs).length ≤ us.length) :
    Goes (readT xs) r h us () (lastRate r (us.take (chunks8 xs).length))
      (h ++ sendsOf (chunks8 xs) us) (us.drop (chunks8 xs).length) (stepsOf (chunks8 xs) us) :=
  goes_forM _ r h us hl

theorem goes_duplex (r : Half) (h : List Event) (v : PoseidonState) (us : List PoseidonState) :
    Goes duplexT r h (v :: us) () (rateS v) (h ++ sendsOf [List.replicate rate 0] [v]) us
      (stepsOf [List.replicate rate 0] [v]) := goes_absorb _ r h v us

theorem goes_then {p : Pr α} {r r' : Half} {h h' : List Event} {us us' : List PoseidonState}
    {a : α} {st : List Step} (hp : Goes p r h us a r' h' us' st) (g : α → β) :
    Goes (p >>= fun x => pure (g x)) r h us (g a) r' h' us' st := by
  have := goes_bind (f := fun x => (pure (g x) : Pr β)) hp (goes_pure (g a) r' h' us')
  rwa [List.append_nil] at this

theorem goes_grind {bits : ℕ} (hb : bits ≠ 0) (r : Half) (h : List Event) {us : List PoseidonState}
    {n : ℕ} (hs : (searchL bits 0 (us.take P)).1 = some n) {v : PoseidonState}
    {us' : List PoseidonState} (hd : us.drop P = v :: us') :
    Goes (grindT bits) r h us () (rateS v)
      (h ++ [.ground n] ++ sendsOf [List.replicate rate 0] [v]) us'
      ((searchL bits 0 (us.take P)).2 ++ stepsOf [List.replicate rate 0] [v]) := by
  have h1 : Goes (cmdT (.grind bits)) r h us n r (h ++ [.ground n]) (us.drop P)
      (searchL bits 0 (us.take P)).2 := by
    unfold Goes
    show (searchL bits 0 (us.take P)).1.elim _ _ = _
    rw [hs]
    show (pure (Out.go (n, r) (h ++ [Event.ground n]) (us.drop P) []) : Comp _) >>= _ = _
    rw [pure_bind]
    simp only [Out.after, List.append_nil]
  rw [hd] at h1
  unfold grindT
  simp only [hb, ↓reduceIte]
  exact goes_bind (f := fun _ => duplexT) h1 (goes_duplex r _ v us')

end LeanVM.Hiding
