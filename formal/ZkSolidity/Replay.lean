module

public import Batteries.Control.Lemmas
public import ZkSolidity.Input

@[expose] public section

/-!
# Replaying a successful batch verifier run with individual Merkle paths

A batch consumes a prefix of the byte stream. It also records one path for every
query, including repeats. Recording a path leaves the challenger untouched.
The suffix in `Sim` is arbitrary so a later call may supply the next paths.
-/

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

abbrev Hash := List UInt8 → List UInt8

def hashK (hash : Hash) : List UInt8 → Id (List UInt8) := fun bytes => pure (hash bytes)

structure State where
  tr : KState
  bytes : List UInt8

abbrev Action (α : Type) := StateT State Option α

variable {α β : Type}

def runK (p : KM Id α) (s : KState) : Option (α × KState) := (p.run s).run

theorem runK_bind (p : KM Id α) (f : α → KM Id β) (s : KState) :
    runK (p >>= f) s = (runK p s).bind fun (a, t) => runK (f a) t := by
  unfold runK
  rw [StateT.run_bind, OptionT.run_bind]
  cases (p.run s).run <;> rfl

theorem runK_pure (a : α) (s : KState) : runK (pure a) s = some (a, s) := rfl

theorem runK_check (c : Bool) (s : KState) :
    runK (need c) s = if c then some ((), s) else none := by
  cases c <;> simp [runK, need] <;> rfl

def expect (c : Bool) : Action Unit := if c then pure () else failure

theorem run_expect (c : Bool) (s : State) :
    (expect c).run s = if c then some ((), s) else none := by cases c <;> simp [expect] <;> rfl

def Sim (p : Action α) (q : KM Id α) : Prop :=
  ∀ ⦃s a t⦄, p.run s = some (a, t) →
    ∃ paths, t.tr.openings = s.tr.openings ++ paths ∧
      ∀ tail, runK q {s.tr with openings := paths ++ tail} =
        some (a, {t.tr with openings := tail})

theorem run_bind {p : Action α} {f : α → Action β} {s t : State} {b : β} :
    (p >>= f).run s = some (b, t) ↔ ∃ a u, p.run s = some (a, u) ∧ (f a).run u = some (b, t) := by
  rw [StateT.run_bind]
  exact ⟨fun h => by
    obtain ⟨⟨a, u⟩, ha, hb⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨a, u, ha, hb⟩,
    fun ⟨a, u, ha, hb⟩ => Option.bind_eq_some_iff.mpr ⟨(a, u), ha, hb⟩⟩

namespace Sim

theorem pure (a : α) : Sim (Pure.pure a) (Pure.pure a) := by
  intro s b t run
  change some (a, s) = some (b, t) at run
  cases run
  exact ⟨[], by simp, fun _ => rfl⟩

theorem failure (q : KM Id α) : Sim (Alternative.failure : Action α) q := by
  intro s a t run
  rw [StateT.run_failure] at run
  cases run

theorem bind' {p : Action α} {q : KM Id α} {f : α → Action β} {g : α → KM Id β}
    (step : Sim p q)
    (next : ∀ {s a u}, p.run s = some (a, u) → Sim (f a) (g a)) :
    Sim (p >>= f) (q >>= g) := by
  intro s b t run
  obtain ⟨a, u, hs, hu⟩ := run_bind.mp run
  obtain ⟨xs, ex, hx⟩ := step hs
  obtain ⟨ys, ey, hy⟩ := next hs hu
  refine ⟨xs ++ ys, by rw [ey, ex, List.append_assoc], fun tail => ?_⟩
  rw [List.append_assoc, runK_bind, hx]
  exact hy tail

theorem bind {p : Action α} {q : KM Id α} {f : α → Action β} {g : α → KM Id β}
    (step : Sim p q) (next : ∀ a, Sim (f a) (g a)) :
    Sim (p >>= f) (q >>= g) :=
  step.bind' fun _ => next _

theorem requireLeft (c : Bool) {p : Action α} {q : KM Id α} (h : c = true → Sim p q) :
    Sim (expect c >>= fun _ => p) q := by
  cases c with
  | false => intro s a t e; rw [StateT.run_bind, run_expect] at e; cases e
  | true => exact h rfl

theorem requireRight {c : Bool} {p : Action α} {q : KM Id α} (hc : c = true) (h : Sim p q) :
    Sim p (need c >>= fun _ => q) := by
  subst c
  rw [need, ite_eq_left rfl, pure_bind]
  exact h

theorem requireBoth (c : Bool) {p : Action α} {q : KM Id α} (h : c = true → Sim p q) :
    Sim (expect c >>= fun _ => p) (need c >>= fun _ => q) :=
  requireLeft c fun hc => requireRight hc (h hc)

theorem check (c : Bool) : Sim (expect c) (need c) := by
  cases c
  · exact failure _
  · exact pure ()

theorem mapM {δ : Type} (xs : List δ) {p : δ → Action α} {q : δ → KM Id α}
    (h : ∀ x, Sim (p x) (q x)) : Sim (xs.mapM p) (xs.mapM q) := by
  induction xs with
  | nil => exact pure []
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (h x).bind fun x => ih.bind fun ys => pure (x :: ys)

theorem loop {δ : Type} (xs : List δ) (initial : α)
    {p : δ → α → Action (ForInStep α)} {q : δ → α → KM Id (ForInStep α)}
    (h : ∀ x, x ∈ xs → ∀ a, Sim (p x a) (q x a)) :
    Sim (forIn xs initial p) (forIn xs initial q) := by
  induction xs generalizing initial with
  | nil =>
    rw [List.forIn_nil, List.forIn_nil]
    exact pure _
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    apply (h x (by simp) initial).bind
    rintro (a | a)
    · exact pure _
    · exact ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem range (n : Nat) (initial : α)
    {p : Nat → α → Action (ForInStep α)} {q : Nat → α → KM Id (ForInStep α)}
    (h : ∀ i, i < n → ∀ a, Sim (p i a) (q i a)) :
    Sim (forIn [0:n] initial p) (forIn [0:n] initial q) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  apply loop
  intro i hi
  apply h
  simpa [Std.Legacy.Range.size] using hi

/-- A Solidity call may return a different representation of the reference result. -/
theorem bindAs {σ : Type} (convert : σ → α)
    {p : Action σ} {q : KM Id α} {f : σ → Action β} {g : α → KM Id β}
    (step : Sim (p >>= fun v => Pure.pure (convert v)) q)
    (next : ∀ a, Sim (f a) (g (convert a))) :
    Sim (p >>= f) (q >>= g) := by
  intro s b t run
  obtain ⟨a, u, hs, hu⟩ := run_bind.mp run
  obtain ⟨xs, ex, hx⟩ := step (s := s) (a := convert a) (t := u)
    (run_bind.mpr ⟨a, u, hs, rfl⟩)
  obtain ⟨ys, ey, hy⟩ := next a hu
  refine ⟨xs ++ ys, by rw [ey, ex, List.append_assoc], fun tail => ?_⟩
  rw [List.append_assoc, runK_bind, hx]
  exact hy tail

/-- A loop reading its dimensions from a schedule can be replayed by one that
updates them after every round. The representation may depend on the index. -/
theorem rounds {σ : Type} (n : Nat) (convert : Nat → σ → α)
    (p : σ → Nat → Action σ) (q : Nat → α → KM Id (ForInStep α)) (init : σ)
    (h : ∀ i, i < n → ∀ s, Sim (p s i >>= fun t => Pure.pure (.yield (convert (i+1) t)))
      (q i (convert i s))) :
    Sim ((List.range n).foldlM p init >>= fun s => Pure.pure (convert n s))
      (forIn [0:n] (convert 0 init) q) := by
  suffices aux : ∀ left i, i + left = n → ∀ s,
      Sim ((List.range' i left).foldlM p s >>= fun t => Pure.pure (convert n t))
        (forIn (List.range' i left) (convert i s) q) by
    simpa only [List.range_eq_range', Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] using
      aux n 0 (Nat.zero_add _) init
  intro left
  induction left with
  | zero =>
    intro i hi s
    subst n
    rw [List.range'_zero, List.foldlM_nil, pure_bind, List.forIn_nil]
    exact pure _
  | succ left ih =>
    intro i hi s
    rw [List.range'_succ, List.foldlM_cons, bind_assoc, List.forIn_cons]
    apply bindAs (fun t => ForInStep.yield (convert (i+1) t)) (h i (by omega) s)
    exact ih (i+1) (by omega)

end Sim


end ZkSolidity
