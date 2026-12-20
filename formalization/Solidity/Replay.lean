module

public import LeanVM.Terminal.Pure

@[expose] public section

/-!
# Replaying a successful batch verifier run with individual Merkle paths

A batch consumes a prefix of the byte stream. It also records one path for every
query, including repeats. Recording a path leaves the challenger untouched.
The suffix in `Replays` is arbitrary so a later call may supply the next paths.
-/

namespace Solidity

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Terminal

abbrev Hash := List UInt8 → List UInt8

def hashK (hash : Hash) : List UInt8 → Id (List UInt8) := fun bytes => pure (hash bytes)

structure State where
  tr : KState
  bytes : List UInt8

abbrev Action (α : Type) := StateT State Option α

variable {α β : Type}

def expect (c : Bool) : Action Unit := if c then pure () else failure

theorem run_bind_iff {σ : Type} {p : StateT σ Option α} {f : α → StateT σ Option β}
    {s t : σ} {b : β} :
    (p >>= f).run s = some (b, t) ↔ ∃ a u, p.run s = some (a, u) ∧ (f a).run u = some (b, t) := by
  rw [StateT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists]

theorem run_guard {σ α : Type} {c : Bool} {p : StateT σ Option α} {s t : σ} {v : α}
    (h : (do guard c; p).run s = some (v, t)) : c = true ∧ p.run s = some (v, t) := by
  cases c
  · rw [StateT.run_bind] at h
    simp only [guard, Bool.false_eq_true, ↓reduceIte, StateT.run_failure] at h
    cases h
  · exact ⟨rfl, h⟩

def Replays (p : Action α) (q : KM Id α) : Prop :=
  ∀ ⦃s a t⦄, p.run s = some (a, t) →
    ∃ paths, t.tr.openings = s.tr.openings ++ paths ∧
      ∀ tail, runK q {s.tr with openings := paths ++ tail} =
        some (a, {t.tr with openings := tail})

namespace Replays

theorem pure (a : α) : Replays (Pure.pure a) (Pure.pure a) := by
  intro s b t run
  change some (a, s) = some (b, t) at run
  cases run
  exact ⟨[], by simp, fun _ => rfl⟩

theorem failure (q : KM Id α) : Replays (Alternative.failure : Action α) q := by
  intro s a t run
  rw [StateT.run_failure] at run
  cases run

theorem bindOfRun {p : Action α} {q : KM Id α} {f : α → Action β} {g : α → KM Id β}
    (step : Replays p q)
    (next : ∀ {s a u}, p.run s = some (a, u) → Replays (f a) (g a)) :
    Replays (p >>= f) (q >>= g) := by
  intro s b t run
  obtain ⟨a, u, hs, hu⟩ := run_bind_iff.mp run
  obtain ⟨xs, ex, hx⟩ := step hs
  obtain ⟨ys, ey, hy⟩ := next hs hu
  refine ⟨xs ++ ys, by rw [ey, ex, List.append_assoc], fun tail => ?_⟩
  rw [List.append_assoc, runK_bind, hx]
  exact hy tail

theorem bind {p : Action α} {q : KM Id α} {f : α → Action β} {g : α → KM Id β}
    (step : Replays p q) (next : ∀ a, Replays (f a) (g a)) :
    Replays (p >>= f) (q >>= g) :=
  step.bindOfRun fun _ => next _

theorem sourceGuard (c : Bool) {p : Action α} {q : KM Id α} (h : c = true → Replays p q) :
    Replays (expect c >>= fun _ => p) q := by
  intro s a t run
  obtain ⟨hc, next⟩ := run_guard run
  exact h hc next

theorem terminalGuard {c : Bool} {p : Action α} {q : KM Id α} (hc : c = true) (h : Replays p q) :
    Replays p (need c >>= fun _ => q) := by
  subst c
  rw [need, ite_eq_left rfl, pure_bind]
  exact h

theorem check (c : Bool) : Replays (expect c) (need c) := by
  cases c
  · exact failure _
  · exact pure ()

theorem mapM {δ : Type} (xs : List δ) {p : δ → Action α} {q : δ → KM Id α}
    (h : ∀ x ∈ xs, Replays (p x) (q x)) : Replays (xs.mapM p) (xs.mapM q) := by
  induction xs with
  | nil => exact pure []
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    have rest := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    exact (h x List.mem_cons_self).bind fun y => rest.bind fun ys => pure (y :: ys)

theorem loop {δ : Type} (xs : List δ) (initial : α)
    {p : δ → α → Action (ForInStep α)} {q : δ → α → KM Id (ForInStep α)}
    (h : ∀ x, x ∈ xs → ∀ a, Replays (p x a) (q x a)) :
    Replays (forIn xs initial p) (forIn xs initial q) := by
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
    (h : ∀ i, i < n → ∀ a, Replays (p i a) (q i a)) :
    Replays (forIn [0:n] initial p) (forIn [0:n] initial q) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  apply loop
  intro i hi
  apply h
  simpa [Std.Legacy.Range.size] using hi

/-- A Solidity call may return a different representation of the reference result. -/
theorem bindAs {σ : Type} (convert : σ → α)
    {p : Action σ} {q : KM Id α} {f : σ → Action β} {g : α → KM Id β}
    (step : Replays (p >>= fun v => Pure.pure (convert v)) q)
    (next : ∀ a, Replays (f a) (g (convert a))) :
    Replays (p >>= f) (q >>= g) := by
  intro s b t run
  obtain ⟨a, u, hs, hu⟩ := run_bind_iff.mp run
  obtain ⟨xs, ex, hx⟩ := step (s := s) (a := convert a) (t := u)
    (run_bind_iff.mpr ⟨a, u, hs, rfl⟩)
  obtain ⟨ys, ey, hy⟩ := next a hu
  refine ⟨xs ++ ys, by rw [ey, ex, List.append_assoc], fun tail => ?_⟩
  rw [List.append_assoc, runK_bind, hx]
  exact hy tail

/-- A loop reading its dimensions from a schedule can be replayed by one that
updates them after every round. The representation may depend on the index. -/
theorem foldlM_forIn {σ : Type} (n : Nat) (convert : Nat → σ → α)
    (p : σ → Nat → Action σ) (q : Nat → α → KM Id (ForInStep α)) (init : σ)
    (h : ∀ i, i < n → ∀ s, Replays (p s i >>= fun t => Pure.pure (.yield (convert (i+1) t)))
      (q i (convert i s))) :
    Replays ((List.range n).foldlM p init >>= fun s => Pure.pure (convert n s))
      (forIn [0:n] (convert 0 init) q) := by
  suffices aux : ∀ left i, i + left = n → ∀ s,
      Replays ((List.range' i left).foldlM p s >>= fun t => Pure.pure (convert n t))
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

end Replays

end Solidity
