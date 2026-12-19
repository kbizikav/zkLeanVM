module

public import ZkLeanVM.Terminal.Transcript
public import Batteries.Control.Lemmas

@[expose] public section

/-! # Running the terminal transcript with a deterministic hash -/

namespace ZkLeanVM.Terminal

variable {α β : Type}

/-- Both contract models replay a successful step with the same terminal state. -/
def runK (x : KM Id α) (s : KState) : Option (α × KState) := (x.run s).run

theorem runK_pure (a : α) (s : KState) : runK (pure a) s = some (a, s) := rfl

theorem runK_get (s : KState) : runK get s = some (s, s) := rfl

theorem runK_set (s' s : KState) : runK (set s') s = some (PUnit.unit, s') := rfl

theorem runK_modify (f : KState → KState) (s : KState) :
    runK (modify f) s = some (PUnit.unit, f s) := rfl

theorem runK_failure (s : KState) : runK (failure : KM Id α) s = none := by
  simp only [runK, StateT.run_failure, OptionT.run_failure]
  rfl

theorem runK_need (c : Bool) (s : KState) :
    runK (need c) s = if c then some ((), s) else none := by
  cases c
  · exact runK_failure s
  · exact runK_pure () s

theorem runK_bind (x : KM Id α) (f : α → KM Id β) (s : KState) :
    runK (x >>= f) s = (runK x s).bind fun p => runK (f p.1) p.2 := by
  unfold runK
  rw [StateT.run_bind, OptionT.run_bind]
  cases (x.run s).run <;> rfl

theorem runK_bind_some {x : KM Id α} {f : α → KM Id β} {s : KState} {r : β × KState}
    (h : runK (x >>= f) s = some r) :
    ∃ a t, runK x s = some (a, t) ∧ runK (f a) t = some r := by
  rw [runK_bind] at h
  obtain ⟨⟨a, t⟩, hx, hf⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, t, hx, hf⟩

theorem runK_map (f : α → β) (x : KM Id α) (s : KState) :
    runK (f <$> x) s = (runK x s).map fun p => (f p.1, p.2) := by
  rw [← bind_pure_comp, runK_bind]
  cases runK x s <;> rfl

end ZkLeanVM.Terminal
