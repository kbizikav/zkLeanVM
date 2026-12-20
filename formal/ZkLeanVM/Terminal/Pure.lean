module

public import ZkLeanVM.Terminal.Transcript
public import Batteries.Control.Lemmas

@[expose] public section

/-! # Running the terminal transcript with a deterministic hash -/

namespace ZkLeanVM.Terminal

variable {α β : Type}

def runK (x : KM Id α) (s : KState) : Option (α × KState) := (x.run s).run

theorem runK_pure (a : α) (s : KState) : runK (pure a) s = some (a, s) := rfl

theorem runK_get (s : KState) : runK get s = some (s, s) := rfl

theorem runK_set (s' s : KState) : runK (set s') s = some (PUnit.unit, s') := rfl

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

end ZkLeanVM.Terminal
