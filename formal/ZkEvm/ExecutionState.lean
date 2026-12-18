module

public import ZkEvm.ExecutionTerms

@[expose] public section

/-! The three cache entries and the selected arithmetic flags survive each emitted constraint. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


variable {xs out : List EF} {u l : List Word} {M : Machine}

structure ExecRegs (m : Machine) (xs : List EF) (l : List Word) : Prop where
  len : 376 ≤ l.length
  ptr : l.getD 329 0 = m.load 64#256
  flags : l.getD 331 0 = airFlags m
  values : l.getD 332 0 = airOperands m
  add : l.getD 346 0 = packed (addSelector xs)
  deref : l.getD 347 0 = packed (derefProduct xs)

theorem ExecRegs.kept (r : ExecRegs m xs l) (hu : 376 ≤ u.length)
    (same : ∀ j, j < 348 → u.getD j 0 = l.getD j 0) : ExecRegs m xs u :=
  ⟨hu, (same _ (by decide)).trans r.ptr, (same _ (by decide)).trans r.flags,
    (same _ (by decide)).trans r.values, (same _ (by decide)).trans r.add,
    (same _ (by decide)).trans r.deref⟩

structure ExecState (m M : Machine) (xs out : List EF) : Prop where
  mem : AirSt m M (out.map packed)
  cache : AirCache m M xs 3

theorem ExecState.push (s : ExecState m M xs out) (w : EF) (room : out.length < 14) :
    ExecState m (emitConstraint M (m.load 64#256) (packed w)) xs (out ++ [w]) := by
  obtain ⟨a, k⟩ := s.mem.emit (packed w) (by rwa [List.length_map])
  refine ⟨?_, s.cache.kept s.mem k⟩
  rw [List.map_append]
  exact a

theorem AirCache.second (c : AirCache m M xs 3) :
    M.load (airOperands m + 32#256) = packed (operand xs 1) := c.values 1 (by decide)

theorem AirCache.third (c : AirCache m M xs 3) :
    M.load (airOperands m + 64#256) = packed (operand xs 2) := c.values 2 (by decide)

end ZkEvm
