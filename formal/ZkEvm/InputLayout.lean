module

public import ZkEvm.InputFrame

@[expose] public section

/-! Layout pointers into the read-only arguments and four scalar fields. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


structure ConsLayout (env : Env) (m : Machine) : Prop where
  heights : m.load (headSlot env 0) = 2176#256
  order : m.load (headSlot env 32) = 2336#256
  helperOffsets : m.load (headSlot env 64) = 2496#256
  tableOffsets : m.load (headSlot env 96) = 2656#256
  maximum : m.load (headSlot env 128) = cdw env 580
  memoryLog : m.load (headSlot env 160) = cdw env 612
  bytecodeLog : m.load (headSlot env 192) = cdw env 644
  varCount : m.load (headSlot env 224) = cdw env 676

theorem ConsLayout.kept {m' : Machine} (a : ConsLayout env m)
    (h : ∀ i, i + 32 ≤ 256 → m'.load (headSlot env i) = m.load (headSlot env i)) :
    ConsLayout env m' := by
  constructor <;> rw [h _ (by decide)]
  exact a.heights
  exact a.order
  exact a.helperOffsets
  exact a.tableOffsets
  exact a.maximum
  exact a.memoryLog
  exact a.bytecodeLog
  exact a.varCount

private theorem covered (f : Frame env m) (M : Machine) (x : Word) {p q : Word}
    (hp : (headBase env).toNat ≤ p.toNat) (hq : q.toNat + 32 ≤ 2880) :
    (M.store p x).load q = M.load q := by
  have := (headBase_spec f.copy.high).1
  have := f.copy.low
  unfold consEnd consData at *
  exact Machine.load_store_ne _ _ (Or.inl (by omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem cons_layout (f : Frame env m) {l : List Word}
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ m', Frame env m' → ConsLayout env m' → K .next l m') :
    SExecs R env ((consBody.drop 52).take 8) l m K := by
  have high := f.bounds.2
  have start : (savedEnd env + 27#256 &&& ~~~31#256) = headBase env := rfl
  yul_run
  simp (disch := first | decide | exact Nat.le_refl _ | rw [toNat_addLit (by omega)]; omega)
    only [covered f, f.start, f.stop, start]
  have low := f.copy.low
  rw [f.copy.read (2176#256 + 576#256) 580 rfl (by decide) (by omega),
    f.copy.read (2176#256 + 608#256) 612 rfl (by decide) (by omega),
    f.copy.read (2176#256 + 640#256) 644 rfl (by decide) (by omega),
    f.copy.read (2176#256 + 672#256) 676 rfl (by decide) (by omega)]
  have zero : m.store (headBase env) 2176#256 = m.store (headSlot env 0) 2176#256 := by
    simp [headSlot]
  rw [zero]
  change K .next l ((((((((m.store (headSlot env 0) 2176#256).store
    (headSlot env 32) 2336#256).store (headSlot env 64) 2496#256).store
    (headSlot env 96) 2656#256).store (headSlot env 128) (cdw env 580)).store
    (headSlot env 160) (cdw env 612)).store (headSlot env 192) (cdw env 644)).store
    (headSlot env 224) (cdw env 676))
  refine h _ ?_ ?_
  · iterate 8 apply Frame.store
    exact f
    all_goals decide
  constructor <;> simp (disch := decide) only [f.previous, Machine.load_store]

end ZkEvm
