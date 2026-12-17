module

public import ZkEvm.InputClaims

@[expose] public section

/-! The two dynamic arrays and three scalar challenges. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


structure ConsChallenges (env : Env) (m : Machine) : Prop where
  gamma : m.load (headSlot env 640) = cdw env (consCh env)
  betaEq : ArrayInCopy env (m.load (headSlot env 672)) (arraySource env (consCh env) 32)
  equality : ArrayInCopy env (m.load (headSlot env 704)) (arraySource env (consCh env) 64)
  alpha : m.load (headSlot env 736) = cdw env (consCh env + 96)
  balance : m.load (headSlot env 768) = cdw env (consCh env + 128)

theorem ConsChallenges.kept {m' : Machine} (c : ConsChallenges env m)
    (h : ∀ i, i ≤ 768 → m'.load (headSlot env i) = m.load (headSlot env i)) :
    ConsChallenges env m' := by
  constructor <;> rw [h _ (by decide)]
  exact c.gamma
  exact c.betaEq
  exact c.equality
  exact c.alpha
  exact c.balance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem cons_challenges (henv : env.self.funs = funs) (f : Frame env m)
    (layout : ConsLayout env m) (claims : CopiedClaims env m 2)
    {l : List Word} (hl : 25 ≤ l.length) (ch : l.getD 3 0 = cdw env 740)
    (last : (l.getD 13 0).toNat = consEnd env)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 25 ≤ l'.length → Frame env m' → ConsLayout env m' →
      CopiedClaims env m' 2 → ConsChallenges env m' → K .next l' m') :
    SExecs R env ((consBody.drop 64).take 11) l m K := by
  yul_run using henv
  yul_locals
  rename_i p hp _ _ ok _ _
  rw [f.start, ch] at hp
  have a : CopiedHead env p (consCh env) 160 := by
    rw [hp] at ok ⊢
    exact f.copy.head (p := 2176#256) (src := 4) rfl (by decide) (by have := f.copy.low; omega)
      (by decide) f.inputs.challenges last ok
  have slot (i : ℕ) : (savedEnd env + 27#256 &&& ~~~31#256) + BitVec.ofNat 256 i =
      headSlot env i := rfl
  rw [f.stop, slot]
  have f₁ := f.store (m.load p) (n := 640) (by decide)
  refine a.dynamic f₁.copy last 32 (by decide) fun b beta => ?_
  rw [one_one]
  intro tmp assign
  subst tmp
  yul_run using henv
  yul_locals
  rw [f₁.stop, slot]
  have f₂ := f₁.store b (n := 672) (by decide)
  refine a.dynamic f₂.copy last 64 (by decide) fun e eq => ?_
  rw [one_one]
  intro tmp assign
  subst tmp
  yul_run using henv
  yul_locals
  rename_i alpha _ balance _ _ ha _ _ hb _
  simp (disch := decide) only [f.below, f.stop, slot] at ha hb ⊢
  have f₃ := f₂.store e (n := 704) (by decide)
  have f₄ := f₃.store alpha (n := 736) (by decide)
  rw [a.read f₃.copy 96 (by decide)] at ha
  rw [a.read f₄.copy 128 (by decide)] at hb
  have gamma : m.load p = cdw env (consCh env) := by
    simpa using a.read f.copy 0 (by decide)
  refine h _ _ (by simpa only [List.length_set] using hl) (f₄.store _ (by decide)) ?_ ?_ ?_
  · apply layout.kept
    intro i hi
    simp (disch := omega) only [f.previous]
  · apply claims.kept (by decide)
    intro i hi
    simp (disch := omega) only [f.previous]
  constructor <;> simp (disch := decide) only [f.previous, Machine.load_store]
  exact gamma
  exact beta
  exact eq
  exact ha
  exact hb

end ZkEvm
