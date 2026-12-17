module

public import ZkEvm.InputChallenges

@[expose] public section

/-! The checked state at the start of Grouped.evaluate. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


theorem Frame.evalPoint (f : Frame env m) :
    Arr m (m.load 256#256 + m.load 544#256) (cdArr env (consPoint env)) := by
  rw [f.start, f.point]
  refine f.copy.array ?_ (by unfold consPoint; omega) f.inputs.length
  have := f.inputs.point
  unfold CopiedAt consData consPoint
  rw [BitVec.toNat_add, show (2176#256 : Word).toNat = 2176 by rfl]
  omega

structure ConsStart (env : Env) (m : Machine) : Prop where
  frame : Frame env m
  layout : ConsLayout env m
  claims : CopiedClaims env m 2
  challenges : ConsChallenges env m
  sum : m.load 384#256 = 0
  scratch : m.load 672#256 = m.load 64#256
  one : m.load 128#256 = packed 1
  power : m.load 352#256 = packed 1
  offset : m.load 704#256 = 0
  index : m.load 576#256 = 0

set_option maxRecDepth 8000 in
private theorem cons_scratch (f : Frame env m) (layout : ConsLayout env m)
    (claims : CopiedClaims env m 2) (challenges : ConsChallenges env m)
    {l : List Word} {K : Flow → List Word → Machine → Prop}
    (h : ∀ m', ConsStart env m' → K .next l m') :
    SExecs R env ((consBody.drop 75).take 6) l m K := by
  yul_run
  simp (disch := decide) only [Machine.load_store_ne, Machine.load_store]
  let M := (((((m.store 384#256 0).store 672#256 (m.load 64#256)).store 128#256 (packed 1)).store
    352#256 (packed 1)).store 704#256 0).store 576#256 0
  have unchanged : ∀ i, 736 ≤ i → M.byte i = m.byte i := by
    intro i hi
    unfold M
    simp (disch := exact Or.inr (le_trans (by decide) hi)) only [Machine.byte_store_ne]
  have heads : ∀ i, i ≤ 768 → M.load (headSlot env i) = m.load (headSlot env i) := by
    intro i hi
    have := f.slot hi
    have := f.bounds
    exact load_kept fun _ _ _ => unchanged _ (by omega)
  refine h M ⟨⟨f.inputs, f.copy.kept (fun i hi _ => unchanged _ (by unfold consData at hi; omega)),
    ?_, ?_, ?_, ?_⟩, layout.kept (fun i hi => heads i (by omega)),
    claims.kept (by decide) (fun i hi => heads i (by omega)), challenges.kept heads,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := decide) only [M, Machine.load_store, Machine.load_store_ne,
      f.start, f.stop, f.point, f.top]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
/-- Successful execution to the first evaluation loop has checked every dynamic
array's full extent and all the arguments still refer to the same calldata. -/
theorem cons_pre (henv : env.self.funs = funs) {l : List Word} (hl : 25 ≤ l.length)
    (base : l.getD 0 0 = 800#256) (hsize : env.calldata.size < 2 ^ 256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 25 ≤ l'.length → ConsStart env m' → K .next l' m') :
    SExecs R env (consBody.take 81) l m K := by
  refine SExecs.append (a := consBody.take 47) (b := (consBody.drop 47).take 34) ?_
  refine cons_init henv hl base hsize fun l₀ m₀ len args sz cl ch top pt => ?_
  rw [andThen_next]
  refine SExecs.append (a := (consBody.drop 47).take 5) (b := (consBody.drop 52).take 29) ?_
  refine cons_copy len args sz hsize top pt fun l₁ m₁ len₁ cl₁ ch₁ last f => ?_
  rw [andThen_next]
  refine SExecs.append (a := (consBody.drop 52).take 8) (b := (consBody.drop 60).take 21) ?_
  refine cons_layout f fun m₂ f₂ lay => ?_
  rw [andThen_next]
  refine SExecs.append (a := (consBody.drop 60).take 4) (b := (consBody.drop 64).take 17) ?_
  refine cons_claims henv f₂ lay len₁ (cl₁.trans cl) last fun l₃ m₃ len₃ ch₃ last₃ f₃ lay₃ cs => ?_
  rw [andThen_next]
  refine SExecs.append (a := (consBody.drop 64).take 11) (b := (consBody.drop 75).take 6) ?_
  refine cons_challenges henv f₃ lay₃ cs len₃ (ch₃.trans (ch₁.trans ch)) last₃
    fun l₄ m₄ len₄ f₄ lay₄ cs₄ challenges => ?_
  rw [andThen_next]
  exact cons_scratch f₄ lay₄ cs₄ challenges fun m' => h _ m' len₄

end ZkEvm
