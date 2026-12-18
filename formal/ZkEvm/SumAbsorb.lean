module

public import ZkEvm.SumValidation

@[expose] public section

/-! The inlined reader absorbs the 240 data bytes. Only the transcript cursor includes padding. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def SumRead (env : Env) (l : List Word) (m : Machine) (s : KState)
    (K : Flow → List Word → Machine → Prop) : Prop :=
  ∀ (u : List Word) M es s', 36 ≤ u.length → (∀ j, j < 8 → u.getD j 0 = l.getD j 0) →
    u.getD 12 0 = m.load 64#256 → u.getD 18 0 = m.load 64#256 + 32#256 →
    runK (readEFs 12) s = some (es, s') → es.length = 12 →
    TRel env.calldata M (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) s' →
    TStep m M (l.getD 0 0) → Arr M (m.load 64#256) (es.map packed) →
    Held M (m.load (l.getD 0 0)) (free m) (free m + 32 + 32 * 12) → K .next u M

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
theorem sum_absorb (henv : env.self.funs = funs)
    {l u : List Word} {ending : Word} {s : KState} {N : Machine}
    (hp : ExtensionPlan env.calldata m (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) 12#256 ending s)
    (hf : SumFrame l u m ending)
    (accepted : ExtensionAccepted env.calldata m N (l.getD 0 0) (l.getD 1 0) 12#256 s)
    {K : Flow → List Word → Machine → Prop}
    (h : SumRead env l m s K) : SExecs R env ((sumBody.drop 20).take 11) u N K := by
  have hl := hf.length
  obtain ⟨flags, he, hv, hpad⟩ := accepted
  have hptr := he.loadState hp
  yul_run using henv
  all_goals yul_locals
  case' refine_2.refine_1 => rename_i h18 _ _ _ _ _ h19 _ h20 h21 had _ h22 _ _
  case' refine_2.refine_2 => rename_i h18 _ _ _ _ _ h19 _ h20 h21 had _ h22 _ hcap tcp _ _
  all_goals
    rw [hf.keeps 0 (by decide), hptr] at h18
    subst h22
    subst h21
    subst h20
    subst h19
    subst h18
    have hadd := toNat_add_of_noOverflow had
  case refine_2.refine_1 =>
    refine fun_ensureCapacity_spec (he.chal.chal.setLeft 0#256).1 fun m2 hG => ?_
    yul_run
    yul_locals
    rename_i _ h22 tcp _ _
    subst h22
    rw [hf.dest, hf.endAt, hf.src]
    obtain ⟨hK, hS⟩ := absorb_bytes (n := 240#256)
      (readBytes env.calldata (extSource m (l.getD 0 0) (l.getD 1 0)).toNat 240) he.chal
      (readBytes_length _ _ _) hadd hG tcp
    refine he.finish (Q := fun _ M => K .next _ M) hp hv hpad (extFinal_absorbed (by decide) hK) hS ?_
    intro M es s'
    refine h _ M es s' (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_
    all_goals yul_locals
    · exact hf.keeps j hj
    · exact hf.arr
    · exact hf.first
  · rw [hf.dest, hf.endAt, hf.src]
    obtain ⟨hK, hS⟩ := absorb_bytes (n := 240#256)
      (readBytes env.calldata (extSource m (l.getD 0 0) (l.getD 1 0)).toNat 240) he.chal
      (readBytes_length _ _ _) hadd (fun _ => Grown.refl (he.chal.chal.setLeft 0#256).1 hcap) tcp
    refine he.finish (Q := fun _ M => K .next _ M) hp hv hpad (extFinal_absorbed (by decide) hK) hS ?_
    intro M es s'
    refine h _ M es s' (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_
    all_goals yul_locals
    · exact hf.keeps j hj
    · exact hf.arr
    · exact hf.first

end ZkEvm
