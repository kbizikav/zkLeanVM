module

public import ZkEvm.SumClaim
public import ZkEvm.SumHorner

@[expose] public section

/-! A sumcheck round commits the polynomial and checks its claimed sum before sampling the challenge. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


structure SumRegisters (l : List Word) (m : Machine) (st off len n : Word)
    (t : EF) (k : ℕ) : Prop where
  length : 36 ≤ l.length
  state : l.getD 0 0 = st
  offset : l.getD 1 0 = off
  size : l.getD 2 0 = len
  count : l.getD 3 0 = n
  point : l.getD 4 0 = m.load 64#256
  claim : l.getD 6 0 = packed t
  index : l.getD 7 0 = BitVec.ofNat 256 k

structure SumProgress (env : Env) (m M : Machine) (st off len n : Word)
    (s : KState) (pt : List EF) (t : EF) (s' : KState) : Prop where
  run : SumRun 11 0 pt.length 0 s pt t s'
  transcript : TRel env.calldata M st off len s'
  step : TStep m M st
  held : Held M (m.load st) (free m) (free m + 32 + 32 * n.toNat)
  count : M.load (m.load 64#256) = n
  point : Elems M (m.load 64#256) (pt.map packed)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem sum_step (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {M : Machine} {st off len n : Word} {l : List Word} {pt : List EF} {t : EF} {s s1 : KState}
    (hst : st.toNat + 64 ≤ free m) (fit : free m + 32 + 32 * n.toNat < 2 ^ 64)
    (r : SumRegisters l m st off len n t pt.length)
    (progress : SumProgress env m M st off len n s pt t s1) (more : pt.length < n.toNat)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (v : List Word) N pt' t' s', pt'.length = pt.length + 1 →
      SumRegisters v m st off len n t' pt.length → SumProgress env m N st off len n s pt' t' s' →
      K .next v N) :
    SExecs R env sumBody l M K := by
  rw [← List.take_append_drop 31 sumBody]
  refine SExecs.append ?_
  refine sum_read henv hcd r.length (s := s1) ?_ ?_
  · rw [r.state, r.offset, r.size]
    exact progress.transcript
  intro u T cs s2 hu same ptr first read twelve tr step arr held
  rw [r.state, r.offset, r.size] at tr
  rw [r.state] at step held
  rw [andThen_next]
  refine SExecs.append (a := (sumBody.drop 31).take 5) (b := sumBody.drop 36) ?_
  refine sum_claim hu arr twelve ptr first ((same 6 (by decide)).trans r.claim) ?_
  intro v hv keep valid
  rw [andThen_next]
  have front : ∀ j, j < 8 → v.getD j 0 = l.getD j 0 :=
    fun j hj => (keep j (by omega)).trans (same _ hj)
  have idle := TStep.refl T st
  obtain ⟨addr, krel, _⟩ := sum_chal progress.step step idle tr
  refine SExecs.append (a := (sumBody.drop 36).take 2) (b := sumBody.drop 38) ?_
  generalize last : sumBody.drop 38 = ss
  yul_run using henv
  rw [front 0 (by decide), r.state, addr]
  refine fun_sampleExt5Packed_b_spec krel ?_
  intro O fuel x0 x1 x2 x3 x4 s3 draw rel move
  rw [one_one]
  intro x hx
  subst x
  yul_run
  yul_locals
  rw [front 4 (by decide), r.point, front 7 (by decide), r.index]
  obtain ⟨_, finish⟩ := sum_round hst fit progress.step progress.held progress.count progress.point
    more step arr (by rw [twelve]; exact held) tr idle draw rel move
  obtain ⟨tr', st', held', cnt', pt', coeff, _⟩ := finish _ rfl
  subst ss
  refine sum_horner henv ?_ coeff twelve ?_ ?_ (y := ⟨x0, x1, x2, x3, x4⟩) ?_ ?_
  · simpa only [List.length_set] using hv
  · yul_locals
    exact (keep 12 (by decide)).trans ptr
  · yul_locals
    exact (keep 18 (by decide)).trans first
  · yul_locals
  intro w hw old claim
  have prior : ∀ j, j < 8 → j ≠ 6 → w.getD j 0 = l.getD j 0 := by
    intro j hj ne
    rw [old j hj ne]
    yul_locals
    exact front _ hj
  refine h w _ (pt ++ [⟨x0, x1, x2, x3, x4⟩])
    (evalUnivariate cs ⟨x0, x1, x2, x3, x4⟩) s3 (by simp) ?_
    ⟨?_, tr', st', held', cnt', pt'⟩
  · refine ⟨hw, ?_, ?_, ?_, ?_, ?_, claim, ?_⟩
    all_goals rw [prior _ (by decide) (by decide)]
    · exact r.state
    · exact r.offset
    · exact r.size
    · exact r.count
    · exact r.point
    · exact r.index
  · rw [List.length_append, List.length_singleton]
    exact SumRun.succ progress.run read valid (s3 := s2) rfl draw

end ZkEvm
