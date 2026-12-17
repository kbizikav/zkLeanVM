module

public import ZkEvm.Growth
public import ZkEvm.Shared

@[expose] public section

/-! The scan allocates a default cache record even on a hit. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


theorem allocate_shared (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {Q : List Word → Machine → Prop}
    (h : ∀ M, Growth m M 128 → free m + 128 < 2 ^ 64 → Q [m.load 64#256] M) :
    SCall R env allocate_and_zero_memory_struct_struct_SharedCommon [] m Q := by
  refine SCall.intro ?_
  simp only [allocate_and_zero_memory_struct_struct_SharedCommon, Nat.reduceSub,
    List.reduceReplicate, List.nil_append]
  yul_run using henv
  yul_vars
  refine finalize_allocation_44535_spec fun _ fit => ?_
  yul_run
  yul_vars
  subst_vars
  have eq : free m = (m.load 64#256).toNat := rfl
  have t32 := toNat_addLit (a := m.load 64#256) (k := 32) (by omega)
  have t64 := toNat_addLit (a := m.load 64#256) (k := 64) (by omega)
  have t96 := toNat_addLit (a := m.load 64#256) (k := 96) (by omega)
  refine h _ ?_ fit
  iterate 4 refine Growth.write ?_ _ hf (by omega) (by omega)
  exact Growth.start m 128

variable {ctx C pP : Word} {ys : List EF} {es : List Word} {cnt lo : ℕ}

theorem Shared.entry {M : Machine} {n j : ℕ} (s : Shared m ctx C ys es cnt lo)
    (g : Growth m M n) (hj : j < es.length) :
    M.load (C + BitVec.ofNat 256 j <<< 5 + 32#256) = es.getD j 0 := by
  have := s.lo96
  have := s.arrb
  have := s.arr.2.1
  have := elem_toNat (p := C) (j := j) (by omega)
  rw [g.read (by omega) (by omega), s.arr.2.2 j hj]

theorem Shared.count_kept {M : Machine} {n : ℕ} (s : Shared m ctx C ys es cnt lo)
    (g : Growth m M n) : M.load (ctx + 96#256) = BitVec.ofNat 256 cnt := by
  have := s.lo96
  have := s.ctxb
  have top : free m < 2 ^ 256 := (m.load 64#256).isLt
  have := toNat_addLit (a := ctx) (k := 96) (by omega)
  rw [g.read (by omega) (by omega), s.count]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem shared_scan (henv : env.self.funs = funs) (hf : 128 ≤ free m)
    {l : List Word} (len : 30 ≤ l.length)
    (s : Shared m ctx C ys es cnt lo) (st : m.load (l.getD 0 0 + 32#256) = pP)
    (c : l.getD 2 0 = ctx) {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M j n, 30 ≤ u.length → (∀ i, i < 3 → u.getD i 0 = l.getD i 0) →
      u.getD 4 0 = pP → u.getD 5 0 = BitVec.ofNat 256 j → u.getD 6 0 = C →
      Growth m M n → free m + n < 2 ^ 256 →
      (j = cnt ∨ j < cnt ∧ m.load (es.getD j 0) = pP) → K .next u M) :
    SExecs R env (fun_sharedCommon.body.take 4) l m K := by
  have nc := s.le
  have bound := s.arr.2.1
  have tc := ofNat_toNat_lt (x := cnt) (by omega)
  yul_run
  yul_locals
  rename_i _ arg a zero b addr _ d
  subst arg zero addr
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ j n : ℕ, j ≤ cnt ∧ 30 ≤ u.length ∧
    (∀ i, i < 3 → u.getD i 0 = l.getD i 0) ∧ u.getD 4 0 = pP ∧
    u.getD 5 0 = BitVec.ofNat 256 j ∧ u.getD 6 0 = C ∧ Growth m M n ∧ free m + n < 2 ^ 256) ?_ ?_
  · refine ⟨0, 0, Nat.zero_le _, ?_, fun i hi => ?_, ?_, ?_, ?_, Growth.refl m,
      (m.load 64#256).isLt⟩
    all_goals yul_locals
    · exact len
    · exact st
    · rw [c, s.ptr]
  rintro u M ⟨j, n, hj, hu, same, ptr, idx, arr, gr, fit⟩
  have tj := ofNat_toNat_lt (x := j) (by omega)
  have cur := (same _ (by decide)).trans c
  yul_run using henv
  · exact absurd (by assumption : (1#256 : Word) = 0) (by decide)
  · rename_i stop
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, idx, cur,
      s.count_kept gr, BitVec.lt_def, tj, tc] at stop
    exact h u M j n hu same ptr idx arr gr fit (Or.inl (by omega))
  rename_i more
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not, idx,
    cur, s.count_kept gr, BitVec.lt_def, tj, tc] at more
  have fm := gr.free_eq fit
  refine allocate_shared henv (by omega) fun N step fit' => ?_
  have next := gr.trans step fit
  have room : free m + (n + 128) < 2 ^ 256 := by omega
  have := s.lo96
  have := s.ent j (by omega)
  have cell : N.load (es.getD j 0) = m.load (es.getD j 0) :=
    next.read (by omega) (by omega)
  yul_run
  · rename_i hit
    rw [bool_ne_zero, decide_eq_true_iff, arr, idx, s.entry next (by omega), cell, ptr] at hit
    exact h u N j _ hu same ptr idx arr next room (Or.inr ⟨more, hit⟩)
  · rename_i ni niEq
    rw [idx, ← BitVec.ofNat_add] at niEq
    subst ni
    refine fun _ => ⟨j + 1, _, more, ?_, fun i hi => ?_, ?_, ?_, ?_, next, room⟩
    all_goals yul_locals
    · exact hu
    · exact same i hi
    · exact ptr
    · exact arr

end ZkEvm
