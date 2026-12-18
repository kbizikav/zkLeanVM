module

public import ZkEvm.ExecutionMemory

@[expose] public section

/-! The emitted evaluator stores its cursor separately from its array of fourteen constraints. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


theorem Evl.kept {M M' : Machine} {e V : Word} {cap : ℕ} {vals : List Word} (h : Evl M e V cap vals)
    (hk : ∀ b, (e.toNat ≤ b ∧ b < e.toNat + 64) ∨ (V.toNat ≤ b ∧ b < V.toNat + 32 + 32 * cap) →
      M'.byte b = M.byte b) : Evl M' e V cap vals := by
  have f := h.fits
  have hl := h.le
  have t32 : (e + 32#256).toNat = e.toNat + 32 := toNat_addLit (k := 32) (by omega)
  refine ⟨?_, ?_, ?_, h.fits, h.apart, h.le, fun j hj => ?_⟩
  · rw [load_kept fun i i1 i2 => hk i (Or.inl (by omega))]; exact h.ptr
  · rw [load_kept fun i i1 i2 => hk i (Or.inr (by omega))]; exact h.len
  · rw [load_kept fun i i1 i2 => hk i (Or.inl (by omega))]; exact h.idx
  · have t := elem_toNat (p := V) (j := j) (by omega)
    rw [load_kept fun i i1 i2 => hk i (Or.inr (by omega))]; exact h.elems j hj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem air_init (henv : env.self.funs = funs) {l : List Word} (hl : 376 ≤ l.length)
    (hf : 672 ≤ free m)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 376 ≤ u.length → (∀ j, j < 329 → u.getD j 0 = l.getD j 0) →
      u.getD 329 0 = m.load 64#256 → Growth m M 544 → free m + 544 < 2 ^ 64 →
      Evl M (m.load 64#256) (airValues m) 14 [] → K .next u M) :
    SExecs R env ((airExec.drop 6).take 9) l m K := by
  yul_run using henv
  refine allocate_memory_37153_spec fun a1 a2 => ?_
  intro e he
  subst e
  yul_run
  yul_locals
  have c := c64
  have top : (m.load 64#256).toNat = free m := rfl
  have idx : (m.load 64#256 + 32#256).toNat = free m + 32 := toNat_addLit (by omega)
  simp (disch := omega) only [Machine.load_store_ne, Machine.load_store] at *
  subst_vars
  rename_i guard _ _
  have high := allocationLimit (p := m.load 64#256 + 64#256) (k := 480) (by decide) guard
  have data : (m.load 64#256 + 64#256 + 32#256).toNat = free m + 96 := by
    rw [toNat_addLit (by omega), a1]
  refine h _ _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_
    ⟨?_, fun i ne out => ?_⟩ (by omega)
    ⟨?_, ?_, ?_, ?_, ?_, Nat.zero_le _, fun _ hj => False.elim (by simp at hj)⟩
  · yul_locals
  · yul_locals
  · simp (disch := omega) only [Machine.load_store_ne, Machine.load_write_ne, Machine.load_store]
    rw [BitVec.add_assoc]
    rfl
  · have size : (448#256 : Word).toNat = 448 := rfl
    simp (disch := first | omega | (rw [readBytes_length]; omega)) only
      [Machine.byte_store_ne, Machine.byte_write_ne]
  · exact Machine.load_store _ _ _
  · unfold airValues
    simp (disch := omega) only [Machine.load_store_ne, Machine.load_write_ne, Machine.load_store]
    rfl
  · simp (disch := omega) only [Machine.load_store_ne, Machine.load_write_ne, Machine.load_store]
    rfl
  · unfold airValues
    omega
  · exact Or.inl a1.ge

end ZkEvm
