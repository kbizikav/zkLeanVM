module

public import ZkEvm.InputAlloc

@[expose] public section

/-! The memory region reserved for the verifier's decoded calldata. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The compiler saves the unadjusted end and derives both the end of the copy
and the aligned start of the writable heads from it. -/
def savedEnd (env : Env) : Word := 2176#256 + BitVec.ofNat 256 env.calldata.size
def headBase (env : Env) : Word := (savedEnd env + 27#256) &&& ~~~31#256

theorem savedEnd_spec (h : consEnd env ≤ maxMemory) :
    (savedEnd env + ~~~3#256).toNat = consEnd env := by
  unfold consEnd consData maxMemory at *
  rw [savedEnd, BitVec.toNat_add, BitVec.toNat_add, ofNat_toNat_lt (x := env.calldata.size) (by omega),
    show (2176#256 : Word).toNat = 2176 from rfl, show (~~~3#256 : Word).toNat = 2 ^ 256 - 4 by rfl]
  omega

theorem headBase_spec (h : consEnd env ≤ maxMemory) :
    consEnd env ≤ (headBase env).toNat ∧ (headBase env).toNat + 800 < 2 ^ 64 := by
  have e := savedEnd_spec h
  have sum : savedEnd env + 27#256 = savedEnd env + ~~~3#256 + 31#256 := by
    rw [BitVec.add_assoc]
    rfl
  have sz : (savedEnd env + ~~~3#256).toNat ≤ 2 ^ 80 := by unfold maxMemory at h; omega
  rw [headBase, sum, show (~~~31#256 : Word) =
    115792089237316195423570985008687907853269984665640564039457584007913129639904#256 by rfl,
    round31 sz]
  unfold maxMemory at h
  omega

structure Frame (env : Env) (m : Machine) : Prop where
  inputs : VerifiedHead env
  copy : Copied env m
  start : m.load 256#256 = 2176#256
  stop : m.load 320#256 = savedEnd env
  point : m.load 544#256 = cdw env 772
  top : m.load 64#256 = headBase env + 800#256

theorem Frame.kept {m' : Machine} (f : Frame env m)
    (hk : ∀ i, i < (headBase env).toNat → m'.byte i = m.byte i) : Frame env m' := by
  obtain ⟨h, _⟩ := headBase_spec f.copy.high
  have hi : 2176 ≤ (headBase env).toNat := by
    have := f.copy.low
    unfold consEnd consData at h
    omega
  have read : ∀ q : Word, q.toNat + 32 ≤ 2176 → m'.load q = m.load q :=
    fun _ _ => load_kept fun _ _ _ => hk _ (by omega)
  exact ⟨f.inputs, f.copy.kept fun i _ h' => hk i (by omega),
    (read _ (by decide)).trans f.start, (read _ (by decide)).trans f.stop,
    (read _ (by decide)).trans f.point, (read _ (by decide)).trans f.top⟩

set_option maxRecDepth 8000 in
theorem cons_copy {l : List Word} (hl : 25 ≤ l.length) (args : VerifiedHead env)
    (sz : l.getD 1 0 = BitVec.ofNat 256 (env.calldata.size - 4)) (hsize : env.calldata.size < 2 ^ 256)
    (top : m.load 64#256 = 2176#256) (pt : m.load 544#256 = cdw env 772)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 25 ≤ l'.length →
      l'.getD 2 0 = l.getD 2 0 → l'.getD 3 0 = l.getD 3 0 →
      (l'.getD 13 0).toNat = consEnd env → Frame env m' → K .next l' m') :
    SExecs R env ((consBody.drop 47).take 5) l m K := by
  yul_run
  rename_i room _ _ _ w hw _ _
  have len : (BitVec.ofNat 256 (env.calldata.size - 4)).toNat = env.calldata.size - 4 :=
    ofNat_toNat_lt (by omega)
  rw [Machine.load_store, top, sz, tooFar, decide_eq_false_iff_not, len,
    show (2176#256 : Word).toNat = 2176 by rfl] at room
  have fit : consEnd env ≤ maxMemory := by
    have := args.low
    unfold consEnd consData
    omega
  simp (disch := first | decide | exact Or.inl (by decide)) only [Machine.load_store,
    Machine.load_write_ne, top, sz, len] at hw ⊢
  subst hw
  refine h _ _ (by simpa only [List.length_set] using hl) (getD_set_ne (by decide))
    (getD_set_ne (by decide)) ?_ ?_
  · rw [getD_set_self (by omega)]
    exact savedEnd_spec fit
  refine ⟨args, ?_, ?_, ?_, ?_, ?_⟩
  · apply (copy_arguments (m := m.store 256#256 2176#256) args.low fit).kept
    intro i hi _
    unfold consData at hi
    rw [Machine.byte_store_ne _ _ (Or.inr ((show (64#256 : Word).toNat + 32 ≤ 2176 by decide).trans hi)),
      Machine.byte_store_ne _ _ (Or.inr ((show (320#256 : Word).toNat + 32 ≤ 2176 by decide).trans hi))]
    rfl
  all_goals
    simp (disch := first | decide | exact Or.inl (by decide)) only [Machine.load_store,
      Machine.load_store_ne, Machine.load_write_ne, pt]
  all_goals rfl

/-- Only the 25 words immediately following the copy are rewritten by the decoder. -/
def headSlot (env : Env) (offset : ℕ) : Word := headBase env + BitVec.ofNat 256 offset

theorem Frame.bounds (f : Frame env m) :
    2176 ≤ (headBase env).toNat ∧ (headBase env).toNat + 800 < 2 ^ 64 := by
  obtain ⟨h, hi⟩ := headBase_spec f.copy.high
  have := f.copy.low
  unfold consEnd consData at h
  exact ⟨by omega, hi⟩

theorem Frame.slot (f : Frame env m) {n : ℕ} (hn : n ≤ 768) :
    (headSlot env n).toNat = (headBase env).toNat + n :=
  toNat_addLit (by have := f.bounds; omega)

theorem Frame.store (f : Frame env m) (x : Word) {n : ℕ} (hn : n ≤ 768) :
    Frame env (m.store (headSlot env n) x) :=
  f.kept fun i _ => Machine.byte_store_ne _ _ (Or.inl (by rw [f.slot hn]; omega))

theorem Frame.previous (f : Frame env m) (M : Machine) (x : Word) {a b : ℕ}
    (h : a + 32 ≤ b ∧ b ≤ 768) :
    (M.store (headSlot env b) x).load (headSlot env a) = M.load (headSlot env a) :=
  Machine.load_store_ne _ _ (Or.inl (by rw [f.slot h.2, f.slot (n := a) (by omega)]; omega))

theorem Frame.below (f : Frame env m) (M : Machine) (x : Word) {a b : ℕ}
    (h : a + 32 ≤ 2176 ∧ b ≤ 768) :
    (M.store (headSlot env b) x).load (BitVec.ofNat 256 a) = M.load (BitVec.ofNat 256 a) := by
  have := f.bounds
  exact Machine.load_store_ne _ _ (Or.inl (by rw [f.slot h.2, ofNat_toNat_lt (by omega)]; omega))

theorem Frame.separate (f : Frame env m) (M : Machine) (x : Word) {a b : ℕ}
    (h : a ≤ 768 ∧ b + 32 ≤ a) :
    (M.store (headSlot env b) x).load (headSlot env a) = M.load (headSlot env a) :=
  Machine.load_store_ne _ _ (Or.inr (by rw [f.slot h.1, f.slot (n := b) (by omega)]; omega))

end ZkEvm
