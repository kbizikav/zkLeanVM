module

public import ZkEvm.InputLayout
public import ZkEvm.InputGroup

@[expose] public section

/-! Relative offsets and pointer tables for both groups of claims. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def CopiedClaims (env : Env) (m : Machine) (n : ℕ) : Prop :=
  ∀ k, k < n → m.load (headSlot env (256 + 32 * k)) = headSlot env (groupSlot k 0) ∧
    CopiedGroup env m k 5

theorem CopiedClaims.kept {n : ℕ} {m' : Machine} (c : CopiedClaims env m n) (hn : n ≤ 2)
    (h : ∀ i, i + 32 ≤ 640 → m'.load (headSlot env i) = m.load (headSlot env i)) :
    CopiedClaims env m' n := by
  intro k hk
  rw [h _ (by omega)]
  refine ⟨(c k hk).1, fun j hj => ?_⟩
  rw [h _ (by unfold groupSlot; omega)]
  exact (c k hk).2 j hj

private theorem group_address (env : Env) (k : ℕ) :
    headBase env + BitVec.ofNat 256 (32 * k) + 256#256 = headSlot env (256 + 32 * k) ∧
    headBase env + BitVec.ofNat 256 (32 * k) * 5#256 = headSlot env (160 * k) ∧
    headSlot env (160 * k) + 320#256 = headSlot env (groupSlot k 0) := by
  unfold headSlot groupSlot
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, BitVec.add_assoc (headBase env)
    (BitVec.ofNat 256 (160 * k)), ← BitVec.ofNat_add]
  simp only [show 32 * k + 256 = 256 + 32 * k by omega, show 32 * k * 5 = 160 * k by omega,
    show 160 * k + 320 = 320 + 160 * k + 32 * 0 by omega, and_self]

set_option maxRecDepth 8000 in
private theorem cons_group_step (henv : env.self.funs = funs) (f : Frame env m)
    (layout : ConsLayout env m) {k : ℕ} (hk : k < 2) (prev : CopiedClaims env m k)
    {l : List Word} (hl : 25 ≤ l.length) (last : (l.getD 13 0).toNat = consEnd env)
    (a : CopiedHead env (l.getD 14 0) (consCl env) 64) (idx : l.getD 15 0 = BitVec.ofNat 256 (32 * k))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 25 ≤ l'.length → (∀ i, i < 16 → l'.getD i 0 = l.getD i 0) →
      Frame env m' → ConsLayout env m' → CopiedClaims env m' (k + 1) → K .next l' m') :
    SExecs R env (loopAt consBody 63) l m K := by
  refine SExecs.append (a := (loopAt consBody 63).take 6) (b := (loopAt consBody 63).drop 6) ?_
  generalize hs : (loopAt consBody 63).drop 6 = rest
  yul_run using henv
  yul_locals
  subst rest
  rename_i rel hr ptr _ table _ small hp within ht _
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    show (18446744073709551615#256 : Word).toNat = 18446744073709551615 by rfl] at small
  subst ptr
  have head := f.copy.head a.address a.low (by have := a.high; omega) (width := 160)
    (by decide) (rel := rel) (by omega) last within
  rw [idx, a.read f.copy _ (by omega)] at hr
  obtain ⟨slot, off, target⟩ := group_address env k
  have start : (savedEnd env + 27#256 &&& ~~~31#256) = headBase env := rfl
  rw [f.stop, start, idx, off] at ht
  subst rel table
  rw [f.stop, start, idx, slot, target]
  have fit : 256 + 32 * k ≤ 768 := by omega
  refine cons_group henv (f.store _ fit) (by simpa only [List.length_set] using hl) ?_ hk ?_ ?_ ?_
  · yul_locals
    exact last
  · yul_locals
    exact head
  · yul_locals
  intro u M len same frame group kept
  refine h _ _ len ?_ frame ?_ ?_
  · intro i hi
    rw [same _ (by omega)]
    simp (disch := omega) only [getD_set_ne]
  · apply layout.kept
    intro i hi
    rw [kept i (by unfold groupSlot; omega), f.previous _ _ ⟨by omega, fit⟩]
  intro r hr
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | earlier
  · rw [kept _ (by unfold groupSlot; omega), Machine.load_store]
    exact ⟨rfl, group⟩
  rw [kept _ (by unfold groupSlot; omega), f.previous _ _ ⟨by omega, fit⟩]
  refine ⟨(prev r earlier).1, fun j hj => ?_⟩
  rw [kept _ (by unfold groupSlot; omega), f.separate _ _ (by unfold groupSlot; omega)]
  exact (prev r earlier).2 _ hj

set_option maxRecDepth 8000 in
theorem cons_claims (henv : env.self.funs = funs) (f : Frame env m)
    (layout : ConsLayout env m) {l : List Word} (hl : 25 ≤ l.length)
    (cl : l.getD 2 0 = cdw env 708) (last : (l.getD 13 0).toNat = consEnd env)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 25 ≤ l'.length → l'.getD 3 0 = l.getD 3 0 →
      (l'.getD 13 0).toNat = consEnd env → Frame env m' → ConsLayout env m' →
      CopiedClaims env m' 2 → K .next l' m') :
    SExecs R env ((consBody.drop 60).take 4) l m K := by
  yul_run using henv
  yul_locals
  rename_i p hp zero hz ok
  rw [f.start, cl] at hp
  subst p zero
  have base : CopiedAt 2176#256 4 := rfl
  have a := f.copy.head base (by decide) (by have := f.copy.low; omega) (width := 64)
    (by decide) f.inputs.claims last ok
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ k : ℕ, k ≤ 2 ∧ 25 ≤ u.length ∧ u.getD 3 0 = l.getD 3 0 ∧
    (u.getD 13 0).toNat = consEnd env ∧ CopiedHead env (u.getD 14 0) (consCl env) 64 ∧
    u.getD 15 0 = BitVec.ofNat 256 (32 * k) ∧ Frame env M ∧ ConsLayout env M ∧
    CopiedClaims env M k) ?_ ?_
  · refine ⟨0, by decide, ?_, ?_, ?_, ?_, ?_, f, layout, fun k hk => by omega⟩
    all_goals yul_locals
    · exact hl
    · exact last
    · exact a
  rintro u M ⟨k, hk, hu, same, endp, head, idx, frame, lay, prev⟩
  repeat yul_step
  · rename_i stop
    rw [idx, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (64#256 : Word).toNat = 64 by rfl] at stop
    have : k = 2 := by omega
    subst k
    exact h _ _ hu same endp frame lay prev
  · rename_i step
    rw [idx, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (64#256 : Word).toNat = 64 by rfl] at step
    refine cons_group_step henv frame lay (by omega) prev hu endp head idx ?_
    intro v N hv keep f' lay' groups
    rw [turnEnd_next]
    yul_run
    subst_vars
    refine fun _ => ⟨k + 1, by omega, ?_, ?_, ?_, ?_, ?_, f', lay', groups⟩
    all_goals yul_locals
    · exact hv
    · rw [keep _ (by decide), same]
    · rw [keep _ (by decide), endp]
    · rw [keep _ (by decide)]
      exact head
    · rw [keep _ (by decide), idx, ← BitVec.ofNat_add, Nat.mul_succ]

end ZkEvm
