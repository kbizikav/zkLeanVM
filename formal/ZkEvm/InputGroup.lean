module

public import ZkEvm.InputHead

@[expose] public section

/-! The inner loop decodes five independent dynamic arrays per group. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def groupSrc (env : Env) (k : ℕ) := arraySource env (consCl env) (32 * k)

def groupSlot (k j : ℕ) := 320 + 160 * k + 32 * j

def CopiedGroup (env : Env) (m : Machine) (k n : ℕ) : Prop :=
  ∀ j, j < n → ArrayInCopy env (m.load (headSlot env (groupSlot k j)))
    (arraySource env (groupSrc env k) (32 * j))

private theorem table_address (env : Env) (k j : ℕ) :
    headSlot env (160 * k) + BitVec.ofNat 256 (32 * j) + 320#256 = headSlot env (groupSlot k j) := by
  unfold headSlot groupSlot
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  omega

set_option maxRecDepth 8000 in
theorem cons_group (henv : env.self.funs = funs) (f : Frame env m) {l : List Word}
    (hl : 25 ≤ l.length) (last : (l.getD 13 0).toNat = consEnd env)
    {k : ℕ} (hk : k < 2) (a : CopiedHead env (l.getD 17 0) (groupSrc env k) 160)
    (table : l.getD 18 0 = headSlot env (160 * k))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', 25 ≤ l'.length → (∀ i, i < 19 → l'.getD i 0 = l.getD i 0) →
      Frame env m' → CopiedGroup env m' k 5 →
      (∀ i, i + 32 ≤ groupSlot k 0 → m'.load (headSlot env i) = m.load (headSlot env i)) →
      K .next l' m') :
    SExecs R env ((loopAt consBody 63).drop 6) l m K := by
  yul_run using henv
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ n : ℕ, n ≤ 5 ∧ 25 ≤ u.length ∧
    (∀ i, i < 19 → u.getD i 0 = l.getD i 0) ∧ u.getD 19 0 = BitVec.ofNat 256 (32 * n) ∧
    Frame env M ∧ CopiedGroup env M k n ∧
    (∀ i, i + 32 ≤ groupSlot k 0 → M.load (headSlot env i) = m.load (headSlot env i))) ?_ ?_
  · refine ⟨0, by decide, by simpa only [List.length_set] using hl, fun i hi => getD_set_ne (by omega),
      getD_set_self (l := l) (i := 19) (by omega), f, fun j hj => by omega, fun _ _ => rfl⟩
  rintro u M ⟨n, hn, hu, same, idx, frame, group, kept⟩
  yul_run using henv
  · rename_i stop
    rw [idx, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (160#256 : Word).toNat = 160 by rfl] at stop
    have : n = 5 := by omega
    subst n
    exact h _ _ hu same frame group kept
  · rename_i step _
    rw [idx, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (160#256 : Word).toNat = 160 by rfl] at step
    rw [idx, same 17 (by decide), same 13 (by decide)]
    refine a.dynamic frame.copy last _ (by omega) fun q claim => ?_
    rw [one_one]
    yul_run using henv
    rename_i next hnxt
    subst next
    rw [same 18 (by decide), table, idx, table_address, ← BitVec.ofNat_add, ← Nat.mul_succ]
    have fit : groupSlot k n ≤ 768 := by unfold groupSlot; omega
    refine fun _ => ⟨n + 1, by omega, by simpa only [List.length_set] using hu, ?_,
      getD_set_self (by omega), frame.store q fit, ?_, ?_⟩
    · intro i hi
      rw [getD_set_ne (by omega), same i hi]
    · intro j hj
      by_cases eq : j = n
      · subst j
        rw [Machine.load_store]
        exact claim
      rw [frame.previous _ _ ⟨by unfold groupSlot; omega, fit⟩]
      exact group _ (by omega)
    · intro i hi
      rw [frame.previous _ _ ⟨by unfold groupSlot at *; omega, fit⟩, kept _ hi]

end ZkEvm
