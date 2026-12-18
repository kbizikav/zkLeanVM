module

public import ZkEvm.LookupTree

@[expose] public section

/-! The running weighted address advances once for each contiguous read. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def WeightedAddr (kind : Word) (fs bs : List EF) (i : ℕ) (w : Word) : Prop :=
  kind ≠ 2#256 → 0 < i → w = packed (bs.getD 0 0 * lookupAddr kind fs i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
private theorem weighted_step (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {kind : Word} (hk : ¬kind < 2#256) {i : ℕ} (hi : 0 < i) (hn : i < fractionCount kind)
    {fs bs : List EF} (hf : lookupWidth kind ≤ fs.length) (hb : 16 ≤ bs.length)
    (flat : Arr m (l.getD 3 0) (fs.map packed)) (beta : Arr m (l.getD 16 0) (bs.map packed))
    (prev : WeightedAddr kind fs bs (i - 1) (l.getD 44 0))
    (col : l.getD 49 0 = BitVec.ofNat 256 (lookupCol kind i))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length → (∀ j, j < 51 → j ≠ 44 → u.getD j 0 = l.getD j 0) →
      u.getD 44 0 = packed (bs.getD 0 0 * lookupAddr kind fs i) →
      u.getD 62 0 = u.getD 44 0 → K .next u m) :
    SExecs R env ((memLookup.drop 4).take 4) l m K := by
  have eb : m.load (l.getD 16 0 + 32#256) = packed (bs.getD 0 0) :=
    beta.at (j := 0) (by omega)
  have addr := lookup_address kind fs hi hn hk
  have small := (lookup_bounds hk hi hn).1
  have width : lookupWidth kind ≤ 110 := by unfold lookupWidth; split_ifs <;> decide
  have zero : l.getD 49 0 = 0 ↔ lookupCol kind i = 0 := by
    rw [col, ← BitVec.toNat_inj, ofNat_toNat_lt (by omega)]
    rfl
  yul_run using henv
  all_goals
    first | refine fun_add_b_spec ?_ | refine fun_mulPacked_spec ?_
    rw [one_one]
    yul_run using henv
    yul_locals
    subst_vars
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj ne => ?_) ?_ ?_
  all_goals yul_locals
  all_goals
    simp only [bool_eq_zero, bool_eq_zero', bool_ne_zero, decide_eq_true_iff,
      decide_eq_false_iff_not, not_not, zero] at *
  · rename_i step
    rw [ite_eq_left step] at addr
    rw [prev addr.1 (by have := addr.2.1; omega), eb, addW_packed, addr.2.2, mul_add, mul_one]
  · rename_i start
    rw [ite_eq_right start] at addr
    rw [eb, col, elemAddr, flat.at (small.trans_le hf), mulW_packed, addr]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1100000 in
theorem lookup_mem (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {kind : Word} (hk : ¬kind < 2#256) {i : ℕ} (hi : 0 < i) (hn : i < fractionCount kind)
    {fs bs : List EF} (hf : lookupWidth kind ≤ fs.length) (hb : 16 ≤ bs.length)
    (flat : Arr m (l.getD 3 0) (fs.map packed)) (beta : Arr m (l.getD 16 0) (bs.map packed))
    (k : l.getD 0 0 = kind) (isExec : l.getD 43 0 = Evm.bool (kind = 2#256))
    (idx : l.getD 45 0 = BitVec.ofNat 256 i)
    (prev : WeightedAddr kind fs bs (i - 1) (l.getD 44 0))
    (ordinary : ¬(kind = 2#256 ∧ i = 1))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length →
      (∀ j, j < 47 → j ≠ 42 → j ≠ 44 → u.getD j 0 = l.getD j 0) →
      u.getD 42 0 = packed (lookupFp kind fs bs i) →
      WeightedAddr kind fs bs i (u.getD 44 0) → K .next u m) :
    SExecs R env memLookup l m K := by
  refine SExecs.append (a := memLookup.take 4) (b := memLookup.drop 4) ?_
  refine lookup_tree hl hk hi hn k isExec idx hf flat fun u hu keep col val => ?_
  rw [andThen_next]
  refine SExecs.append (a := (memLookup.drop 4).take 4) (b := memLookup.drop 8) ?_
  refine weighted_step henv hu hk hi hn hf hb ?_ ?_ ?_ col ?_
  · rw [keep _ (by decide)]; exact flat
  · rw [keep _ (by decide)]; exact beta
  · rw [keep _ (by decide)]; exact prev
  intro v hv same addr value
  rw [andThen_next]
  have ptr : v.getD 16 0 = l.getD 16 0 :=
    (same _ (by decide) (by decide)).trans (keep _ (by decide))
  have b1 : m.load (l.getD 16 0 + 64#256) = packed (bs.getD 1 0) :=
    beta.at (j := 1) (by omega)
  have b15 : m.load (l.getD 16 0 + 512#256) = packed (bs.getD 15 0) :=
    beta.at (j := 15) (by omega)
  yul_run using henv
  repeat
    first | refine fun_add_b_spec ?_ | refine fun_mulPacked_spec ?_
    rw [one_one]
    yul_run using henv
  yul_locals
  subst_vars
  refine h _ (by simpa only [List.length_set] using hv) (fun j hj a b => ?_) ?_ (fun _ _ => ?_)
  all_goals yul_locals
  · exact (same _ (by omega) b).trans (keep _ (by omega))
  · rw [value, addr, ptr, b1, b15, same 50 (by decide) (by decide), val, mulW_packed,
      addW_packed, addW_packed, lookupFp, ite_eq_right ordinary]
  · exact addr

end ZkEvm
