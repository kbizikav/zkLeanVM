module

public import ZkEvm.LookupTurn

@[expose] public section

/-! The numerator word is already in memory when the lookup runs. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


private theorem after_num {initial : Machine} {nums dens p : Word} {n i : ℕ}
    {f g : ℕ → EF} {xs : List EF} (rows : FractionRows initial m nums dens n i f g)
    (hi : i < n) (arr : Arr initial p (xs.map packed))
    (before : p.toNat + 32 + 32 * xs.length ≤ nums.toNat) :
    Arr (m.store (nums + BitVec.ofNat 256 i <<< 5 + 32#256) (packed 1)) p (xs.map packed) := by
  have db := rows.den.2.1
  have := rows.before
  rw [fractionWords_length] at db
  have := elem_toNat (p := nums) (j := i) (by omega)
  refine (rows.array arr before).same ?_
  intro b _ upper
  rw [List.length_map] at upper
  exact Machine.byte_store_ne _ _ (Or.inl (by omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1100000 in
theorem lookup_store (henv : env.self.funs = funs) {initial : Machine}
    {l : List Word} (hl : 71 ≤ l.length)
    {kind : Word} (hk : ¬kind < 2#256) {fs bs air : List EF} {γ : EF}
    (hf : lookupWidth kind ≤ fs.length) (hb : 16 ≤ bs.length)
    (flat : Arr initial (l.getD 3 0) (fs.map packed))
    (beta : Arr initial (l.getD 16 0) (bs.map packed))
    (hc : (l.getD 4 0).toNat + 32 ≤ (l.getD 6 0).toNat)
    (gamma : initial.load (l.getD 4 0) = packed γ)
    (ff : (l.getD 3 0).toNat + 32 + 32 * fs.length ≤ (l.getD 6 0).toNat)
    (fb : (l.getD 16 0).toNat + 32 + 32 * bs.length ≤ (l.getD 6 0).toNat)
    (k : l.getD 0 0 = kind) (isExec : l.getD 43 0 = Evm.bool (kind = 2#256))
    {i : ℕ} (hi : 0 < i) (hn : i < fractionCount kind)
    (idx : l.getD 45 0 = BitVec.ofNat 256 i)
    (prev : WeightedAddr kind fs bs (i - 1) (l.getD 44 0))
    (rows : FractionRows initial m (l.getD 6 0) (l.getD 7 0) (fractionCount kind) i
      (tableNum kind air) (tableDen kind fs bs air γ))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (v : List Word) M, 71 ≤ v.length →
      (∀ j, j < 46 → j ≠ 42 → j ≠ 44 → v.getD j 0 = l.getD j 0) →
      WeightedAddr kind fs bs i (v.getD 44 0) →
      FractionRows initial M (l.getD 6 0) (l.getD 7 0) (fractionCount kind) (i + 1)
        (tableNum kind air) (tableDen kind fs bs air γ) → K .next v M) :
    SExecs R env highBody l m K := by
  refine SExecs.append (a := highBody.take 2) (b := highBody.drop 2) ?_
  generalize rest : highBody.drop 2 = ss
  yul_run
  yul_locals
  subst_vars
  rw [idx, ← packed_one]
  refine SExecs.append (a := (highBody.drop 2).take 4) (b := highBody.drop 6) ?_
  refine lookup_turn henv ?_ hk hi hn hf hb ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [List.length_set] using hl
  · yul_locals
    exact after_num rows hn flat ff
  · yul_locals
    exact after_num rows hn beta fb
  · yul_locals
  · yul_locals
    exact isExec
  · yul_locals
    exact idx
  · yul_locals
    exact prev
  intro v hv same fp next
  rw [andThen_next]
  yul_run using henv
  refine fun_sub_d_spec ?_
  rw [one_one]
  yul_run
  rw [same 4 (by decide) (by decide) (by decide), same 7 (by decide) (by decide) (by decide),
    same 46 (by decide) (by decide) (by decide), fp]
  yul_locals
  rw [rows.gamma hn hc, gamma, subW_packed]
  refine h v _ hv (fun j hj a b => ?_) next (rows.write hn ?_ ?_)
  · rw [same j (by omega) a b]
    yul_locals
  · rw [tableNum, ite_eq_right hi.ne']
  · rw [tableDen, ite_eq_right hi.ne']

end ZkEvm
