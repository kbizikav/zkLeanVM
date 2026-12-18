module

public import ZkEvm.LookupLoop

@[expose] public section

/-! The first fraction consumes the two values exported by the AIR evaluator. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def highPart := fun_fractions.body.drop 9

set_option maxRecDepth 8000 in
set_option maxHeartbeats 750000 in
private theorem bus_terms {l : List Word} (hl : 71 ≤ l.length)
    {kind : Word} (k : l.getD 0 0 = kind) {air : List EF} (ha : 2 ≤ air.length)
    (a : Arr m (l.getD 5 0) (air.map packed))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length → (∀ j, j < 41 → u.getD j 0 = l.getD j 0) →
      u.getD 41 0 = packed (tableNum kind air 0) → u.getD 42 0 = packed (air.getD 1 0) →
      u.getD 43 0 = Evm.bool (kind = 2#256) → K .next u m) :
    SExecs R env (highPart.take 4) l m K := by
  have m0 : m.load (l.getD 5 0 + 32#256) = packed (air.getD 0 0) := a.at (j := 0) (by omega)
  have m1 : m.load (l.getD 5 0 + 64#256) = packed (air.getD 1 0) := a.at (j := 1) (by omega)
  subst kind
  yul_run
  all_goals
    yul_locals
    subst_vars
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_ ?_
  all_goals yul_locals
  · rename_i neg
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at neg
    rw [tableNum, ite_eq_left rfl, ite_eq_right neg, ← subW_packed, packed_zero,
      sub_corrected, BitVec.sub_sub, m0]
    rfl
  · exact m1
  · rename_i pos
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not] at pos
    rw [tableNum, ite_eq_left rfl, ite_eq_left pos, m0]
  · exact m1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 700000 in
theorem fractions_bus (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {kind : Word} (k : l.getD 0 0 = kind) {air fs bs : List EF} {γ : EF} (ha : 2 ≤ air.length)
    (a : Arr m (l.getD 5 0) (air.map packed))
    (hc : (l.getD 4 0).toNat + 32 ≤ (l.getD 6 0).toNat)
    (gamma : m.load (l.getD 4 0) = packed γ)
    (rows : FractionRows m m (l.getD 6 0) (l.getD 7 0) (fractionCount kind) 0
      (tableNum kind air) (tableDen kind fs bs air γ))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 71 ≤ u.length → (∀ j, j < 41 → u.getD j 0 = l.getD j 0) →
      u.getD 43 0 = Evm.bool (kind = 2#256) →
      FractionRows m M (l.getD 6 0) (l.getD 7 0) (fractionCount kind) 1
        (tableNum kind air) (tableDen kind fs bs air γ) → K .next u M) :
    SExecs R env (highPart.take 6) l m K := by
  refine SExecs.append (a := highPart.take 4) (b := (highPart.drop 4).take 2) ?_
  refine bus_terms hl k ha a fun u hu same num fp isExec => ?_
  rw [andThen_next]
  yul_run using henv
  refine fun_sub_b_spec ?_
  rw [one_one]
  yul_run
  rw [same 6 (by decide), same 7 (by decide), same 4 (by decide), fp, num]
  have hi := fractionCount_pos kind
  have eq : ∀ w : Word, w + BitVec.ofNat 256 0 <<< 5 + 32#256 = w + 32#256 := by
    intro w
    rw [elemAddr]
  have eg := rows.gamma hi (x := packed (tableNum kind air 0)) hc
  rw [eq, gamma] at eg
  rw [eg, subW_packed]
  refine h _ _ hu same isExec ?_
  have written := rows.write hi rfl (y := packed (γ - air.getD 1 0)) (by rw [tableDen, ite_eq_left rfl])
  rw [eq, eq] at written
  exact written

end ZkEvm
