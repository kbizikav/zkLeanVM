module

public import ZkEvm.LookupAddress

@[expose] public section

/-! The inlined column selection in the optimized table loop. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def tableRoot := yesAt memLookup 3
def hashLookup := yesAt tableRoot 1

private theorem index_eq {i : ℕ} (hi : i < 33) {n : ℕ} (hn : n < 33) :
    BitVec.ofNat 256 i = BitVec.ofNat 256 n ↔ i = n := by
  constructor
  · intro h
    have v := congrArg BitVec.toNat h
    rw [ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)] at v
    exact v
  exact congrArg (BitVec.ofNat 256)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
private theorem hash_column {l : List Word} (hl : 71 ≤ l.length)
    {i : ℕ} (hi : i < 33) (idx : l.getD 45 0 = BitVec.ofNat 256 i) (empty : l.getD 49 0 = 0#256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length → (∀ j, j < 49 → u.getD j 0 = l.getD j 0) →
      u.getD 49 0 = BitVec.ofNat 256 (if i = 1 then 7 else if i = 5 then 8 else
        if i = 9 then 1 else if i = 17 then 2 else 0) → K .next u m) :
    SExecs R env (hashLookup.take 2) l m K := by
  yul_run
  all_goals
    yul_locals
    subst_vars
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_
  all_goals yul_locals
  all_goals
    simp (disch := decide) only [idx, empty, bool_ne_zero, bool_eq_zero, bool_eq_zero',
      decide_eq_true_iff, decide_eq_false_iff_not, not_not, index_eq hi] at *
    simp (disch := assumption) only [ite_eq_left, ite_eq_right]

def pick (m : Machine) (ptr : Word) (i : ℕ) : Word :=
  m.load (ptr + BitVec.ofNat 256 i <<< 5 + 32#256)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 550000 in
theorem hash_lookup {l : List Word} (hl : 71 ≤ l.length) {i : ℕ} (hi : i < 33)
    (idx : l.getD 45 0 = BitVec.ofNat 256 i) (empty : l.getD 49 0 = 0#256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length → (∀ j, j < 49 → u.getD j 0 = l.getD j 0) →
      u.getD 49 0 = BitVec.ofNat 256 (if i = 1 then 7 else if i = 5 then 8 else
        if i = 9 then 1 else if i = 17 then 2 else 0) →
      u.getD 50 0 = pick m (l.getD 3 0) (if i ≤ 16 then 9 + i else 77 + i) → K .next u m) :
    SExecs R env hashLookup l m K := by
  refine SExecs.append (a := hashLookup.take 2) (b := hashLookup.drop 2) ?_
  refine hash_column hl hi idx empty fun u hu keep col => ?_
  rw [andThen_next]
  yul_run
  all_goals
    yul_locals
    subst_vars
    refine h _ (by simpa only [List.length_set] using hu) (fun j hj => ?_) ?_ ?_
  all_goals yul_locals
  all_goals try exact keep _ (by omega)
  all_goals try exact col
  all_goals
    rename_i branch _
    simp only [bool_ne_zero, bool_eq_zero, bool_eq_zero', decide_eq_true_iff,
      decide_eq_false_iff_not, not_not] at branch
    rw [keep 45 (by decide), idx, BitVec.lt_def,
      ofNat_toNat_lt (x := i) (by omega), show (16#256 : Word).toNat = 16 from rfl] at branch
    rw [keep 3 (by decide), keep 45 (by decide), idx, ← BitVec.ofNat_add, pick]
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]

private theorem mod_five {i : ℕ} (hi : 0 < i) (hb : i < 33) :
    (BitVec.ofNat 256 i + ~~~0#256) % 5#256 = 0 ↔ (i - 1) % 5 = 0 := by
  have eq : (BitVec.ofNat 256 i + ~~~0#256).toNat = i - 1 := by
    rw [BitVec.toNat_add, ofNat_toNat_lt (by omega),
      show (~~~0#256 : Word).toNat = 2 ^ 256 - 1 by rfl]
    omega
  rw [← BitVec.toNat_inj, BitVec.toNat_umod, eq]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem ext_lookup {l : List Word} (hl : 71 ≤ l.length) {i : ℕ} (hi : 0 < i) (hb : i < 33)
    (idx : l.getD 45 0 = BitVec.ofNat 256 i) (empty : l.getD 49 0 = 0#256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 71 ≤ u.length → (∀ j, j < 49 → u.getD j 0 = l.getD j 0) →
      u.getD 49 0 = BitVec.ofNat 256
        (if (i - 1) % 5 = 0 then if i = 1 then 6 else if i = 6 then 7 else 13 else 0) →
      u.getD 50 0 = pick m (l.getD 3 0) (13 + i) → K .next u m) :
    SExecs R env (noAt tableRoot 1) l m K := by
  yul_run
  all_goals
    try yul_locals
    simp only [idx, bool_ne_zero, bool_eq_zero, decide_eq_true_iff, decide_eq_false_iff_not, mod_five hi hb] at *
    subst_vars
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_
  all_goals yul_locals
  all_goals try (rw [pick, ← BitVec.ofNat_add])
  all_goals
    simp (disch := decide) only [empty, bool_eq_zero', decide_eq_false_iff_not, not_not, index_eq hb] at *
    simp (disch := assumption) only [ite_eq_left, ite_eq_right]
  all_goals rfl

end ZkEvm
