module

public import ZkEvm.Hypercube

@[expose] public section

/-! The inner loop of the equality table reads its old entry before writing its two children. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


/-- Solidity emits the sweep once as a function and once inlined with
different locals and a nonzero point offset. The field arithmetic is shared. -/
inductive EqSide where
  | prefix
  | suffix

def EqSide.locals : EqSide → ℕ | .prefix => 26 | .suffix => 56
def EqSide.base : EqSide → ℕ | .prefix => 0 | .suffix => 10
def EqSide.dest : EqSide → ℕ | .prefix => 2 | .suffix => 13
def EqSide.source : EqSide → ℕ | .prefix => 0 | .suffix => 1
def EqSide.count : EqSide → ℕ | .prefix => 1 | .suffix => 10
def EqSide.outer : EqSide → List Stmt
  | .prefix => loopAt fun_eqTable.body 7
  | .suffix => loopAt fun_evaluateBaseHypercube.body 20

def EqSide.inner (s : EqSide) := loopAt s.outer 5

/-- Loop-invariant parts of the second operand of the inlined multiplication. -/
structure EqOperand (s : EqSide) (l : List Word) (p : EF) : Prop where
  odd : l.getD (s.base + 8) 0 = packed p >>> 128 &&& 1461501636990620551361974531748726005748293697535#256
  top : l.getD (s.base + 9) 0 = packed p >>> 224
  even : l.getD (s.base + 10) 0 = 1461501636990620551361974531748726005748293697535#256 &&& packed p >>> 96

private theorem lastIndex (a : ℕ) :
    BitVec.ofNat 256 (a + 1) +
      115792089237316195423570985008687907853269984665640564039457584007913129639935#256 =
    BitVec.ofNat 256 a := by
  rw [BitVec.ofNat_add]
  exact add_one_not _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2800000 in
private theorem eq_product {s : EqSide} {l : List Word} (hl : s.locals ≤ l.length)
    {a : ℕ} {p x : EF} (op : EqOperand s l p) (idx : l.getD (s.base + 7) 0 = BitVec.ofNat 256 (a + 1))
    (cell : m.load (l.getD s.dest 0 + BitVec.ofNat 256 a <<< 5 + 32#256) = packed x)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, s.locals ≤ u.length → (∀ j, j < s.base + 11 → u.getD j 0 = l.getD j 0) →
      u.getD (s.base + 11) 0 = packed x → u.getD (s.base + 23) 0 = packed (x * p) → K .next u m) :
    SExecs R env (s.inner.take 13) l m K := by
  obtain ⟨odd, top, even⟩ := op
  cases s <;> simp only [EqSide.locals, EqSide.base, EqSide.dest, Nat.reduceAdd] at *
  all_goals
    yul_run
    yul_locals
    rename_i v11 h11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_ ?_
    all_goals yul_locals
    · rw [h11, idx, lastIndex, cell]
    · rw [idx, lastIndex, cell] at h11
      simp only [h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11,
        odd, top, even]
      rw [← mulW_packed]
      exact (mulW_expansion (packed x) (packed p)).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem eq_children {s : EqSide} {l : List Word} (hl : s.locals ≤ l.length)
    {a : ℕ} {p x : EF} (op : EqOperand s l p) (idx : l.getD (s.base + 7) 0 = BitVec.ofNat 256 (a + 1))
    (cell : m.load (l.getD s.dest 0 + BitVec.ofNat 256 a <<< 5 + 32#256) = packed x)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ v : List Word, s.locals ≤ v.length → (∀ j, j < s.base + 11 → v.getD j 0 = l.getD j 0) →
      K .next v ((m.store (l.getD s.dest 0 + BitVec.ofNat 256 (2 * a) <<< 5 + 32#256)
        (packed (x - x * p))).store
        (l.getD s.dest 0 + BitVec.ofNat 256 (2 * a + 1) <<< 5 + 32#256) (packed (x * p)))) :
    SExecs R env s.inner l m K := by
  rw [← List.take_append_drop 13 s.inner]
  refine SExecs.append ?_
  refine eq_product hl op idx cell fun u hu same prev product => ?_
  rw [andThen_next]
  have dst : s.dest < s.base + 11 := by cases s <;> decide
  generalize kEq : s.base + 7 = k at idx
  have fst : u.getD k 0 <<< 1 +
      115792089237316195423570985008687907853269984665640564039457584007913129639934#256 =
      BitVec.ofNat 256 (2 * a) := by
    rw [same _ (by omega), idx, shl1, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, add_two_back]
  have snd : u.getD k 0 <<< 1 +
      115792089237316195423570985008687907853269984665640564039457584007913129639935#256 =
      BitVec.ofNat 256 (2 * a + 1) := by
    rw [same _ (by omega), idx, shl1, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add,
      BitVec.ofNat_add]
    exact add_two_not _
  have sub := sub_corrected (u.getD (s.base + 11) 0) (u.getD (s.base + 23) 0)
  have addr := same _ dst
  subst k
  cases s <;> simp only [EqSide.locals, EqSide.base, EqSide.dest, Nat.reduceAdd] at *
  all_goals
    yul_run
    yul_locals
    rename_i h24 d h25 _ _
    rw [h24, h25, ← sub, fst, snd, addr, prev, product, subW_packed]
    refine h _ (by simpa only [List.length_set] using hu) (fun j hj => ?_)
    yul_locals
    exact same j hj

end ZkEvm
