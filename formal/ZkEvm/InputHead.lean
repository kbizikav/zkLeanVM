module

public import ZkEvm.InputFrame

@[expose] public section

/-! Tuple bounds for the claims and challenges of evaluate. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


/-- A complete tuple head in the immutable calldata copy. The dynamic fields
can overlap other inputs, so their addresses are always relative to this head. -/
structure CopiedHead (env : Env) (p : Word) (src width : ℕ) : Prop where
  address : CopiedAt p src
  low : 4 ≤ src
  high : src + width ≤ env.calldata.size

variable {p : Word} {src width : ℕ}

theorem Copied.head {rel stop : Word} (image : Copied env m) (base : CopiedAt p src)
    (lo : 4 ≤ src) (hi : src ≤ env.calldata.size) (limit : width ≤ 160)
    (small : rel.toNat < 2 ^ 64) (last : stop.toNat = consEnd env)
    (guard : Evm.bool (stop < p + rel + BitVec.ofNat 256 width) = 0) :
    CopiedHead env (p + rel) (src + rel.toNat) width := by
  have bound := image.high
  unfold CopiedAt consData at base
  unfold consEnd consData maxMemory at bound
  have e : (p + rel).toNat = p.toNat + rel.toNat := by rw [BitVec.toNat_add]; omega
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, last, toNat_addLit (by omega), e] at guard
  unfold consEnd consData at guard
  exact ⟨by unfold CopiedAt consData; omega, by omega, by omega⟩

theorem CopiedHead.read (a : CopiedHead env p src width) (image : Copied env m)
    (i : ℕ) (hi : i + 32 ≤ width) :
    m.load (p + BitVec.ofNat 256 i) = cdw env (src + i) := by
  have bound := image.high
  have addr := a.address
  have := a.low
  have := a.high
  unfold CopiedAt consData at addr
  unfold consEnd consData maxMemory at bound
  refine image.read _ _ ?_ (by omega) (by omega)
  unfold CopiedAt consData
  rw [toNat_addLit (by omega)]
  omega

def arraySource (env : Env) (src i : ℕ) : ℕ := src + (cdw env (src + i)).toNat

theorem CopiedHead.dynamic (a : CopiedHead env p src width) (image : Copied env m)
    {stop : Word} (last : stop.toNat = consEnd env) (i : ℕ) (hi : i + 32 ≤ width)
    {Q : List Word → Machine → Prop}
    (h : ∀ q, ArrayInCopy env q (arraySource env src i) → Q [q] m) :
    SCall R env usr_array [p, m.load (p + BitVec.ofNat 256 i), stop] m Q := by
  rw [a.read image i hi]
  exact usr_array_spec image a.address a.low (by have := a.high; omega) last (h _)

end ZkEvm
