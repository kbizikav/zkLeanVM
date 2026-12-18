module

public import ZkEvm.ExecutionRows

@[expose] public section

/-! Three iterations store the address flags and the actual operand values in separate arrays. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def fpIndex (j : ℕ) := if j = 2 then 14 else 15

def addrFlag (xs : List EF) (i : ℕ) : EF :=
  1 - xs.getD (11 + i) 0 - xs.getD (fpIndex i) 0

def operand (xs : List EF) (i : ℕ) : EF :=
  xs.getD (11 + i) 0 * xs.getD (8 + i) 0 + addrFlag xs i * xs.getD (5 + i) 0 +
    xs.getD (fpIndex i) 0 * (xs.getD 1 0 + xs.getD (8 + i) 0)

structure AirCache (m M : Machine) (xs : List EF) (k : ℕ) : Prop where
  flags : ∀ i, i < k → M.load (airFlags m + BitVec.ofNat 256 (32 * i)) = packed (addrFlag xs i)
  values : ∀ i, i < k → M.load (airOperands m + BitVec.ofNat 256 (32 * i)) = packed (operand xs i)

variable {M T : Machine} {xs ys bs : List EF} {out : List Word} {k : ℕ}

theorem AirSt.offsets (s : AirSt m M out) (hk : k < 3) :
    (airFlags m + BitVec.ofNat 256 (32 * k)).toNat = free m + 544 + 32 * k ∧
    (airOperands m + BitVec.ofNat 256 (32 * k)).toNat = free m + 640 + 32 * k := by
  have lim := s.high
  obtain ⟨_, a, b⟩ := s.positions
  exact ⟨by rw [toNat_addLit (by omega), a], by rw [toNat_addLit (by omega), b]⟩

theorem AirCache.kept (c : AirCache m M xs 3) (s : AirSt m M out)
    (same : AirKept m M T) : AirCache m T xs 3 := by
  constructor
  · intro j hj
    have := (s.offsets hj).1
    rw [load_kept (fun i lo hi => same i (by omega) (by omega)), c.flags j hj]
  · intro j hj
    have := (s.offsets hj).2
    rw [load_kept (fun i lo hi => same i (by omega) (by omega)), c.values j hj]

theorem AirCache.advance (s : AirSt m M out) (c : AirCache m M xs k) (hk : k < 3) :
    let N := (M.store (airFlags m + BitVec.ofNat 256 (32 * k)) (packed (addrFlag xs k))).store
      (airOperands m + BitVec.ofNat 256 (32 * k)) (packed (operand xs k))
    AirSt m N out ∧ AirCache m N xs (k + 1) := by
  dsimp only
  obtain ⟨a, b⟩ := s.offsets hk
  refine ⟨(s.store _ (by omega) (by omega)).store _ (by omega) (by omega),
    fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨a', b'⟩ := s.offsets (k := j) (by omega)
    rw [Machine.load_store_ne _ _ (by omega)]
    by_cases e : j = k
    · rw [e, Machine.load_store]
    · rw [Machine.load_store_ne _ _ (by omega)]
      exact c.flags j (by omega)
  · obtain ⟨a', b'⟩ := s.offsets (k := j) (by omega)
    by_cases e : j = k
    · rw [e, Machine.load_store]
    · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact c.values j (by omega)

theorem ExecutionRows.index (r : ExecutionRows m xs ys bs) (s : AirSt m M out)
    (n : 20 ≤ xs.length) (i : ℕ) (hi : i < 20) :
    M.load (M.load 640#256 + BitVec.ofNat 256 i <<< 5 + 32#256) = packed (xs.getD i 0) := by
  rw [elemAddr, r.col s n i hi]

theorem AirCache.first (c : AirCache m M xs 3) :
    M.load (airOperands m) = packed (operand xs 0) := by
  have e := c.values 0 (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at e
  exact e

end ZkEvm
