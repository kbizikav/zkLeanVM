module

public import ZkEvm.Challenger

@[expose] public section

/-! Allocation preserves the old memory outside the free-pointer slot. -/

namespace ZkEvm

open ZkLeanVM.Evm

variable {m m₁ m₂ : Machine} {u v : ℕ}

structure Growth (m m' : Machine) (count : ℕ) : Prop where
  next : m'.load 64#256 = m.load 64#256 + BitVec.ofNat 256 count
  kept : ∀ i, ¬(64 ≤ i ∧ i < 96) → ¬(free m ≤ i ∧ i < free m + count) → m'.byte i = m.byte i

theorem Growth.free_eq (a : Growth m m₁ u) (hf : free m + u < 2 ^ 256) :
    free m₁ = free m + u := by
  unfold free
  rw [a.next]
  exact toNat_addLit hf

theorem Growth.trans (a : Growth m m₁ u) (b : Growth m₁ m₂ v) (hf : free m + u < 2 ^ 256) :
    Growth m m₂ (u + v) := by
  have := a.free_eq hf
  refine ⟨?_, fun i hi ho => ?_⟩
  · rw [b.next, a.next, BitVec.add_assoc, BitVec.ofNat_add]
  · rw [b.kept i hi (by omega), a.kept i hi (by omega)]

theorem Growth.write (a : Growth m m₁ u) {addr : Word} (x : Word) (hf : 128 ≤ free m)
    (ha : free m ≤ addr.toNat) (hb : addr.toNat + 32 ≤ free m + u) :
    Growth m (m₁.store addr x) u := by
  have := c64
  refine ⟨?_, fun i h64 hreg => ?_⟩
  · rw [Machine.load_store_ne _ _ (by omega), a.next]
  · rw [Machine.byte_store_ne _ _ (by omega), a.kept i h64 hreg]

theorem Growth.read (a : Growth m m₁ u) {addr : Word}
    (ha : 96 ≤ addr.toNat) (hb : addr.toNat + 32 ≤ free m) : m₁.load addr = m.load addr :=
  load_kept fun i _ _ => a.kept i (by omega) (by omega)


theorem Growth.refl (m : Machine) : Growth m m 0 :=
  ⟨by rw [BitVec.add_zero], fun _ _ _ => rfl⟩

theorem Growth.start (m : Machine) (n : ℕ) :
    Growth m (m.store 64#256 (m.load 64#256 + BitVec.ofNat 256 n)) n :=
  ⟨Machine.load_store _ _ _, fun _ h _ => Machine.byte_store_ne _ _ (by have := c64; omega)⟩

end ZkEvm
