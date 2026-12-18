module

public import ZkEvm.Stir
public import ZkEvm.Growth

@[expose] public section

/-! Each extension weight has three cached words. A 32-element row uses consecutive tables. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


private theorem row_words (m : Machine) (ptr : Word) {i : ℕ} (hi : i < 16) :
    wLoAt m ptr i = m.load (ptr + BitVec.ofNat 256 (96 * i)) ∧
    wHiAt m ptr i = m.load (ptr + BitVec.ofNat 256 (96 * i) + 32#256) ∧
    wMixAt m ptr i = m.load (ptr + BitVec.ofNat 256 (96 * i) + 64#256) := by
  interval_cases i <;> simp only [wLoAt, wHiAt, wMixAt, Nat.reduceMul, BitVec.add_zero,
    and_self]

theorem RowW.kept {M : Machine} {ptr : Word} {ws : ℕ → EF} (hw : RowW m ptr ws)
    (hp : ptr.toNat + 1536 < 2 ^ 256)
    (hk : ∀ i, ptr.toNat ≤ i → i < ptr.toNat + 1536 → M.byte i = m.byte i) : RowW M ptr ws := by
  intro j hj
  have entry := hw j hj
  obtain ⟨a, b, c⟩ := row_words M ptr hj
  obtain ⟨x, y, z⟩ := row_words m ptr hj
  have addr : (ptr + BitVec.ofNat 256 (96 * j)).toNat = ptr.toNat + 96 * j :=
    toNat_addLit (by omega)
  have mid : (ptr + BitVec.ofNat 256 (96 * j) + 32#256).toNat = ptr.toNat + 96 * j + 32 := by
    rw [toNat_addLit (by omega), addr]
  have last : (ptr + BitVec.ofNat 256 (96 * j) + 64#256).toNat = ptr.toNat + 96 * j + 64 := by
    rw [toNat_addLit (by omega), addr]
  rw [x, y, z] at entry
  rw [a, b, c, load_kept (fun i lo hi => hk i (by omega) (by omega)),
    load_kept (fun i lo hi => hk i (by omega) (by omega)),
    load_kept (fun i lo hi => hk i (by omega) (by omega))]
  exact entry

def rowBytes (ps : List EF) : ℕ :=
  if ps.length = 4 then 1536 else if ps.length = 5 then 3072 else 0

theorem PrepRow.kept {M : Machine} {ptr : Word} {ps : List EF} (h : PrepRow m ptr ps)
    (hp : ptr.toNat + rowBytes ps < 2 ^ 256)
    (hk : ∀ i, ptr.toNat ≤ i → i < ptr.toNat + rowBytes ps → M.byte i = m.byte i) :
    PrepRow M ptr ps := by
  constructor
  · intro e
    simp only [rowBytes, e, ite_true] at hp hk
    exact (h.1 e).kept hp hk
  · intro e
    simp only [rowBytes, e, ite_true, show ¬(5 : ℕ) = 4 by decide, ite_false] at hp hk
    have top : (ptr + 1536#256).toNat = ptr.toNat + 1536 := toNat_addLit (by omega)
    exact ⟨(h.2 e).1.kept (by omega) (fun i lo hi => hk i lo (by omega)),
      (h.2 e).2.kept (by omega) (fun i lo hi => hk i (by omega) (by omega))⟩

theorem prepare_weights_spec (hf : 128 ≤ free m) (fit : free m < 2 ^ 64)
    {src : Word} (hs : 96 ≤ src.toNat ∧ src.toNat + 512 ≤ free m)
    {ws : ℕ → EF} (input : ∀ j, j < 16 →
      m.load (src + BitVec.ofNat 256 (32 * j)) = packed (ws j))
    {Q : List Word → Machine → Prop}
    (h : ∀ M, Growth m M 1536 → RowW M (m.load 64#256) ws → Q [m.load 64#256] M) :
    SCall R env fun_prepareRowWeights [src] m Q := by
  refine fun_prepareRowWeights_spec hf fit hs fun M row next keep =>
    h M ⟨next, keep⟩ (fun j hj => ?_)
  have entry := row j hj
  obtain ⟨a, b, c⟩ := row_words M (m.load 64#256) hj
  rw [shl5, input j hj] at entry
  rw [a, b, c]
  exact entry

end ZkEvm
