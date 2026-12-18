module

public import ZkEvm.Hypercube

@[expose] public section

/-! A descending sweep expands an equality table in place without losing unread entries. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def EqCells (m N : Machine) (ps : List EF) (i n : ℕ) : Prop :=
  ∀ k, k < n → N.load (m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256) =
    packed ((evalEq (ps.take i)).getD k 0)

structure EqStage (m M N : Machine) (num : Word) (ps : List EF) (i j : ℕ) : Prop where
  prev : EqCells m N ps i j
  next : ∀ k, 2 * j ≤ k → k < 2 ^ (i + 1) →
    N.load (m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256) =
      packed ((evalEq (ps.take (i + 1))).getD k 0)
  frame : TabFr m M N num

theorem EqStage.advance {M N : Machine} {num : Word} {ps : List EF} {i a : ℕ}
    (hf : 128 ≤ free m) (fit : free m + 32 + 32 * 2 ^ (i + 1) < 2 ^ 64)
    (hi : i < ps.length) (ha : a < 2 ^ i) (stage : EqStage m M N num ps i (a + 1)) :
    let x := (evalEq (ps.take i)).getD a 0
    let p := ps.getD i 0
    EqStage m M ((N.store (m.load 64#256 + BitVec.ofNat 256 (2 * a) <<< 5 + 32#256)
      (packed (x - x * p))).store (m.load 64#256 + BitVec.ofNat 256 (2 * a + 1) <<< 5 + 32#256)
      (packed (x * p))) num ps i a := by
  have fm : free m = (m.load 64#256).toNat := rfl
  have hlen : (evalEq (ps.take i)).length = 2 ^ i := by
    rw [evalEq_length, List.length_take, Nat.min_eq_left hi.le]
  have split :
      (evalEq (ps.take (i + 1))).getD (2 * a) 0 =
        (evalEq (ps.take i)).getD a 0 * (1 - ps.getD i 0) ∧
      (evalEq (ps.take (i + 1))).getD (2 * a + 1) 0 =
        (evalEq (ps.take i)).getD a 0 * ps.getD i 0 := by
    rw [evalEq_take_succ hi]
    exact getD_flatMap_pair _ _ _ a (by rw [hlen]; exact ha)
  have twice := pow_succ (2 : ℕ) i
  have addr : ∀ k, k < 2 ^ (i + 1) → (m.load 64#256).toNat + 32 * k + 32 < 2 ^ 64 :=
    fun _ _ => by omega
  dsimp only
  refine ⟨fun k hk => ?_, fun k lo top => ?_, (stage.frame.store _ hf (by omega)).store _ hf (by omega)⟩
  · rw [load_store_elem _ _ (addr _ (by omega)) (addr _ (by omega)) (by omega),
      load_store_elem _ _ (addr _ (by omega)) (addr _ (by omega)) (by omega)]
    exact stage.prev k (by omega)
  · by_cases even : k = 2 * a
    · subst k
      rw [load_store_elem _ _ (addr _ (by omega)) (addr _ (by omega)) (by omega),
        Machine.load_store, split.1, mul_sub, mul_one]
    by_cases odd : k = 2 * a + 1
    · subst k
      rw [Machine.load_store, split.2]
    rw [load_store_elem _ _ (addr _ (by omega)) (addr _ (by omega)) (by omega),
      load_store_elem _ _ (addr _ (by omega)) (addr _ (by omega)) (by omega)]
    exact stage.next k (by omega) top

end ZkEvm
