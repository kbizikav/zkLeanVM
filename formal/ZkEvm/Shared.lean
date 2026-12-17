module

public import ZkEvm.Statement

@[expose] public section

/-!
# The weights' shared context

The contracts compute a statement's factor that does not depend on its selectors, `eq` or the
next-row polynomial of its point and the end of the folding point, once for each point: the
context keeps an entry for each pointer it has seen, with flags that say which of the two values
it holds. `Shared` is what the entries must satisfy for the kept values to be right, and
`Shared.upd` checks that replacing one entry preserves the invariant.
An entry not yet in use must have its flags zero: `Shared.unused`.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The middle running value is `eq` of the first coordinates. -/
theorem nextAt_eq (xs ys : List EF) : ∀ k, k ≤ xs.length → k ≤ ys.length →
    (nextAt xs ys k).2.1 =
      prod ((List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) xs ys).take k) := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro h1 h2
    rw [eqPoly_take xs ys (by omega) (by omega), ← ih (by omega) (by omega)]
    rfl

/-- The weights' shared context in the memory: `es` are its entries, the first `cnt` of them in
use. An entry in use points at a statement's point, below `lo`, and holds `eq` or the next-row
polynomial of that point and the end of `ys` once its flag says so. -/
structure Shared (m : Machine) (ctx C : Word) (ys : List EF) (es : List Word) (cnt lo : ℕ) :
    Prop where
  ptr : m.load (ctx + 64#256) = C
  arr : Arr m C es
  count : m.load (ctx + 96#256) = BitVec.ofNat 256 cnt
  le : cnt ≤ es.length
  lo96 : 96 ≤ lo
  ctxb : lo ≤ ctx.toNat ∧ ctx.toNat + 128 ≤ free m
  arrb : lo ≤ C.toNat ∧ C.toNat + 32 + 32 * es.length ≤ free m ∧
    (ctx.toNat + 128 ≤ C.toNat ∨ C.toNat + 32 + 32 * es.length ≤ ctx.toNat + 64)
  ent : ∀ i, i < es.length → lo ≤ (es.getD i 0).toNat ∧ (es.getD i 0).toNat + 128 ≤ free m ∧
    ((es.getD i 0).toNat + 128 ≤ ctx.toNat + 64 ∨ ctx.toNat + 128 ≤ (es.getD i 0).toNat) ∧
    ((es.getD i 0).toNat + 128 ≤ C.toNat ∨ C.toNat + 32 + 32 * es.length ≤ (es.getD i 0).toNat)
  disj : ∀ i j, i < j → j < es.length → (es.getD i 0).toNat + 128 ≤ (es.getD j 0).toNat ∨
    (es.getD j 0).toNat + 128 ≤ (es.getD i 0).toNat
  used : ∀ i, i < cnt → ∃ xs : List EF, Arr m (m.load (es.getD i 0)) (xs.map packed) ∧
    96 ≤ (m.load (es.getD i 0)).toNat ∧ (m.load (es.getD i 0)).toNat + 32 + 32 * xs.length ≤ lo ∧
    (m.load (es.getD i 0 + 96#256) &&& 1#256 ≠ 0 → m.load (es.getD i 0 + 32#256) =
      packed (eqPoly xs (ys.drop (ys.length - xs.length)))) ∧
    (m.load (es.getD i 0 + 96#256) &&& 2#256 ≠ 0 → m.load (es.getD i 0 + 64#256) =
      packed (nextMle xs (ys.drop (ys.length - xs.length))))
  unused : ∀ i, cnt ≤ i → i < es.length → m.load (es.getD i 0 + 96#256) = 0

/-- The context after one entry and the count are written, and the memory above the free pointer
with it. -/
theorem Shared.upd {m' : Machine} {ctx C : Word} {ys : List EF} {es : List Word}
    {cnt cnt' lo k : ℕ} (hS : Shared m ctx C ys es cnt lo) (hk : k < es.length)
    (hc : cnt' = cnt ∧ k < cnt ∨ cnt' = cnt + 1 ∧ k = cnt)
    (hf : free m ≤ free m')
    (hm : ∀ i, 96 ≤ i → i < free m →
      ¬((es.getD k 0).toNat ≤ i ∧ i < (es.getD k 0).toNat + 128) →
      ¬(ctx.toNat + 96 ≤ i ∧ i < ctx.toNat + 128) → m'.byte i = m.byte i)
    (hcount : m'.load (ctx + 96#256) = BitVec.ofNat 256 cnt')
    {xs : List EF} (hX : Arr m (m'.load (es.getD k 0)) (xs.map packed))
    (hXb : 96 ≤ (m'.load (es.getD k 0)).toNat ∧
      (m'.load (es.getD k 0)).toNat + 32 + 32 * xs.length ≤ lo)
    (h1 : m'.load (es.getD k 0 + 96#256) &&& 1#256 ≠ 0 → m'.load (es.getD k 0 + 32#256) =
      packed (eqPoly xs (ys.drop (ys.length - xs.length))))
    (h2 : m'.load (es.getD k 0 + 96#256) &&& 2#256 ≠ 0 → m'.load (es.getD k 0 + 64#256) =
      packed (nextMle xs (ys.drop (ys.length - xs.length)))) :
    Shared m' ctx C ys es cnt' lo := by
  obtain ⟨hctx1, hctx2⟩ := hS.ctxb
  obtain ⟨harr1, harr2, harr3⟩ := hS.arrb
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hS.ent k hk
  have hl := hS.lo96
  have ht0 : free m < 2 ^ 256 := (m.load 64#256).isLt
  have hle := hS.le
  have t64 := toNat_addLit (a := ctx) (k := 64) (by omega)
  have t96 := toNat_addLit (a := ctx) (k := 96) (by omega)
  have hother : ∀ i, i < es.length → i ≠ k →
      (es.getD i 0).toNat + 128 ≤ (es.getD k 0).toNat ∨
        (es.getD k 0).toNat + 128 ≤ (es.getD i 0).toNat := fun i hi hik => by
    rcases Nat.lt_or_gt_of_ne hik with h | h
    · exact hS.disj i k h hk
    · exact (hS.disj k i h hi).symm
  have hkeep : ∀ i, i < es.length → i ≠ k → ∀ o, o ≤ 96 →
      m'.load (es.getD i 0 + BitVec.ofNat 256 o) = m.load (es.getD i 0 + BitVec.ofNat 256 o) :=
    fun i hi hik o ho => by
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hS.ent i hi
      have := hother i hi hik
      have tno := toNat_addLit (a := es.getD i 0) (k := o) (by omega)
      exact load_kept fun j j1 j2 => hm j (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, hcount, by omega, hl, ⟨hctx1, by omega⟩, ⟨harr1, by omega, harr3⟩,
    fun i hi => ?_, hS.disj, fun i hi => ?_, fun i h1 h2 => ?_⟩
  · rw [load_kept fun j j1 j2 => hm j (by omega) (by omega) (by omega) (by omega)]
    exact hS.ptr
  · exact Arr.same hS.arr fun j j1 j2 => hm j (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨hi1, hi2, hi3, hi4⟩ := hS.ent i hi
    exact ⟨hi1, by omega, hi3, hi4⟩
  · by_cases hik : i = k
    · subst hik
      exact ⟨xs, Arr.same hX fun j j1 j2 => hm j (by omega)
        (by rw [List.length_map] at j2; omega) (by rw [List.length_map] at j2; omega)
        (by rw [List.length_map] at j2; omega), hXb.1, hXb.2, h1, h2⟩
    · have hic : i < cnt := by omega
      obtain ⟨zs, hz1, hz2, hz3, hz4, hz5⟩ := hS.used i hic
      have e0 := hkeep i (by omega) hik 0 (by omega)
      have e32 := hkeep i (by omega) hik 32 (by omega)
      have e64 := hkeep i (by omega) hik 64 (by omega)
      have e96 := hkeep i (by omega) hik 96 (by omega)
      rw [show es.getD i 0 + BitVec.ofNat 256 0 = es.getD i 0 from BitVec.add_zero _] at e0
      rw [e0]
      refine ⟨zs, Arr.same hz1 fun j j1 j2 => hm j (by omega)
        (by rw [List.length_map] at j2; omega) (by rw [List.length_map] at j2; omega)
        (by rw [List.length_map] at j2; omega), hz2, hz3, ?_, ?_⟩
      · rw [show (96#256 : Word) = BitVec.ofNat 256 96 from rfl,
          show (32#256 : Word) = BitVec.ofNat 256 32 from rfl, e96, e32]
        exact hz4
      · rw [show (96#256 : Word) = BitVec.ofNat 256 96 from rfl,
          show (64#256 : Word) = BitVec.ofNat 256 64 from rfl, e96, e64]
        exact hz5
  · have e96 := hkeep i h2 (by omega) 96 (by omega)
    rw [show (96#256 : Word) = BitVec.ofNat 256 96 from rfl, e96]
    exact hS.unused i (by omega) h2

/-- The first flag's bit leaves the second's. -/
theorem or1_and2 (f : Word) : (f ||| 1#256) &&& 2#256 = f &&& 2#256 := by
  rw [BitVec.and_comm, BitVec.and_or_distrib_left, show (2#256 : Word) &&& 1#256 = 0#256 from rfl,
    BitVec.or_zero, BitVec.and_comm]

/-- The memory holds one list of field elements at a pointer. -/
theorem Arr.inj {p : Word} {xs zs : List EF} (h1 : Arr m p (xs.map packed))
    (h2 : Arr m p (zs.map packed)) : xs = zs := by
  have hl : xs.length = zs.length := by
    have a := h1.1
    have b := h2.1
    rw [List.length_map] at a b
    omega
  refine List.ext_getElem hl fun j j1 j2 => ?_
  have a := h1.at j1
  have b := h2.at j2
  rw [a] at b
  have := packed_inj b
  rwa [List.getD_eq_getElem _ _ j1, List.getD_eq_getElem _ _ j2] at this

end ZkEvm
