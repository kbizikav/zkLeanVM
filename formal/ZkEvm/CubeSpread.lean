module

public import ZkEvm.Hypercube

@[expose] public section

/-! Each low weight occupies two radix-80 words in the scratch space above the free pointer. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def Spread (m : Machine) (base : ℕ) (weights : List EF) (k : ℕ) : Prop :=
  ∀ j, j < k →
    m.load (BitVec.ofNat 256 (base + 64 * j)) = radLo (packed (weights.getD j 0)) ∧
    m.load (BitVec.ofNat 256 (base + 64 * j + 32)) = radHi (packed (weights.getD j 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem cube_spread {l : List Word} (hl : 56 ≤ l.length)
    {p : Word} {ws : List EF} (arr : Arr m p (ws.map packed))
    (low : p.toNat + 32 + 32 * ws.length ≤ free m) (lim : free m < 2 ^ 64)
    (small : ws.length ≤ 2 ^ 16)
    (stop : (l.getD 39 0).toNat = free m + 64 * ws.length)
    (src : l.getD 40 0 = p + 32#256) (ptr : l.getD 41 0 = m.load 64#256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 56 ≤ u.length → (∀ j, j < 40 → u.getD j 0 = l.getD j 0) →
      Spread M (free m) ws ws.length → (∀ i, i < free m → M.byte i = m.byte i) → K .next u M) :
    SExecs R env ((fun_evaluateBaseHypercube.body.drop 27).take 1) l m K := by
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ k : ℕ, k ≤ ws.length ∧ 56 ≤ u.length ∧
    (∀ j, j < 40 → u.getD j 0 = l.getD j 0) ∧
    u.getD 40 0 = BitVec.ofNat 256 (p.toNat + 32 + 32 * k) ∧
    u.getD 41 0 = BitVec.ofNat 256 (free m + 64 * k) ∧
    Spread T (free m) ws k ∧ (∀ i, i < free m → T.byte i = m.byte i)) ?_ ?_
  · refine ⟨0, Nat.zero_le _, hl, fun _ _ => rfl, ?_, ?_, fun _ h => False.elim (by omega),
      fun _ _ => rfl⟩
    · rw [src, elem_ofNat (by omega), elemAddr]
    · rw [ptr, Nat.mul_zero, Nat.add_zero, free, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rintro u T ⟨k, hk, hu, same, rd, wr, prev, kept⟩
  yul_run
  · rename_i done
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, wr, ofNat_toNat_lt (by omega),
      same 39 (by decide), stop] at done
    have : k = ws.length := by omega
    subst k
    exact h u T hu same prev kept
  yul_locals
  rename_i more _ c hc r w _ _ hr hw
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, wr, ofNat_toNat_lt (by omega),
    same 39 (by decide), stop] at more
  have hk' : k < ws.length := by omega
  have hq := elem_toNat (p := p) (j := k) (by omega)
  rw [rd, elem_ofNat (by omega), load_kept (fun b h1 h2 => kept b (by omega)),
    arr.2.2 k (by rw [List.length_map]; omega), getD_map_packed hk'] at hc
  rw [rd, ← BitVec.ofNat_add] at hr
  rw [wr, ← BitVec.ofNat_add] at hw
  subst c r w
  have a0 := ofNat_toNat_lt (x := free m + 64 * k) (by omega)
  have a1 := ofNat_toNat_lt (x := free m + 64 * k + 32) (by omega)
  rw [wr, ← BitVec.ofNat_add]
  refine fun _ => ⟨k + 1, hk', ?_, fun j hj => ?_, ?_, ?_, fun j hj => ?_, fun b hb => ?_⟩
  · simpa only [List.length_set] using hu
  · yul_locals
    exact same j hj
  · rw [show p.toNat + 32 + 32 * (k + 1) = p.toNat + 32 + 32 * k + 32 from by omega]
  · rw [show free m + 64 * (k + 1) = free m + 64 * k + 64 from by omega]
  · by_cases hjk : j = k
    · subst j
      exact ⟨by rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]; rfl,
        by rw [Machine.load_store]; rfl⟩
    · have b0 := ofNat_toNat_lt (x := free m + 64 * j) (by omega)
      have b1 := ofNat_toNat_lt (x := free m + 64 * j + 32) (by omega)
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
        Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact prev j (by omega)
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
    exact kept b hb

end ZkEvm
