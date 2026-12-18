module

public import ZkEvm.CubeSplit

@[expose] public section

/-! The inlined table builds the weights of the suffix starting at the saved high dimension. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem cube_low (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {l : List Word} (hl : 56 ≤ l.length)
    {ps : List EF} (hA : Arr m (l.getD 1 0) (ps.map packed))
    (hp : 96 ≤ (l.getD 1 0).toNat ∧ (l.getD 1 0).toNat + 32 + 32 * ps.length ≤ free m)
    (lo : (l.getD 10 0).toNat = ps.length - (l.getD 8 0).toNat)
    (small : (l.getD 10 0).toNat ≤ 16)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 56 ≤ u.length → (∀ j, j < 11 → u.getD j 0 = l.getD j 0) →
      u.getD 13 0 = m.load 64#256 →
      Arr M (m.load 64#256) ((evalEq (ps.drop (l.getD 8 0).toNat)).map packed) →
      free M = free m + 32 + 32 * 2 ^ (l.getD 10 0).toNat → free M < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) → K .next u M) :
    SExecs R env ((fun_evaluateBaseHypercube.body.drop 16).take 5) l m K := by
  have hN : (1#256 <<< (l.getD 10 0).toNat : Word).toNat = 2 ^ (l.getD 10 0).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
      Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  refine SExecs.append (a := (fun_evaluateBaseHypercube.body.drop 16).take 4)
    (b := EqSide.suffix.loop) ?_
  generalize suffix : EqSide.suffix.loop = ss
  yul_run using henv
  refine allocate_zero_b_spec henv hcd hf fun M fresh lim => ?_
  rw [one_one]
  intro p ep
  subst p
  yul_run using henv
  yul_locals
  refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
  yul_run
  rename_i e1 _ e0
  subst e1 e0 ss
  have f := fresh.free
  rw [hN] at f
  have width : 0 < 2 ^ (l.getD 10 0).toNat := by positivity
  have base : TabFr m M M (1#256 <<< (l.getD 10 0).toNat) := ⟨fresh.len, rfl, fresh.kept⟩
  rw [← packed_one]
  have frame := base.store (a := 0) (packed 1) hf (by omega)
  rw [elemAddr] at frame
  have len : (l.getD 10 0).toNat = (ps.drop (l.getD 8 0).toNat).length := by
    rw [List.length_drop, lo]
  refine eq_rows (s := .suffix) hf ?_ len.le ?_ ?_ ?_ ?_ hN fresh lim ?_ ?_ frame ?_
  · simpa only [EqSide.locals, List.length_set] using hl
  · simp only [EqSide.count]; yul_locals
  · simp only [EqSide.dest]; yul_locals
  · simp only [EqSide.base, Nat.reduceAdd]; yul_locals
  · simp only [EqSide.base, Nat.reduceAdd]; yul_locals
  · intro u T kept table i hi
    have coord := hA.same (m' := T) (fun j low upper =>
      table.2.2 j (by rw [List.length_map] at upper; omega) (by omega))
    have point := kept 1 (by decide)
    have high := kept 8 (by decide)
    yul_locals
    have hn : l.getD 8 0 + BitVec.ofNat 256 i = BitVec.ofNat 256 ((l.getD 8 0).toNat + i) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [EqSide.coord, point, high, hn,
      coord.2.2 _ (by rw [List.length_map]; omega), getD_map_packed (by omega), getD_drop']
  · intro j hj
    have : j = 0 := by omega
    subst j
    rw [elemAddr]
    exact Machine.load_store _ _ _
  intro v O hv same arr size fit kept
  rw [len, List.take_length] at arr
  refine h v O hv (fun j hj => ?_) ?_ arr size fit kept
  · rw [same j (by change j < 10 + 4; omega)]
    yul_locals
  · rw [same 13 (by decide)]
    yul_locals

end ZkEvm
