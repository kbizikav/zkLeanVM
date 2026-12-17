module

public import ZkEvm.StirWeights
public import ZkEvm.LeafTable

@[expose] public section

/-! The second prepareRowWeights call reads the upper half and preserves all words from the first call. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 850000 in
theorem stir_pair (henv : env.self.funs = funs)
    {l : List Word} (hl : 65 ≤ l.length) (hf : 128 ≤ free m) (fit : free m + 1536 < 2 ^ 64)
    {src : Word} (ptr : l.getD 30 0 = src)
    (hs : 96 ≤ src.toNat ∧ src.toNat + 1024 ≤ free m)
    {ws : ℕ → EF} (input : ∀ j, j < 32 → weightAt m src j = packed (ws j))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 65 ≤ u.length →
      (∀ j, j < 25 → j ≠ 21 → u.getD j 0 = l.getD j 0) → u.getD 21 0 = m.load 64#256 →
      Growth m M 3072 → RowW M (m.load 64#256) ws →
      RowW M (m.load 64#256 + 1536#256) (fun j => ws (16 + j)) → K .next u M) :
    SExecs R env (stirLeaf32.drop 10) l m K := by
  yul_run using henv
  rw [ptr]
  refine prepare_weights_spec hf (by omega) (by omega) (ws := ws)
    (fun j hj => input j (by omega)) fun N first lo => ?_
  intro p hp
  subst p
  yul_run using henv
  rename_i _ add _
  yul_locals
  rw [ptr] at add
  subst add
  have fn := first.free_eq (by omega)
  have addr : (src + 512#256).toNat = src.toNat + 512 := toNat_addLit (by omega)
  refine prepare_weights_spec (by omega) (by omega) (by omega) (ws := fun j => ws (16 + j))
    (fun j hj => ?_) fun M second hi => ?_
  · have off : (src + 512#256 + BitVec.ofNat 256 (32 * j)).toNat =
        src.toNat + 512 + 32 * j := by rw [toNat_addLit (by omega), addr]
    rw [first.read (by omega) (by omega), BitVec.add_assoc,
      ← BitVec.ofNat_add 512, show 512 + 32 * j = 32 * (16 + j) by omega]
    exact input _ (by omega)
  yul_run
  yul_locals
  rename_i _ w hw
  subst w
  rw [first.next] at hi
  have base : (m.load 64#256).toNat = free m := rfl
  refine h _ M (by simpa only [List.length_set] using hl) (fun j hj ne => ?_) ?_
    (first.trans second (by omega))
    (lo.kept (by omega) (fun i l1 l2 => second.kept i (by omega) (by omega))) hi
  · yul_locals
  · yul_locals

end ZkEvm
