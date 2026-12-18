module

public import ZkEvm.StirWeights
public import ZkEvm.Parts

@[expose] public section

/-! The four-coordinate branch prepares one extension table without the leading-coordinate expansion. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def stirLeaf16 := noAt fun_stirWithCodec.body 22

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem stir_table16 (henv : env.self.funs = funs) {l : List Word} (hl : 65 ≤ l.length)
    (hf : 128 ≤ free m) (fit : free m ≤ 2 ^ 32)
    {a b c d : EF} (hp : Arr m (l.getD 8 0) ([a, b, c, d].map packed))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 65 ≤ u.length →
      (∀ j, j < 25 → j ≠ 21 → u.getD j 0 = l.getD j 0) →
      (u.getD 21 0).toNat = free m + 512 → Growth m M 2048 →
      PrepRow M (u.getD 21 0) [a, b, c, d] → K .next u M) :
    SExecs R env stirLeaf16 l m K := by
  yul_run using henv
  refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_struct_Statement_dyn_44560_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_struct_Statement_dyn_44570_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_uint256_dyn_dyn_40836_spec fun _ => ?_
  yul_run using henv
  yul_locals
  subst_vars
  have h0 : m.load (l.getD 8 0 + 32#256) = packed a := hp.at (j := 0) (by simp)
  have h1 : m.load (l.getD 8 0 + 64#256) = packed b := hp.at (j := 1) (by simp)
  have h2 : m.load (l.getD 8 0 + 96#256) = packed c := hp.at (j := 2) (by simp)
  have h3 : m.load (l.getD 8 0 + 128#256) = packed d := hp.at (j := 3) (by simp)
  rw [h0, h1, h2, h3]
  refine fun_computeDim4EqWeights_spec henv hf (by omega) fun N weights next kept => ?_
  have first : Growth m N 512 := ⟨next, kept⟩
  have fn := first.free_eq (by omega)
  have addr : (m.load 64#256).toNat = free m := rfl
  rw [one_one]
  refine prepare_weights_spec (by omega) (by omega) (by omega)
    (ws := eqWeight [a, b, c, d]) (fun j hj => (weights j hj).trans (dim4_weight a b c d j))
    fun M second row => ?_
  intro ptr he
  subst ptr
  refine SExecs.nil ?_
  refine h _ M (by simpa only [List.length_set] using hl) (fun j hj ne => ?_) ?_
    (first.trans second (by omega)) ?_
  · yul_locals
  · yul_locals
    exact fn
  · yul_locals
    exact ⟨fun _ => row, fun e => False.elim (by simp at e)⟩

end ZkEvm
