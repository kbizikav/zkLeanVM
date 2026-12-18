module

public import ZkEvm.StirPair
public import ZkEvm.Parts

@[expose] public section

/-! A leading coordinate expands the sixteen suffix weights into two prepared extension tables. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1100000 in
theorem stir_table32 (henv : env.self.funs = funs) {l : List Word} (hl : 65 ≤ l.length)
    (hf : 128 ≤ free m) (fit : free m ≤ 2 ^ 32)
    {p a b c d : EF} (hp : Arr m (l.getD 8 0) ([p, a, b, c, d].map packed))
    (hs : 96 ≤ (l.getD 8 0).toNat ∧ (l.getD 8 0).toNat + 64 ≤ free m)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 65 ≤ u.length →
      (∀ j, j < 25 → j ≠ 21 → u.getD j 0 = l.getD j 0) →
      (u.getD 21 0).toNat = free m + 1536 → Growth m M 4608 →
      PrepRow M (u.getD 21 0) [p, a, b, c, d] → K .next u M) :
    SExecs R env stirLeaf32 l m K := by
  refine SExecs.append (a := stirLeaf32.take 6) (b := stirLeaf32.drop 6) ?_
  yul_run using henv
  refine memory_array_index_access_struct_Statement_dyn_44560_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_struct_Statement_dyn_44570_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_uint256_dyn_dyn_40836_spec fun _ => ?_
  yul_run using henv
  refine memory_array_index_access_uint256_dyn_dyn_40837_spec fun _ => ?_
  yul_run using henv
  yul_locals
  subst_vars
  have h0 : m.load (l.getD 8 0 + 32#256) = packed p := hp.at (j := 0) (by simp)
  have h1 : m.load (l.getD 8 0 + 64#256) = packed a := hp.at (j := 1) (by simp)
  have h2 : m.load (l.getD 8 0 + 96#256) = packed b := hp.at (j := 2) (by simp)
  have h3 : m.load (l.getD 8 0 + 128#256) = packed c := hp.at (j := 3) (by simp)
  have h4 : m.load (l.getD 8 0 + 160#256) = packed d := hp.at (j := 4) (by simp)
  rw [h1, h2, h3, h4]
  refine fun_computeDim4EqWeights_spec henv hf (by omega) fun N weights next kept => ?_
  intro ptr he
  subst ptr
  have first : Growth m N 512 := ⟨next, kept⟩
  have fn := first.free_eq (by omega)
  have addr : (m.load 64#256).toNat = free m := rfl
  yul_run using henv
  yul_locals
  refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
  intro _ vp hvp
  have head : (l.getD 8 0 + 32#256).toNat = (l.getD 8 0).toNat + 32 :=
    toNat_addLit (by omega)
  rw [first.read (by omega) (by omega), h0] at hvp
  subst vp
  refine SExecs.nil ?_
  rw [andThen_next]
  refine SExecs.append (a := LeafExpansion.stir.code) (b := stirLeaf32.drop 10) ?_
  refine expandLeaf32_spec .stir henv (p := p) (q := [a, b, c, d]) (src := m.load 64#256)
    (by simpa only [LeafExpansion.locals, List.length_set] using hl) (by omega) (by omega)
    (by simp only [LeafExpansion.src, Nat.reduceAdd]; yul_locals) rfl
    (by simp only [LeafExpansion.src]; yul_locals) (by omega)
    (fun i hi => (weights i hi).trans (dim4_weight a b c d i)) ?_
  intro u T hu same top second table
  rw [andThen_next]
  have ft := second.free_eq (by omega)
  have base : (N.load 64#256).toNat = free N := rfl
  refine stir_pair henv hu (by omega) (by omega) top (by omega) table ?_
  intro v M hv unchanged ptr third row1 row2
  have pos : (T.load 64#256).toNat = free T := rfl
  refine h v M hv (fun j hj ne => ?_) ?_ ((first.trans second (by omega)).trans third (by omega)) ?_
  · rw [unchanged j hj ne, same j (by change j < 28; omega)]
    yul_locals
  · rw [ptr, pos, ft, fn]
  · rw [ptr]
    exact ⟨fun e => False.elim (by simp at e), fun _ => ⟨row1, row2⟩⟩

end ZkEvm
