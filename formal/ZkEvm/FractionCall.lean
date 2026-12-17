module

public import ZkEvm.FractionRows

@[expose] public section

/-! From two fresh arrays to the unpadded results of fractions. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
/-- The freshly allocated rows start after every input. No assumption about
the contents of free memory is needed. -/
theorem fractions_call (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {kind height point flat c air B : Word}
    (hb : m.load (c + 32#256) = B) (hc : 96 ≤ c.toNat ∧ c.toNat + 64 ≤ free m)
    {num den : ℕ → EF} {n : ℕ} (count : fractionCount kind = n)
    {Q : List Word → Machine → Prop}
    (h : ∀ M nums dens, Arr M nums (((List.range n).map num).map packed) →
      Arr M dens (((List.range n).map den).map packed) →
      nums.toNat = free m → dens.toNat = free m + 32 + 32 * n →
      free M = free m + 2 * (32 + 32 * n) →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) → Q [nums, dens] M)
    (body : ∀ (l : List Word) M, 71 ≤ l.length →
      l.getD 0 0 = kind → l.getD 1 0 = height → l.getD 2 0 = point → l.getD 3 0 = flat →
      l.getD 4 0 = c → l.getD 5 0 = air → (l.getD 6 0).toNat = free m →
      l.getD 8 0 = Evm.bool (kind < 2#256) → l.getD 15 0 = BitVec.ofNat 256 n → l.getD 16 0 = B →
      FractionRows M M (l.getD 6 0) (l.getD 7 0) n 0 num den →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i) →
      ∀ K : Flow → List Word → Machine → Prop,
      (∀ fl (u : List Word) N, u.getD 6 0 = l.getD 6 0 → u.getD 7 0 = l.getD 7 0 →
        FractionRows M N (l.getD 6 0) (l.getD 7 0) n n num den → K fl u N) →
      SExecs R env (fun_fractions.body.drop 8) l M K) :
    SCall R env fun_fractions [kind, height, point, flat, c, air] m Q := by
  refine SCall.intro ?_
  refine SExecs.append (a := fun_fractions.body.take 8) (b := fun_fractions.body.drop 8) ?_
  refine SExecs.append (a := fun_fractions.body.take 7) (b := (fun_fractions.body.drop 7).take 1) ?_
  refine fractions_pre henv hcd hf (by rw [List.length_append, List.length_replicate]; exact le_rfl)
    fun u m₁ M hu same six seven test size ns ds bound => ?_
  change u.getD 8 0 = Evm.bool (kind < 2#256) at test
  change u.getD 15 0 = BitVec.ofNat 256 (fractionCount kind) at size
  rw [count] at size
  rw [size] at ns ds
  have nb := (count ▸ fractionCount_le kind : n ≤ 33)
  have en := ofNat_toNat_lt (x := n) (by omega)
  have a := ns.free
  have b := ds.free
  rw [en] at a b
  have kept : ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → M.byte i = m.byte i :=
    fun i hi notFree => (ds.kept i (by omega) notFree).trans (ns.kept i hi notFree)
  have c32 := toNat_addLit (a := c) (k := 32) (by omega)
  have beta : M.load (c + 32#256) = B := by
    rw [load_kept fun i lo hi => kept i (by omega) (by omega), hb]
  rw [andThen_next]
  generalize suffix : fun_fractions.body.drop 8 = ss
  yul_run
  subst ss
  rename_i w hw
  have ec : u.getD 4 0 = c := same 4 (by decide)
  rw [ec, beta] at hw
  subst w
  have fm : (m.load 64#256).toNat = free m := rfl
  have f1 : (m₁.load 64#256).toNat = free m₁ := rfl
  have n6 : (u.getD 6 0).toNat = free m := by rw [six, fm]
  have n7 : (u.getD 7 0).toNat = free m + 32 + 32 * n := by rw [seven, f1, a]
  have rows : FractionRows M M (u.getD 6 0) (u.getD 7 0) n 0 num den := by
    rw [six, seven]
    have ns₁ := ns.arr (by rw [en]; omega)
    have ds₁ := ds.arr (by rw [en]; omega)
    rw [en] at ns₁ ds₁
    refine ⟨?_, ?_, by omega, fun _ _ => rfl⟩
    · rw [fractionWords_zero]
      exact ns₁.same fun i lo hi => ds.kept i (by rw [List.length_replicate] at hi; omega) (by omega)
    · rw [fractionWords_zero]
      exact ds₁
  refine body _ _ (by simpa only [List.length_set] using hu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ kept _ ?_
  all_goals simp (disch := first | decide | omega) only [getD_set_self, getD_set_ne]
  · exact same 0 (by decide)
  · exact same 1 (by decide)
  · exact same 2 (by decide)
  · exact same 3 (by decide)
  · exact ec
  · exact same 5 (by decide)
  · exact n6
  · exact test
  · exact size
  · exact rows
  intro fl v N s₆ s₇ written
  change Q [v.getD 6 0, v.getD 7 0] N
  rw [s₆, s₇]
  have nums := written.num
  have dens := written.den
  rw [fractionWords_done] at nums dens
  have sameFree : free N = free M :=
    congrArg BitVec.toNat (load_kept fun i lo hi =>
      written.kept i (by rw [show (64#256 : Word).toNat = 64 by rfl] at hi; omega))
  exact h _ _ _ nums dens n6 n7 (by omega)
    fun i hi ne => (written.kept _ (by omega)).trans (kept _ hi ne)

end ZkEvm
