module

public import ZkEvm.FractionSeed

@[expose] public section

/-! One optimized iteration of the eight-cell memory or bytecode section. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

def lowFinger (kind : Word) (pt fs bs : List EF) (height i : ℕ) :=
  (if kind = 0 then lowTerm bs kind height (mleOfIndex pt) i + bs.getD 1 0 * fs.getD (2 * i) 0
   else fs.getD (2 * i) 0 + lowTerm bs kind height (mleOfIndex pt) i) + lowOffset bs kind

private theorem low_fp (kind : Word) (pt fs bs : List EF) (height i : ℕ) (gamma : EF) :
    gamma - lowFinger kind pt fs bs height i = lowDen kind height pt fs bs gamma i := by
  by_cases k : kind = 0 <;> simp only [lowDen, lowFinger, lowTerm, lowWeight, lowOffset, k,
    ite_true, ite_false, const_cast, Nat.cast_one, Nat.cast_ofNat] <;> ring

private theorem row_at (p : Word) (i : ℕ) :
    p + BitVec.ofNat 256 i <<< 6 + 32#256 = p + BitVec.ofNat 256 (32 * (2 * i) + 32) ∧
    p + ((BitVec.ofNat 256 i <<< 1 + 1#256) <<< 5) + 32#256 =
      p + BitVec.ofNat 256 (32 * (2 * i + 1) + 32) := by
  have a : BitVec.ofNat 256 i <<< 6 = BitVec.ofNat 256 (32 * (2 * i)) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 256 6 = 64#256 by rfl,
      ← BitVec.ofNat_mul]
    congr 1
    omega
  have b : BitVec.ofNat 256 i <<< 1 = BitVec.ofNat 256 (2 * i) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 256 1 = 2#256 by rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm]
  rw [a, b, ← BitVec.ofNat_add, shl5, BitVec.add_assoc, ← BitVec.ofNat_add,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨rfl, rfl⟩

def lowBody := loopAt lowPart 23

set_option maxRecDepth 8000 in
theorem low_fingerprint (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {pt fs bs : List EF} {kind : Word} {height i : ℕ} (hi : i < 8)
    (hf : 21 ≤ fs.length) (hb : 16 ≤ bs.length)
    (flat : Arr m (l.getD 3 0) (fs.map packed)) (beta : Arr m (l.getD 16 0) (bs.map packed))
    (isMem : l.getD 27 0 = Evm.bool (kind = 0))
    (term : l.getD 33 0 = packed (lowTerm bs kind height (mleOfIndex pt) i))
    (last : l.getD 34 0 = packed (lowOffset bs kind))
    (idx : l.getD 35 0 = BitVec.ofNat 256 i)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, 71 ≤ l'.length → (∀ j, j < 36 → l'.getD j 0 = l.getD j 0) →
      l'.getD 36 0 = packed (lowFinger kind pt fs bs height i) → K .next l' m) :
    SExecs R env (lowBody.take 3) l m K := by
  yul_run using henv
  all_goals
    repeat
      first | refine fun_add_b_spec ?_ | refine fun_mulPacked_spec ?_
      rw [one_one]
      yul_run using henv
  all_goals yul_locals
  all_goals
    refine h _ (by simpa only [List.length_set] using hl) (fun j hj => ?_) ?_
  all_goals yul_locals
  · rename_i flag _ val which branch _ result
    rw [which, isMem, bool_ne_zero, decide_eq_true_iff, bool_eq_zero',
      decide_eq_false_iff_not] at branch
    rw [result, idx, (row_at _ i).1, flat.at (j := 2 * i) (by omega), term, last,
      addW_packed, addW_packed, lowFinger, ite_eq_right branch]
  · rename_i flag b val which branch _ valb _ result
    rw [which, isMem, bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero',
      decide_eq_false_iff_not, not_not] at branch
    have eb : m.load (l.getD 16 0 + 64#256) = packed (bs.getD 1 0) :=
      beta.at (j := 1) (by omega)
    rw [result, idx, (row_at _ i).1, flat.at (j := 2 * i) (by omega), term, last,
      valb, eb, mulW_packed, addW_packed, addW_packed, lowFinger, ite_eq_left branch]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem low_write (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {pt fs bs : List EF} {kind : Word} {height i : ℕ} {γ : EF} (hi : i < 8)
    {initial : Machine} (hf : 21 ≤ fs.length)
    (flat : Arr m (l.getD 3 0) (fs.map packed))
    (rows : FractionRows initial m (l.getD 6 0) (l.getD 7 0) 8 i
      (lowNum fs) (lowDen kind height pt fs bs γ))
    (hc : (l.getD 4 0).toNat + 32 ≤ (l.getD 6 0).toNat)
    (gamma : initial.load (l.getD 4 0) = packed γ)
    (step : l.getD 32 0 = packed (const (2 ^ height) * lowWeight bs kind))
    (term : l.getD 33 0 = packed (lowTerm bs kind height (mleOfIndex pt) i))
    (idx : l.getD 35 0 = BitVec.ofNat 256 i)
    (fp : l.getD 36 0 = packed (lowFinger kind pt fs bs height i))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 71 ≤ u.length → (∀ j, j < 36 → j ≠ 33 → u.getD j 0 = l.getD j 0) →
      u.getD 33 0 = packed (lowTerm bs kind height (mleOfIndex pt) (i + 1)) →
      FractionRows initial M (l.getD 6 0) (l.getD 7 0) 8 (i + 1)
        (lowNum fs) (lowDen kind height pt fs bs γ) → K .next u M) :
    SExecs R env (lowBody.drop 3) l m K := by
  yul_run using henv
  refine fun_sub_d_spec ?_
  rw [one_one]
  yul_run using henv
  refine fun_add_b_spec ?_
  rw [one_one]
  yul_run
  yul_locals
  rename_i val hv x next hx _ _ _ hn
  rw [idx, (row_at _ i).2, flat.at (j := 2 * i + 1) (by omega)] at hv
  rw [idx] at hx
  rw [term, step, addW_packed, lowTerm_next] at hn
  subst val x next
  rw [rows.gamma hi hc, gamma, fp, subW_packed, low_fp]
  refine h _ _ (by simpa only [List.length_set] using hl) (fun j hj ne => ?_) ?_
    (rows.write hi ?_ rfl)
  · simp (disch := omega) only [getD_set_ne]
  · exact getD_set_self (by simp only [List.length_set]; omega)
  rw [lowNum, ← subW_packed, packed_zero, sub_corrected, BitVec.sub_sub]
  rfl

end ZkEvm
