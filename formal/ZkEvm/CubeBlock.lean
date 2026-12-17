module

public import ZkEvm.CubeSpread

@[expose] public section

/-! A complete low-coordinate block accumulates two word sums and a sticky range flag. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def CubeRange (vs : List Word) (n : ℕ) : Prop :=
  ∀ j, j < n → (vs.getD j 0).toNat < 2130706433

theorem cube_flag {vs : List Word} {n : ℕ} {flag : Word}
    (valid : flag = 0 ↔ CubeRange vs n) :
    (flag ||| Evm.bool (decide (Evm.bool (decide (vs.getD n 0 < 2130706433#256)) = 0))) = 0 ↔
      CubeRange vs (n + 1) := by
  constructor
  · intro hz j hj
    obtain ⟨hprev, hlast⟩ := BitVec.or_eq_zero_iff.mp hz
    have last := (flag_zero _).mp hlast
    have prev := valid.mp hprev
    by_cases e : j = n
    · exact e.symm ▸ last
    · exact prev j (by omega)
  · exact fun all => BitVec.or_eq_zero_iff.mpr ⟨valid.mpr (fun j hj => all j (by omega)),
      (flag_zero _).mpr (all n (by omega))⟩

def cubeSum (lane : Word → Word) (ws : List EF) (vs : List Word) (start n : ℕ) : Word :=
  BitVec.ofNat 256 (∑ j ∈ Finset.range n,
    (lane (packed (ws.getD j 0))).toNat * (vs.getD (start + j) 0).toNat)

theorem cubeSum_succ (lane : Word → Word) (ws : List EF) (vs : List Word) (start n : ℕ) :
    cubeSum lane ws vs start n + lane (packed (ws.getD n 0)) * vs.getD (start + n) 0 =
      cubeSum lane ws vs start (n + 1) := by
  unfold cubeSum
  rw [Finset.sum_range_succ, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem cube_block {l : List Word} (hl : 56 ≤ l.length)
    {vs : List Word} {p : Word} (arr : Arr m p vs)
    {base : ℕ} {ws : List EF} (spread : Spread m base ws ws.length)
    (fit : base + 64 * ws.length < 2 ^ 256)
    {a : ℕ} (room : a * ws.length + ws.length ≤ vs.length)
    (flag : l.getD 37 0 = 0 ↔ CubeRange vs (a * ws.length))
    (start : l.getD 38 0 = BitVec.ofNat 256 base)
    (stop : (l.getD 39 0).toNat = base + 64 * ws.length)
    (src : l.getD 43 0 = BitVec.ofNat 256 (p.toNat + 32 + 32 * (a * ws.length)))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 56 ≤ u.length →
      (∀ j, j < 46 → j ≠ 37 → j ≠ 43 → u.getD j 0 = l.getD j 0) →
      (u.getD 37 0 = 0 ↔ CubeRange vs (a * ws.length + ws.length)) →
      u.getD 43 0 = BitVec.ofNat 256 (p.toNat + 32 + 32 * (a * ws.length + ws.length)) →
      K .next u (m.store (l.getD 45 0) (innerW ws vs ws.length a))) :
    SExecs R env (loopAt fun_evaluateBaseHypercube.body 31) l m K := by
  have bound := arr.2.1
  yul_run
  yul_locals
  rename_i _ first _ second _ third
  rw [start] at third
  subst first second third
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ b : ℕ, b ≤ ws.length ∧ 56 ≤ u.length ∧
    (∀ j, j < 46 → j ≠ 37 → j ≠ 43 → u.getD j 0 = l.getD j 0) ∧
    (u.getD 37 0 = 0 ↔ CubeRange vs (a * ws.length + b)) ∧
    u.getD 43 0 = BitVec.ofNat 256 (p.toNat + 32 + 32 * (a * ws.length + b)) ∧
    u.getD 46 0 = cubeSum radLo ws vs (a * ws.length) b ∧
    u.getD 47 0 = cubeSum radHi ws vs (a * ws.length) b ∧
    u.getD 48 0 = BitVec.ofNat 256 (base + 64 * b) ∧ T = m) ?_ ?_
  · refine ⟨0, Nat.zero_le _, ?_, fun j hj _ _ => ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals yul_locals
    · exact hl
    · exact flag
    · exact src
    all_goals rfl
  rintro u T ⟨b, hb, hu, same, ok, ptr, low, high, cur, rfl⟩
  yul_run
  · rename_i done _
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, cur, ofNat_toNat_lt (by omega),
      same 39 (by decide) (by decide) (by decide), stop] at done
    have : b = ws.length := by omega
    subst b
    rw [same 45 (by decide) (by decide) (by decide), low, high, ← or_regroup]
    exact h u hu same ok ptr
  rename_i more _ x hx r hr f hf _ v hv _ w hw k hk
  yul_locals
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, cur, ofNat_toNat_lt (by omega),
    same 39 (by decide) (by decide) (by decide), stop] at more
  have hb' : b < ws.length := by omega
  rw [ptr, elem_ofNat (by omega), arr.2.2 _ (by omega)] at hx
  subst x
  rw [ptr, ← BitVec.ofNat_add, show p.toNat + 32 + 32 * (a * ws.length + b) + 32 =
    p.toNat + 32 + 32 * (a * ws.length + (b + 1)) by omega] at hr
  rw [cur, ← BitVec.ofNat_add, show base + 64 * b + 64 = base + 64 * (b + 1) by omega] at hk
  rw [low, cur, (spread b hb').1, cubeSum_succ] at hv
  rw [high, cur, ← BitVec.ofNat_add, (spread b hb').2, cubeSum_succ] at hw
  subst r k f v w
  refine fun _ => ⟨b + 1, hb', ?_, fun j hj n1 n2 => ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals try yul_locals
  · exact hu
  · exact same _ hj n1 n2
  · exact cube_flag ok

end ZkEvm
