module

public import ZkEvm.CubeBlock

@[expose] public section

/-! The outer loop consumes one row per high weight. Intermediate words need no range assumption. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem cube_blocks {l : List Word} (hl : 56 ≤ l.length)
    {vs : List Word} (arr : Arr m (l.getD 0 0) vs)
    (room : (l.getD 0 0).toNat + 32 + 32 * vs.length ≤ (l.getD 36 0).toNat)
    {base : ℕ} {ws : List EF} (spread : Spread m base ws ws.length)
    (fit : base + 64 * ws.length < 2 ^ 256)
    {n : ℕ} (num : (m.load (l.getD 36 0)).toNat = n)
    (size : (l.getD 36 0).toNat + 32 + 32 * n = base) (lim : base < 2 ^ 64)
    (rows : vs.length = n * ws.length)
    (flag : l.getD 37 0 = 0)
    (start : l.getD 38 0 = BitVec.ofNat 256 base)
    (stop : (l.getD 39 0).toNat = base + 64 * ws.length)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 56 ≤ u.length → (∀ j, j < 37 → u.getD j 0 = l.getD j 0) →
      (u.getD 37 0 = 0 ↔ CubeRange vs vs.length) →
      (∀ j, j < n → M.load (l.getD 36 0 + BitVec.ofNat 256 j <<< 5 + 32#256) =
        innerW ws vs ws.length j) →
      (∀ i, i < (l.getD 36 0).toNat → M.byte i = m.byte i) → K .next u M) :
    SExecs R env ((fun_evaluateBaseHypercube.body.drop 28).take 4) l m K := by
  yul_run
  rename_i _ src _ _ endp _ dest
  yul_locals
  have last : ((l.getD 36 0 + m.load (l.getD 36 0) <<< 5 + 32#256) : Word).toNat = base := by
    have idx : m.load (l.getD 36 0) = BitVec.ofNat 256 n := by
      rw [← num, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [idx, elem_toNat (by omega)]
    omega
  subst src endp dest
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ a : ℕ, a ≤ n ∧ 56 ≤ u.length ∧
    (∀ j, j < 40 → j ≠ 37 → u.getD j 0 = l.getD j 0) ∧
    (u.getD 37 0 = 0 ↔ CubeRange vs (a * ws.length)) ∧
    u.getD 43 0 = BitVec.ofNat 256 ((l.getD 0 0).toNat + 32 + 32 * (a * ws.length)) ∧
    (u.getD 44 0).toNat = base ∧
    u.getD 45 0 = BitVec.ofNat 256 ((l.getD 36 0).toNat + 32 + 32 * a) ∧
    (∀ j, j < a → T.load (BitVec.ofNat 256 ((l.getD 36 0).toNat + 32 + 32 * j)) =
      innerW ws vs ws.length j) ∧
    (∀ i, i < (l.getD 36 0).toNat ∨ base ≤ i → T.byte i = m.byte i)) ?_ ?_
  · refine ⟨0, Nat.zero_le _, ?_, fun j hj _ => ?_, ?_, ?_, ?_, ?_,
      fun j hj => False.elim (by omega), fun _ _ => rfl⟩
    all_goals yul_locals
    · exact hl
    · rw [flag, Nat.zero_mul]
      exact iff_of_true rfl (fun _ hn => False.elim (by omega))
    · rw [Nat.zero_mul, elem_ofNat (by omega), elemAddr]
    · exact last
    · rw [elem_ofNat (by omega), elemAddr]
  rintro u T ⟨a, ha, hu, same, valid, rd, hi, wr, prev, kept⟩
  refine SEval1.pure2 (fun _ _ => rfl) (SEval1.var (SEval1.var ⟨fun done => ?_, fun more => ?_⟩))
  · rw [andThen_next]
    refine SExecs.nil ?_
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, wr, ofNat_toNat_lt (by omega), hi]
      at done
    have : a = n := by omega
    subst a
    refine h u T hu (fun j hj => same j (by omega) (by omega)) (by rwa [rows]) (fun j hj => ?_)
      (fun i hb => kept _ (.inl hb))
    rw [← elem_ofNat (by omega)]
    exact prev j hj
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, wr, ofNat_toNat_lt (by omega), hi] at more
  have next : a < n := by omega
  have remain : a * ws.length + ws.length ≤ vs.length := by
    rw [rows, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ next
  have values := arr.same (m' := T) (fun j _ hj => kept _ (.inl (by omega)))
  have weights : Spread T base ws ws.length := by
    intro j hj
    have b0 := ofNat_toNat_lt (x := base + 64 * j) (by omega)
    have b1 := ofNat_toNat_lt (x := base + 64 * j + 32) (by omega)
    rw [load_kept (fun i lo _ => kept i (.inr (by omega))),
      load_kept (fun i lo _ => kept i (.inr (by omega)))]
    exact spread j hj
  refine cube_block hu values weights fit remain valid
    ((same 38 (by decide) (by decide)).trans start)
    (by rw [same 39 (by decide) (by decide), stop]) rd ?_
  intro v hv eq ok ptr
  rw [turnEnd_next]
  yul_run
  rename_i w hw
  rw [eq 45 (by decide) (by decide) (by decide), wr, ← BitVec.ofNat_add] at hw
  subst w
  rw [wr]
  have a0 := ofNat_toNat_lt (x := (l.getD 36 0).toNat + 32 + 32 * a) (by omega)
  refine fun _ => ⟨a + 1, next, ?_, fun j hj ne => ?_, ?_, ?_, ?_, ?_, fun j hj => ?_,
    fun i hb => ?_⟩
  · simpa only [List.length_set] using hv
  · yul_locals
    exact (eq j (by omega) ne (by omega)).trans (same j hj ne)
  · yul_locals
    rwa [Nat.succ_mul a ws.length]
  · yul_locals
    rwa [Nat.succ_mul a ws.length]
  · yul_locals
    rwa [eq 44 (by decide) (by decide) (by decide)]
  · yul_locals
    rw [show 32 * (a + 1) = 32 * a + 32 by omega, ← Nat.add_assoc]
  · by_cases e : j = a
    · subst j
      rw [Machine.load_store]
    · have b0 := ofNat_toNat_lt (x := (l.getD 36 0).toNat + 32 + 32 * j) (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact prev j (by omega)
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact kept i hb

end ZkEvm
