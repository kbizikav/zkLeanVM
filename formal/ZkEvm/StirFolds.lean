module

public import ZkEvm.StirWeights

@[expose] public section

/-! The extension fold loop restores the saved free pointer after storing all of the query values. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def leafOffset (m : Machine) (src : Word) (j : ℕ) : Word :=
  m.load (src + BitVec.ofNat 256 j <<< 5 + 32#256)

def stirValue (env : Env) (m : Machine) (l : List Word) (ps : List EF) (i : ℕ) : Word :=
  packed (evalMultilinearByEvals (extRow env.calldata
    ((l.getD 3 0).toNat + (leafOffset m (l.getD 45 0) i).toNat)
    (1#256 <<< (l.getD 14 0).toNat).toNat) ps)

def StirWrites (m M : Machine) (V : Word) (n : ℕ) : Prop :=
  ∀ j, j < free m → ¬(64 ≤ j ∧ j < 96) →
    ¬(V.toNat + 32 ≤ j ∧ j < V.toNat + 32 + 32 * n) → M.byte j = m.byte j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1300000 in
theorem stir_folds (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {l : List Word} (hl : 65 ≤ l.length) (hf : 128 ≤ free m) (fit : free m < 2 ^ 64)
    {ps : List EF} (hp : Arr m (l.getD 8 0) (ps.map packed))
    (hw : (1#256 <<< (l.getD 14 0).toNat).toNat = 2 ^ ps.length)
    (prep : PrepRow m (l.getD 21 0) ps)
    {n : ℕ} (count : (m.load (l.getD 17 0)).toNat = n)
    (hrow : (l.getD 3 0).toNat + (l.getD 4 0).toNat < 2 ^ 256)
    (rows : ∀ i, i < n →
      (leafOffset m (l.getD 45 0) i).toNat + 20 * (1#256 <<< (l.getD 14 0).toNat).toNat ≤
        (l.getD 4 0).toNat ∧
      rowOk env.calldata ((l.getD 3 0).toNat + (leafOffset m (l.getD 45 0) i).toNat)
        (5 * (1#256 <<< (l.getD 14 0).toNat).toNat))
    {V : Word} (dst : m.load (l.getD 20 0) = V)
    (hI : 96 ≤ (l.getD 17 0).toNat ∧ (l.getD 17 0).toNat + 32 ≤ V.toNat)
    (hP : 96 ≤ (l.getD 8 0).toNat ∧ (l.getD 8 0).toNat + 32 + 32 * ps.length ≤ V.toNat)
    (hW : V.toNat + 32 + 32 * n ≤ (l.getD 21 0).toNat ∧
      (l.getD 21 0).toNat + rowBytes ps ≤ free m)
    (hL : V.toNat + 32 + 32 * n ≤ (l.getD 45 0).toNat ∧
      (l.getD 45 0).toNat + 32 + 32 * n ≤ free m)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (u : List Word) M, 65 ≤ u.length → (∀ j, j < 62 → u.getD j 0 = l.getD j 0) →
      (∀ i, i < n → M.load (V + BitVec.ofNat 256 i <<< 5 + 32#256) = stirValue env m l ps i) →
      M.load 64#256 = l.getD 22 0 → StirWrites m M V n → K .next u M) :
    SExecs R env (fun_stirWithCodec.body.drop 62) l m K := by
  have c := c64
  yul_run
  rename_i _ val field k zero
  rw [dst] at field
  subst val k
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ i : ℕ, i ≤ n ∧ 65 ≤ u.length ∧
    (∀ j, j < 62 → u.getD j 0 = l.getD j 0) ∧ u.getD 62 0 = V ∧
    u.getD 63 0 = BitVec.ofNat 256 i ∧
    (∀ k, k < i → M.load (V + BitVec.ofNat 256 k <<< 5 + 32#256) = stirValue env m l ps k) ∧
    M.load 64#256 = m.load 64#256 ∧ StirWrites m M V n) ?_ ?_
  · refine ⟨0, Nat.zero_le _, ?_, fun j hj => ?_, ?_, ?_, fun _ e => False.elim (by omega),
      rfl, fun _ _ _ _ => rfl⟩
    all_goals yul_locals
    exact hl
  rintro u M ⟨i, hi, hu, same, ptr, cur, prev, freeEq, kept⟩
  have fm : free M = free m := congrArg BitVec.toNat freeEq
  have len : (M.load (u.getD 17 0)).toNat = n := by
    rw [same 17 (by decide), load_kept (fun j a b => kept j (by omega) (by omega) (by omega)), count]
  have idx : (BitVec.ofNat 256 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  yul_run using henv
  · exact absurd ‹1#256 = 0› (by decide)
  · rename_i _ done _
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not,
      BitVec.lt_def, cur, idx, len] at done
    have : i = n := by omega
    subst i
    rw [same 22 (by decide)]
    refine h u _ hu same (fun j hj => ?_) (Machine.load_store _ _ _) (fun j hj ne out => ?_)
    · have addr := elem_toNat (p := V) (j := j) (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact prev j hj
    · rw [Machine.byte_store_ne _ _ (by omega)]
      exact kept j hj ne out
  rename_i _ more _ shift _
  yul_locals
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def, cur, idx, len] at more
  rw [cur] at shift
  subst shift
  have offs := elem_toNat (p := l.getD 45 0) (j := i) (by omega)
  rw [same 3 (by decide), same 4 (by decide), same 45 (by decide), same 14 (by decide),
    same 8 (by decide), same 21 (by decide),
    load_kept (fun j a b => kept j (by omega) (by omega) (by omega))]
  obtain ⟨off, ok⟩ := rows i more
  refine fun_foldLeaf_ext_any henv hcd (by omega) (ps := ps) ?_ hP.1 (by omega) hw
    (prep.kept (by omega) (fun j a b => kept j (by omega) (by omega) (by omega)))
    hrow off ok ?_
  · exact arr_kept hp hP.1 (B := V.toNat) (by rw [List.length_map]; exact hP.2)
      (fun j a b => kept j (by omega) b (by omega))
  intro N freeEq' keep
  rw [one_one]
  yul_run
  rename_i _ w hw'
  yul_locals
  rw [cur, ← BitVec.ofNat_add] at hw'
  subst w
  rw [ptr]
  have addr := elem_toNat (p := V) (j := i) (by omega)
  refine fun _ => ⟨i + 1, more, ?_, fun j hj => ?_, ?_, ?_, fun k hk => ?_, ?_,
    fun j hj ne out => ?_⟩
  · simpa only [List.length_set] using hu
  · yul_locals
    exact same j hj
  · yul_locals
  · rfl
  · by_cases e : k = i
    · subst k
      rw [Machine.load_store]
      rfl
    · have prevAddr := elem_toNat (p := V) (j := k) (by omega)
      rw [Machine.load_store_ne _ _ (by omega), load_kept (fun j a b => keep j (by omega) (by omega))]
      exact prev k (by omega)
  · rw [Machine.load_store_ne _ _ (by omega)]
    exact freeEq'.trans freeEq
  · rw [Machine.byte_store_ne _ _ (by omega), keep j (by omega) ne]
    exact kept j hj ne out

end ZkEvm
