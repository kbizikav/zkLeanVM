module

public import ZkEvm.EqRows

@[expose] public section

/-! The optimized equality table accepts only a prefix of fewer than 32 coordinates. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem fun_eqTable_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    {point count : Word} {ps : List EF} {Q : List Word → Machine → Prop} (hf : 128 ≤ free m)
    (hA : Arr m point (ps.map packed))
    (hp : 96 ≤ point.toNat ∧ point.toNat + 32 + 32 * ps.length ≤ free m)
    (h : count.toNat < 32 → count.toNat ≤ ps.length → ∀ m',
      Arr m' (m.load 64#256) ((evalEq (ps.take count.toNat)).map packed) →
      free m' = free m + 32 + 32 * 2 ^ count.toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_eqTable [point, count] m Q := by
  have hlen := hA.1
  rw [List.length_map] at hlen
  refine SCall.intro ?_
  refine SExecs.append (a := fun_eqTable.body.take 7) (b := fun_eqTable.body.drop 7) ?_
  generalize suffix : fun_eqTable.body.drop 7 = ss
  simp only [fun_eqTable, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  all_goals yul_vars
  rotate_left
  · rename_i bad cond
    rw [bool_eq_zero, decide_eq_false_iff_not] at cond
    exact (cond bad).elim
  rename_i start flag defn hnz _ chk hz
  subst start flag
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, show (32#256 : Word).toNat = 32 by rfl] at hnz
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hlen, Nat.not_lt] at hz
  have hN : (1#256 <<< count.toNat : Word).toNat = 2 ^ count.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
      Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  refine allocate_zero_b_spec henv hcd hf fun M fresh lim => ?_
  rw [one_one]
  intro p ep
  subst p
  yul_run using henv
  yul_vars
  refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
  yul_run
  yul_vars
  rename_i e1 _ e0
  subst e1 e0 ss
  have f := fresh.free
  rw [hN] at f
  have width : 0 < 2 ^ count.toNat := by positivity
  have base : TabFr m M M (1#256 <<< count.toNat) := ⟨fresh.len, rfl, fresh.kept⟩
  rw [← packed_one]
  have frame := base.store (a := 0) (packed 1) hf (by omega)
  rw [elemAddr] at frame
  refine eq_rows (s := .prefix) hf ?_ hz ?_ ?_ ?_ ?_ hN fresh lim ?_ ?_ frame ?_
  · exact le_rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro u T kept table i hi
    have coord := hA.same (m' := T) (fun j lo upper =>
      table.2.2 j (by rw [List.length_map] at upper; omega) (by omega))
    have eq : u.getD 0 0 = point := kept 0 (by decide)
    rw [EqSide.coord, eq, coord.2.2 i (by rw [List.length_map]; omega),
      getD_map_packed (hi.trans_le hz)]
  · intro j hj
    have : j = 0 := by omega
    subst j
    rw [elemAddr]
    exact Machine.load_store _ _ _
  intro v O _ ptr arr size fit kept
  show Q [v.getD 2 0] O
  rw [ptr 2 (by decide)]
  exact h hnz hz O arr size fit kept

end ZkEvm
