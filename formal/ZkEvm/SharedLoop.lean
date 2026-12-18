module

public import ZkEvm.SharedStart

@[expose] public section

/-! Both cached weights agree with their point polynomials, also at width zero. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 950000 in
private theorem shared_loop (henv : env.self.funs = funs) {l : List Word} (hl : 30 ≤ l.length)
    {xs ys : List EF} (le : xs.length ≤ ys.length)
    (ax : Arr m (l.getD 4 0) (xs.map packed)) (ay : Arr m (l.getD 1 0) (ys.map packed))
    (offset : l.getD 11 0 = BitVec.ofNat 256 (ys.length - xs.length))
    (width : l.getD 18 0 = BitVec.ofNat 256 xs.length) (one : l.getD 21 0 = 1#256)
    (acc : CommonAcc l xs ys (min 1 xs.length))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 30 ≤ u.length → (∀ j, j < 10 → u.getD j 0 = l.getD j 0) →
      u.getD 13 0 = packed (eqPoly xs (ys.drop (ys.length - xs.length))) →
      u.getD 28 0 = packed (nextMle xs (ys.drop (ys.length - xs.length))) → K .next u m) :
    SExecs R env ((sharedMiss.drop 14).take 2) l m K := by
  have size := ax.2.1
  rw [List.length_map] at size
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ i : ℕ, i ≤ xs.length + 1 ∧ 30 ≤ u.length ∧
    (∀ j, j < 19 → j ≠ 12 → j ≠ 13 → j ≠ 17 → u.getD j 0 = l.getD j 0) ∧
    u.getD 21 0 = BitVec.ofNat 256 i ∧ CommonAcc u xs ys (min i xs.length) ∧ M = m) ?_ ?_
  · exact ⟨1, by omega, hl, fun _ _ _ _ _ => rfl, one, acc, rfl⟩
  rintro u M ⟨i, hi, hu, same, idx, run, rfl⟩
  have len := (same 18 (by decide) (by decide) (by decide) (by decide)).trans width
  repeat yul_step
  · rename_i stop
    rw [idx, len, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)] at stop
    rw [min_eq_right (by omega)] at run
    obtain ⟨s, e, p⟩ := run
    have len' : (ys.drop (ys.length - xs.length)).length = xs.length := by
      rw [List.length_drop]; omega
    rw [nextAt_eq xs _ xs.length (le_refl _) (by omega),
      List.take_of_length_le (by rw [List.length_zipWith, len']; omega)] at e
    yul_run using henv
    refine fun_add_spec ?_
    rw [one_one, s, p, addW_packed, nextAt_full _ _ len'.symm]
    intro result hr
    subst result
    yul_run
    refine h _ (by simpa only [List.length_set] using hu) (fun j hj => ?_) ?_ ?_
    all_goals yul_locals
    · exact same j (by omega) (by omega) (by omega) (by omega)
    · exact e
  · rename_i more
    rw [idx, len, bool_ne_zero, decide_eq_true_iff, BitVec.lt_def,
      ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)] at more
    rw [min_eq_left more.le] at run
    refine shared_step henv hu le ?_ ?_ ?_ more idx run ?_
    · rw [same _ (by decide) (by decide) (by decide) (by decide)]; exact ax
    · rw [same _ (by decide) (by decide) (by decide) (by decide)]; exact ay
    · exact (same _ (by decide) (by decide) (by decide) (by decide)).trans offset
    intro v hv keep next acc'
    rw [turnEnd_next]
    yul_run
    refine fun _ => ⟨i + 1, by omega, hv, fun j hj a b c =>
      (keep _ (by omega) a b c).trans (same _ hj a b c), next, ?_, trivial⟩
    rw [min_eq_left (by omega)]
    exact acc'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
/-- A miss computes both values and fills the two flag bits. -/
theorem shared_miss (henv : env.self.funs = funs) {l : List Word} (hl : 30 ≤ l.length)
    {xs ys : List EF}
    (ax : Arr m (l.getD 4 0) (xs.map packed)) (ay : Arr m (l.getD 1 0) (ys.map packed))
    {entry : Word} (ptr : l.getD 7 0 = entry) (flag : l.getD 9 0 = entry + 96#256)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ u : List Word, 30 ≤ u.length → u.getD 7 0 = entry →
      K .next u (((m.store (entry + 32#256)
        (packed (eqPoly xs (ys.drop (ys.length - xs.length))))).store (entry + 64#256)
        (packed (nextMle xs (ys.drop (ys.length - xs.length))))).store (entry + 96#256) 3#256)) :
    SExecs R env sharedMiss l m K := by
  refine SExecs.append (a := sharedMiss.take 12) (b := sharedMiss.drop 12) ?_
  refine shared_bounds henv hl ax ay fun u hu eu le off len zero => ?_
  rw [andThen_next]
  refine SExecs.append (a := (sharedMiss.drop 12).take 2) (b := sharedMiss.drop 14) ?_
  refine shared_first henv hu le (by rw [eu _ (by decide)]; exact ax)
    (by rw [eu _ (by decide)]; exact ay) off len zero fun v hv ev one run => ?_
  rw [andThen_next]
  have small : ∀ j, j < 10 → v.getD j 0 = l.getD j 0 := fun j hj =>
    (ev _ (by omega) (by omega) (by omega) (by omega)).trans (eu _ hj)
  refine SExecs.append (a := (sharedMiss.drop 14).take 2) (b := sharedMiss.drop 16) ?_
  refine shared_loop henv hv le (by rw [small _ (by decide)]; exact ax)
    (by rw [small _ (by decide)]; exact ay)
    ((ev _ (by decide) (by decide) (by decide) (by decide)).trans off)
    ((ev _ (by decide) (by decide) (by decide) (by decide)).trans len)
    one run fun w hw ew eq next => ?_
  rw [andThen_next]
  yul_run
  have p := (ew 7 (by decide)).trans ((small 7 (by decide)).trans ptr)
  have f := (ew 9 (by decide)).trans ((small 9 (by decide)).trans flag)
  rw [p, f, eq, next]
  exact h w hw p

end ZkEvm
