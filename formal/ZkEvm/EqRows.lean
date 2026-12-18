module

public import ZkEvm.EqSweep

@[expose] public section

/-! The outer loop doubles the number of equality weights once per coordinate. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def EqSide.loop (s : EqSide) : List Stmt :=
  [.loop (.op .lt [.var (s.base + 5), .var s.count])
    [.set [s.base + 5] (.op .add [.var (s.base + 5), .lit 1])] s.outer]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem eq_rows {s : EqSide} (hf : 128 ≤ free m) {l : List Word} (hl : s.locals ≤ l.length)
    {ps : List EF} {count : Word} (len : count.toNat ≤ ps.length)
    (size : l.getD s.count 0 = count) (ptr : l.getD s.dest 0 = m.load 64#256)
    (width : l.getD (s.base + 4) 0 = 1#256) (zero : l.getD (s.base + 5) 0 = 0#256)
    {M N : Machine} {num : Word} (numEq : num.toNat = 2 ^ count.toNat)
    (alloc : Fresh m M num) (lim : free M < 2 ^ 64)
    (read : ∀ (u : List Word) T, (∀ j, j < s.base + 4 → u.getD j 0 = l.getD j 0) →
      TabFr m M T num → ∀ i, i < count.toNat → T.load (s.coord u i) = packed (ps.getD i 0))
    (first : EqCells m N ps 0 1) (start : TabFr m M N num)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (v : List Word) O, s.locals ≤ v.length → (∀ j, j < s.base + 4 → v.getD j 0 = l.getD j 0) →
      Arr O (m.load 64#256) ((evalEq (ps.take count.toNat)).map packed) →
      free O = free m + 32 + 32 * 2 ^ count.toNat → free O < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → O.byte i = m.byte i) → K .next v O) :
    SExecs R env s.loop l N K := by
  have cells := alloc.free
  rw [numEq] at cells
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ i : ℕ, i ≤ count.toNat ∧ s.locals ≤ u.length ∧
    (∀ j, j < s.base + 4 → u.getD j 0 = l.getD j 0) ∧ u.getD (s.base + 4) 0 = BitVec.ofNat 256 (2 ^ i) ∧
    u.getD (s.base + 5) 0 = BitVec.ofNat 256 i ∧ EqCells m T ps i (2 ^ i) ∧ TabFr m M T num) ?_ ?_
  · exact ⟨0, Nat.zero_le _, hl, fun _ _ => rfl, width, zero, first, start⟩
  rintro u T ⟨i, hi, hu, same, len', idx, prev, frame⟩
  have room : s.base + 26 ≤ s.locals := by cases s <;> decide
  have guard : s.count < s.base + 4 := by cases s <;> decide
  have p := (same s.dest s.dst).trans ptr
  refine SEval1.pure2 (fun _ _ => rfl) (SEval1.var (SEval1.var ⟨fun stop => ?_, fun more => ?_⟩))
  · rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, idx, same _ guard, size,
      ofNat_toNat_lt (by omega)] at stop
    have eq : i = count.toNat := by omega
    subst i
    have n : (evalEq (ps.take count.toNat)).length = 2 ^ count.toNat := by
      rw [evalEq_length, List.length_take, min_eq_left len]
    have fm : free T = free M := congrArg BitVec.toNat frame.2.1
    rw [andThen_next]
    refine SExecs.nil (h u T hu same ⟨?_, ?_, fun j hj => ?_⟩ (fm.trans cells)
      (lt_of_eq_of_lt fm lim) frame.2.2)
    · rw [frame.1, numEq, List.length_map, n]
    · have fm0 : free m = (m.load 64#256).toNat := rfl
      rw [List.length_map, n]
      omega
    · rw [List.length_map] at hj
      rw [getD_map_packed hj]
      exact prev j (by omega)
  · rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, idx, same _ guard, size,
      ofNat_toNat_lt (by omega)] at more
    have pow : 2 ^ (i + 1) ≤ 2 ^ count.toNat := Nat.pow_le_pow_right (by omega) more
    refine eq_round (s := s) hu hf (by omega) (more.trans_le len) p len' idx
      (read _ T same frame i more) prev frame ?_
    intro v U hv kept w new frame'
    rw [turnEnd_next]
    yul_run
    rename_i k hk
    rw [kept _ (by omega) (by omega), idx, ← BitVec.ofNat_add] at hk
    subst k
    refine fun _ => ⟨i + 1, more, ?_, fun j hj => ?_, ?_, ?_, new, frame'⟩
    all_goals yul_locals
    · exact hv
    · exact (kept _ (by omega) (by omega)).trans (same _ hj)
    · exact w

end ZkEvm
