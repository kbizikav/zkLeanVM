module

public import ZkEvm.EqProduct
public import ZkEvm.EqStage

@[expose] public section

/-! The inner equality-table loop descends from the old width to zero. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


/-- The same descending loop and the final doubling occur at both sites. -/
private theorem EqSide.sweep (s : EqSide) : s.outer.drop 5 =
    [.loop (.var (s.base + 7)) [.set [s.base + 7] (.op .add [.var (s.base + 7),
      .lit 115792089237316195423570985008687907853269984665640564039457584007913129639935])] s.inner,
     .set [s.base + 4] (.op .shl [.lit 1, .var (s.base + 4)])] := by
  cases s <;> rfl

theorem EqSide.dst (s : EqSide) : s.dest < s.base + 4 := by cases s <;> decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem eq_sweep {s : EqSide} {l : List Word} (hl : s.locals ≤ l.length) {M N : Machine}
    {ps : List EF} {i : ℕ} {num : Word}
    (hf : 128 ≤ free m) (fit : free m + 32 + 32 * 2 ^ (i + 1) < 2 ^ 64)
    (hi : i < ps.length) (ptr : l.getD s.dest 0 = m.load 64#256)
    (width : l.getD (s.base + 4) 0 = BitVec.ofNat 256 (2 ^ i))
    (idx : l.getD (s.base + 7) 0 = BitVec.ofNat 256 (2 ^ i))
    (op : EqOperand s l (ps.getD i 0)) (prev : EqCells m N ps i (2 ^ i))
    (frame : TabFr m M N num) {K : Flow → List Word → Machine → Prop}
    (h : ∀ (v : List Word) O, s.locals ≤ v.length → (∀ j, j < s.base + 6 → j ≠ s.base + 4 → v.getD j 0 = l.getD j 0) →
      v.getD (s.base + 4) 0 = BitVec.ofNat 256 (2 ^ (i + 1)) →
      EqCells m O ps (i + 1) (2 ^ (i + 1)) → TabFr m M O num → K .next v O) :
    SExecs R env (s.outer.drop 5) l N K := by
  have twice := pow_succ (2 : ℕ) i
  rw [s.sweep]
  refine SExecs.loop ?_
  refine STurns.inv (fun u T => ∃ j : ℕ, j ≤ 2 ^ i ∧ s.locals ≤ u.length ∧
    (∀ k, k < s.base + 7 → u.getD k 0 = l.getD k 0) ∧ u.getD (s.base + 7) 0 = BitVec.ofNat 256 j ∧
    EqOperand s u (ps.getD i 0) ∧ EqStage m M T num ps i j) ?_ ?_
  · exact ⟨2 ^ i, le_rfl, hl, fun _ _ => rfl, idx, op,
      prev, fun _ lo high => False.elim (by omega), frame⟩
  rintro u T ⟨j, hj, hu, same, cur, operand, stage⟩
  have room : s.base + 26 ≤ s.locals := by cases s <;> decide
  have zero : u.getD (s.base + 7) 0 = 0 ↔ j = 0 := by
    rw [cur, ← BitVec.toNat_inj, ofNat_toNat_lt (by omega)]
    rfl
  refine SEval1.var ⟨fun done => ?_, fun more => ?_⟩
  · rw [zero] at done
    subst j
    yul_run
    rename_i n hn
    rw [same (s.base + 4) (by omega), width, shl1, Nat.mul_comm, ← twice] at hn
    subst n
    refine h _ T (by simpa only [List.length_set] using hu) (fun k hk ne => ?_) ?_
      (fun k hk => stage.next k (by omega) hk) stage.frame
    all_goals yul_locals
    exact same _ (by omega)
  · have gt : j ≠ 0 := fun z => more (zero.mpr z)
    obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    have p := (same s.dest (by have := s.dst; omega)).trans ptr
    refine eq_children hu operand cur (x := (evalEq (ps.take i)).getD a 0)
      (by rw [p]; exact stage.prev _ (by omega)) ?_
    intro v hv eq
    rw [p, turnEnd_next]
    yul_run
    rename_i w hw
    rw [eq (s.base + 7) (by omega), cur, BitVec.ofNat_add] at hw
    have w' : w = BitVec.ofNat 256 a := hw.trans (add_one_not _)
    clear hw
    subst w
    refine fun _ => ⟨a, by omega, ?_, fun k hk => ?_, ?_, ⟨?_, ?_, ?_⟩,
      stage.advance hf fit hi hj⟩
    all_goals yul_locals
    · exact hv
    · exact (eq k (by omega)).trans (same _ hk)
    · exact (eq (s.base + 8) (by omega)).trans operand.odd
    · exact (eq (s.base + 9) (by omega)).trans operand.top
    · exact (eq (s.base + 10) (by omega)).trans operand.even

def EqSide.coord (s : EqSide) (l : List Word) (i : ℕ) : Word :=
  match s with
  | .prefix => l.getD 0 0 + BitVec.ofNat 256 i <<< 5 + 32#256
  | .suffix => l.getD 1 0 + (l.getD 8 0 + BitVec.ofNat 256 i) <<< 5 + 32#256

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1300000 in
theorem eq_round {s : EqSide} {l : List Word} (hl : s.locals ≤ l.length) {M N : Machine}
    {ps : List EF} {i : ℕ} {num : Word}
    (hf : 128 ≤ free m) (fit : free m + 32 + 32 * 2 ^ (i + 1) < 2 ^ 64)
    (hi : i < ps.length) (ptr : l.getD s.dest 0 = m.load 64#256)
    (width : l.getD (s.base + 4) 0 = BitVec.ofNat 256 (2 ^ i)) (idx : l.getD (s.base + 5) 0 = BitVec.ofNat 256 i)
    (coord : N.load (s.coord l i) = packed (ps.getD i 0))
    (prev : EqCells m N ps i (2 ^ i)) (frame : TabFr m M N num)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ (v : List Word) O, s.locals ≤ v.length → (∀ j, j < s.base + 6 → j ≠ s.base + 4 → v.getD j 0 = l.getD j 0) →
      v.getD (s.base + 4) 0 = BitVec.ofNat 256 (2 ^ (i + 1)) →
      EqCells m O ps (i + 1) (2 ^ (i + 1)) → TabFr m M O num → K .next v O) :
    SExecs R env s.outer l N K := by
  rw [← List.take_append_drop 5 s.outer]
  refine SExecs.append ?_
  generalize rest : s.outer.drop 5 = ss
  cases s <;> simp only [EqSide.coord, EqSide.locals, EqSide.base, EqSide.dest, Nat.reduceAdd] at *
  all_goals
    yul_run
    yul_locals
    rename_i h6 _ _ _ _ h7 h8 h9 h10
    rw [idx, coord] at h6
    subst h6 h7 h8 h9 h10 ss
    refine eq_sweep ?_ hf fit hi ?_ ?_ ?_ ⟨?_, ?_, ?_⟩ prev frame ?_
    all_goals simp only [EqSide.locals, EqSide.base, EqSide.dest, Nat.reduceAdd]
    · simpa only [List.length_set] using hl
    · yul_locals
      exact ptr
    · yul_locals
      exact width
    · yul_locals
      exact width
    · yul_locals
    · yul_locals
    · yul_locals
    intro v O hv same size cells out
    refine h v O hv (fun j hj ne => ?_) size cells out
    rw [same j hj ne]
    yul_locals

end ZkEvm
