module

public import ZkGuest.Obstruction

@[expose] public section

/-!
# Capacities at reachable reductions

A reached execution can be any valid execution with the required public
input. Tracking the record sent at the previous call either identifies
the capacity or exhibits a collision of two records read along the way.
-/

namespace ZkGuest.Recursion

open ZkStatement ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

variable {root e : Execution}

def Known (cap : List F) : Prop := ∃ i, cap = Node.halfCap i

def RecordAt (root : Execution) (tag : List F) (a : StepInfo BClaim) : Prop :=
  ∃ e, Reached root e ∧
    ((tag = stepHead ∧ programs.Reads e a) ∨ (tag = leafHead ∧ programs.ReadsLeaf e a))

def Collision (root : Execution) : Prop :=
  ∃ tag a tag' b, RecordAt root tag a ∧ RecordAt root tag' b ∧
    hashInfo Poseidon.permute tag a = hashInfo Poseidon.permute tag' b ∧ a ≠ b

theorem RecordAt.read {tag a} (h : RecordAt root tag a) :
    tag.length = 8 ∧ ∃ e, ReadsInfo e a := by
  rcases h with ⟨e, _, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩ <;> exact ⟨rfl, e, h.1⟩

theorem runs_step {e} (h : RunsStep e) :
    ∃ i x, e.Valid Poseidon.permute (programs.step i) x := by
  rcases h with ⟨x, v⟩ | ⟨x, v⟩
  · exact ⟨0, x, v⟩
  · exact ⟨1, x, v⟩

private theorem step_header (h : RunsStep e) :
    cell e.memory (e.fp + 18) = 1346585649 := by
  have get : cells e.memory (e.fp + 18) 8 = stepHead := by
    have hm {p x} (v : e.Valid Poseidon.permute p x) : e.memory.size ≤ 2 ^ 26 := by
      obtain ⟨k, hk, _, le⟩ := v.1
      exact hk.trans_le (Nat.pow_le_pow_right (by decide) le)
    rcases h with ⟨_, v⟩ | ⟨_, v⟩
    · obtain ⟨_, head⟩ := Step0.head _ _ (Step0.start _ v).1
      obtain ⟨_, _, h, _⟩ := Step0.info _ _ (hm v) head
      exact h
    · obtain ⟨_, head⟩ := Step1.head _ _ (Step1.start _ v).1
      obtain ⟨_, _, h, _⟩ := Step1.info _ _ (hm v) head
      exact h
  rw [cells_eight] at get
  exact (List.cons.inj get).1

/-- At the root there is no incoming call. The node has a region
address where a lift has its tag, and a small pointer where a step
has its tag. -/
theorem node_roles (h : RunsProgram e Node.program) :
    ¬ RunsProgram e Lift.program ∧ ¬ RunsStep e := by
  obtain ⟨_, v⟩ := h
  obtain ⟨⟨_, s⟩, hregion, h8, h32, _⟩ := Node.start _ v
  obtain ⟨_, h7, _, _, _, h18, _, _, hin, _⟩ := Node.seg1 _ _ h8 h32 hregion s
  constructor
  · rintro ⟨_, vl⟩
    obtain ⟨run, z, one, _⟩ := Lift.start _ vl
    have head := (Lift.seg1 _ _ z one run).2.1
    rw [cells_eight] at head
    have clash : (4096 : F) = 1279677489 := h7.symm.trans (List.cons.inj head).1
    exact absurd clash (by decide)
  · intro hs
    have hp : e.fp + 19 = 1346585649 := h18.symm.trans (step_header hs)
    have ha : e.fp + 22 = 1346585652 := by
      rw [show e.fp + 22 = e.fp + 19 + 3 by rw [add_assoc]; rfl, hp]
      rfl
    obtain ⟨k, hk, _, le⟩ := v.1
    have small := hin 0 (by decide)
    rw [show natToF 0 = 0 from rfl, add_zero, ha, In, hk] at small
    exact absurd (small.trans_le (Nat.pow_le_pow_right (by decide) le)) (by decide)

def Inherits (e : Execution) : Prop :=
  (RunsProgram e Lift.program → Known (Lift.leaf e).cap) ∧
  (RunsStep e → Known (Step.record e).cap)

private theorem sent {cap x c} (r : Reached root e) (ih : Inherits e)
    (call : programs.Verified e cap x c) :
    ∃ tag a, RecordAt root tag a ∧ hashInfo Poseidon.permute tag a = x ∧ Known a.cap := by
  obtain ⟨caller, _, _, fp, site, _⟩ := call
  cases site with
  | node run i =>
    obtain ⟨_, v⟩ := run
    obtain ⟨cap, _, read, _⟩ := node_calls v i
    exact ⟨_, _, ⟨_, r, .inr ⟨rfl, read⟩⟩, rfl, i, cap.trans (capOf_step i)⟩
  | lift run =>
    obtain ⟨_, v⟩ := run
    obtain ⟨_, _, read, cap, _⟩ := lift_calls v
    exact ⟨_, _, ⟨_, r, .inl ⟨rfl, read⟩⟩, rfl, cap.symm ▸ ih.1 ⟨_, v⟩⟩
  | @step p run hp t _ mem =>
    have hs : RunsStep e := by
      rcases hp with rfl | rfl
      · exact .inl run
      · exact .inr run
    obtain ⟨i, _, v⟩ := runs_step hs
    obtain ⟨_, _, _, calls, _⟩ := step_calls i v
    obtain ⟨cap, read, _⟩ := calls t (List.mem_map.mpr ⟨(t, fp), mem, rfl⟩)
    exact ⟨_, _, ⟨_, r, .inl ⟨rfl, read⟩⟩, rfl, cap.symm ▸ ih.2 hs⟩

theorem Reached.inherits (node : RunsProgram root Node.program) (h : ¬ Collision root)
    (r : Reached root e) : Inherits e := by
  induction r with
  | node =>
    obtain ⟨nl, ns⟩ := node_roles node
    exact ⟨fun l => (nl l).elim, fun s => (ns s).elim⟩
  | @child parent p x c child reach target call truth v ih =>
    obtain ⟨tag, a, read, hash, known⟩ := sent reach ih call
    have r : Reached root child := .child reach target call truth v
    have same {tag' b} (rb : RecordAt root tag' b)
        (hb : hashInfo Poseidon.permute tag' b = cells child.memory 0 8) : Known b.cap := by
      have eq : a = b := by
        by_contra ne
        exact h ⟨_, _, _, _, read, rb, hash.trans ((cells_publicInput _ _ v).symm.trans hb.symm), ne⟩
      exact eq ▸ known
    constructor
    · rintro ⟨_, vl⟩
      obtain ⟨hl, rl, _⟩ := lift_calls vl
      exact same ⟨_, r, .inr ⟨rfl, rl⟩⟩ (hl.trans (cells_publicInput _ _ vl).symm)
    · intro s
      obtain ⟨i, _, vs⟩ := runs_step s
      obtain ⟨hs, rs, _⟩ := step_calls i vs
      exact same ⟨_, r, .inl ⟨rfl, rs⟩⟩ (hs.trans (cells_publicInput _ _ vs).symm)

end ZkGuest.Recursion
