module

public import ZkGuest.ReaderRounds

@[expose] public section

/-! The first batch, initial sponge and fold loop are linked by the call frame at the end of the batching code. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {x : List F} {a : Arrays}
  {heights : List (ℕ × ℕ × ℕ × F)} {opened : F → Prop}

def openingFrame (m : Memory) (fp : F) := cell m (fp + 7663)

def openingState (m : Memory) (fp : F) (x : List F) : Whir.St :=
  (24, 28, 0, initialBatch m fp x, commitmentAt m fp false, [], [])

def openingBatch (m : Memory) (fp : F) (x : List F) : Batch :=
  (efs m (cell m (fp + 4851)) 254, initialBatch m fp x)

structure OpeningCall (m : Memory) (fp : F) (opened : F → Prop) : Prop where
  start : cell m (openingFrame m fp + 2) = cell m (fp + 4822)
  vars : cell m (openingFrame m fp + 3) = 24
  rate : cell m (openingFrame m fp + 4) = 4
  root : cell m (openingFrame m fp + 5) = cell m (fp + 42)
  point : cell m (openingFrame m fp + 6) = cell m (fp + 43)
  weights : cell m (openingFrame m fp + 7) = cell m (fp + 4851)
  claim : cell m (openingFrame m fp + 8) = cell m (fp + 7653)
  run : opened (openingFrame m fp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem opening_call (post : Rec.Spec Poseidon.permute m opened fp) : OpeningCall m fp opened := by
  have p18 := (afterFacts post 17).1
  obtain ⟨h, a, b, c, d, e, f, g⟩ := afterFacts p18 779
  exact ⟨h, a, b, c, d, e, f, g⟩

theorem first_round (post : Rec.Spec Poseidon.permute m opened fp)
    (input : cells m (cell m (fp + 2)) 8 = x)
    (zero : cells m 8 8 = List.replicate 8 0)
    (init : cell m a.carry = cell m (openingFrame m fp + 2))
    (root : cell m (a.carry + 1) = cell m (openingFrame m fp + 5))
    (target : cell m (a.carry + 2) = cell m (openingFrame m fp + 8))
    (dom : cell m (a.carry + 3) =
      cell m (openingFrame m fp + 3) + cell m (openingFrame m fp + 4)) :
    AtRound m a (openingBatch m fp x) 0 (cell m (fp + 4812)) (openingState m fp x) := by
  have call := opening_call post
  unfold AtRound
  rw [natToF_zero, mul_zero, add_zero, dom, call.vars, call.rate, init, root, target,
    call.start, call.root, call.claim]
  exact ⟨rfl, rfl, (openingBatch m fp x).1, [], ⟨rfl, rfl, rfl, whirGamma m fp,
    whir_draw zero (afterFacts post 16).1, first_batch post input⟩, rfl, .nil⟩

theorem opening_rounds (post : Rec.Spec Poseidon.permute m opened fp)
    (input : cells m (cell m (fp + 2)) 8 = x)
    (zero : cells m 8 8 = List.replicate 8 0)
    (table : HeightsOk heights) (gr : F)
    (start : Open.Loop Poseidon.permute m heights 1 liftShape (openingFrame m fp)
      a.combs a.rands a.points a.stirs a.carry gr) :
    ∃ dst t, WithOpenings m (cell m (fp + 4812)) dst false false (turnTotal 0 4)
      (roundOpenings m gr 0 4)
      (forIn (List.range' 0 4) (openingState m fp x) (whirTurn liftConfig)) t ∧
      AtRound m a (openingBatch m fp x) 4 dst t := by
  obtain ⟨init, root, target, dom, z, co, ra, pt, qs, car, j, hj, count, turns⟩ := start
  have h := first_round (a := a) post input zero init root target dom
  change j ≤ 4 at hj
  obtain rfl : j = 0 := natToF_inj (by unfold P; omega) (by decide) (count.symm.trans z)
  simp only [co, ra, pt, qs, car, Nat.sub_zero] at turns
  exact h.run (loop := gr) zero table (fun i hi => turns i (Nat.zero_le _) hi) 4 (by decide)

end ZkGuest.Reader
