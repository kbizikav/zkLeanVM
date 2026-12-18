module

public import ZkGuest.MaskedLayer
public import ZkGuest.Replay
public import ZkLeanVM.GkrZk

@[expose] public section

/-! The top numerator uses five adjacent-pair reductions. Its relation follows the 38 layer relations in the guest's two arrays. -/

namespace ZkGuest.Reader

open ZkStatement ZkLeanVM.Guest

/-- The masked quotient's two reads straddle a scalar from the first rate. -/
def Masked.LineAt (π : List F → List F) (m : Memory) (fs frame : F) : Prop :=
  cell m (frame + 15) = cell m (frame + 13) + 8 ∧
  Receipt π m 20 fs (cell m (frame + 13)) (cell m (frame + 14)) ∧
  Receipt π m 40 (cell m (frame + 13)) (cell m (frame + 17)) (cell m (frame + 18))

abbrev Masked.Quotient.Post (π : List F → List F) (m : Memory) (fp : F) :=
  Masked.LineAt π m (cell m (fp + 2)) fp

end ZkGuest.Reader

namespace ZkGuest.MaskedTop

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedLayer (Row)

variable (m : Memory)

def total (n : ℕ) (a b : F) := numer (efs m a n) (efs m b n)

theorem fold (n : ℕ) (a b c d : F)
    (hn : upNum (efs m a (2 * n)) (efs m b (2 * n)) = efs m c n)
    (hd : upDen (efs m b (2 * n)) = efs m d n) : total m (2 * n) a b = total m n c d := by
  unfold total
  rw [← hn, ← hd]
  exact (numer_up _ _ (by simp [efs]) (by simp [efs])).1.symm

theorem single (a b : F) : total m 1 a b = ef m a := by
  simp [total, efs_cons, show ∀ x, efs m x 0 = [] from fun _ => rfl, numer]

theorem split (a : F) : topNumerator (efs m a 64) = total m 32 a (a + 160) := by
  have h : efs m a 64 = efs m a 32 ++ efs m (a + 160) 32 := by
    rw [efs, show 64 = 32 + 32 from rfl, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.mul_add, natToF_add, add_assoc]
    rfl
  rw [h]
  exact topNumerator_eq (by simp [efs])

def Post (π : List F → List F) (m : Memory) (x : Row) (fp : F) : Prop :=
  let t := cell m (fp + 15)
  let v := cell m (fp + 18)
  let p := cell m (fp + 3)
  Reader.Masked.Quotient.Post π m fp ∧
    ∃ pow table, Powers m 33 t pow ∧
      topNumerator (efs m v 64) = dotSum m false (cell m (fp + 14)) (pow + 5) 32 +
        ef m (cell m (fp + 4) + 190) ∧
      (0 : EF) = dotSum m false (p + 320) (pow + 5) 32 + ef m (cell m (fp + 5) + 190) ∧
      Sampled π m 4 (cell m (fp + 17)) x.fs x.point ∧ EqTable m 5 x.point table ∧
      x.num = dotSum m false v table 32 ∧ x.den = dotSum m false (v + 160) table 32 ∧
      x.numWeight = ef m t * dotSum m false p table 32 ∧
      x.denWeight = ef m t * dotSum m false (p + 160) table 32

def result (m : Memory) (fp : F) : Row :=
  ⟨cell m (fp + 6), cell m (fp + 7), ef m (cell m (fp + 8)), ef m (cell m (fp + 9)),
   ef m (cell m (fp + 10)), ef m (cell m (fp + 11))⟩

def Quotient (π : List F → List F) (m : Memory) (fp : F) : Prop :=
  ∃ x, Post π m x fp ∧ MaskedLayer.Chain π m fp 5 19 x (result m fp)

end ZkGuest.MaskedTop
