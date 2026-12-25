module

public import LeanVM.Hiding.StepWire
public import LeanVM.Hiding.Trees

@[expose] public section

/-!
# The trees of the masked proof

The table's tree, then, if the argument is accepted, the opening's: the first masks', each
switch's oracle and masks, the fresh code's and the blinds'.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge
  LeanVM.ZeroKnowledge.Opening

variable {s : Piop.Shape} {c : WhirConfig}

/-- The shape of a tree of `2 ^ h` rows of `w` elements. -/
def shapeOf (w h : ℕ) : Shape := (leafWidth w - w, leafWidth w / 8 - 1, h)

theorem hasTrees_commit (w h : ℕ) : HasTrees (Seg.commit w h) [shapeOf w h] := fun _ => rfl

theorem hasTrees_seq {α : Type} : ∀ (ss : List (Seg α)) (tss : List (List Shape)),
    List.Forall₂ HasTrees ss tss → HasTrees (Seg.seq ss) tss.flatten
  | [], [], _ => hasTrees_ret _
  | _ :: ss, ts :: tss, .cons h hs =>
    h.then (ts' := tss.flatten) (fun _ => (hasTrees_seq ss tss hs).then fun _ => hasTrees_ret _)

theorem hasTrees_rates : ∀ n, HasTrees (Seg.rates n) []
  | 0 => hasTrees_ret _
  | 1 => fun _ => rfl
  | n + 2 => by
    exact (hasTrees_rates (n + 1)).skip fun _ => (hasTrees_act (x := .dup) id).skip fun _ =>
      (show HasTrees Seg.draw [] from fun _ => rfl).skip fun _ => hasTrees_ret _

theorem hasTrees_efs (n : ℕ) : HasTrees (Seg.efs n) [] := by
  exact (hasTrees_rates _).skip fun _ => hasTrees_ret _

theorem hasTrees_ef : HasTrees Seg.ef [] := by
  exact (hasTrees_efs 1).skip fun _ => hasTrees_ret _

theorem hasTrees_grind (bits : ℕ) : HasTrees (Seg.grind bits) [] := by
  unfold Seg.grind; split
  · exact hasTrees_ret _
  · exact hasTrees_act id

theorem hasTrees_rounds (d bits : ℕ) : ∀ (ts : List (List EF)) (target : EF),
    HasTrees (Seg.rounds d bits ts target) []
  | [], _ => hasTrees_ret _
  | _ :: ts, _ => by
    rw [Seg.rounds]
    exact (hasTrees_send _ _).skip fun _ => (hasTrees_grind _).skip fun _ =>
      hasTrees_ef.skip fun _ => (hasTrees_rounds d bits ts _).skip fun _ => hasTrees_ret _

theorem hasTrees_line {n d : ℕ} (m : Line.Coins n d EF) : HasTrees (Seg.line m) [] := by
  exact (hasTrees_send _ _).skip fun _ => hasTrees_ef.skip fun _ =>
    (hasTrees_send _ _).skip fun _ => hasTrees_ret _

theorem hasTrees_batch {n d : ℕ} (m : Batch.View n d) : HasTrees (Seg.batch m) [] := by
  exact (hasTrees_act (x := .dup) id).skip fun _ => hasTrees_ef.skip fun _ =>
    (hasTrees_send _ _).skip fun _ => (hasTrees_rounds _ _ _ _).skip fun _ => hasTrees_ret _

theorem hasTrees_argument (v : Piop.View s) : HasTrees (Seg.argument v) [] := by
  unfold Seg.argument
  have hl : ∀ i : Fin s.layers, HasTrees (Seg.layer (v.2.1 i)) [] := fun i => by
    exact (hasTrees_act (x := .dup) id).skip fun _ => hasTrees_ef.skip fun _ =>
      (hasTrees_batch _).skip fun _ => (hasTrees_line _).skip fun _ => hasTrees_ef.skip fun _ =>
        hasTrees_ret _
  have h1 := hasTrees_seq ((List.finRange s.layers).map fun i => Seg.layer (v.2.1 i))
    ((List.finRange s.layers).map fun _ => []) (by
      simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun i _ => hl i)
  have h2 := hasTrees_seq ((List.ofFn v.2.2.1).map fun x => Seg.sendEFs 1 [x])
    ((List.ofFn v.2.2.1).map fun _ => []) (by
      simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun x _ => hasTrees_send _ _)
  simp only [List.map_const', List.flatten_replicate_nil] at h1 h2
  exact (hasTrees_line _).skip fun _ => (hasTrees_efs _).skip fun _ => h1.skip fun _ =>
    h2.skip fun _ => hasTrees_ef.skip fun _ => (hasTrees_batch _).skip fun _ =>
    (hasTrees_line _).skip fun _ => (hasTrees_efs _).skip fun _ =>
    (hasTrees_act (x := .dup) id).skip fun _ => hasTrees_ef.skip fun _ => hasTrees_ret _

theorem hasTrees_indices (bits n : ℕ) : HasTrees (Seg.indices bits n) [] :=
  (hasTrees_rates _).skip fun _ => hasTrees_ret _

theorem hasTrees_reveal (trees : List ℕ) (n : ℕ) (js : List ℕ) :
    HasTrees (Seg.reveal trees n js) [] := fun _ => by
  simp only [Seg.reveal]
  induction trees with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, trees_append, ih, List.append_nil]
    induction (List.range n) with
    | nil => rfl
    | cons k ks ih' => simpa [trees] using ih'

theorem hasTrees_opening {n : ℕ} (bits : ℕ) (target : EF) (m : Batch.View n (zkWhirEll - 1)) :
    HasTrees (Seg.opening bits target m) [] :=
  (hasTrees_send _ _).skip fun _ => hasTrees_ef.skip fun _ =>
    (hasTrees_rounds _ _ _ _).skip fun _ => hasTrees_ret _

/-- The trees of switch `i`: the next oracle's and its masks'. -/
def switchTrees (c : WhirConfig) (i : ℕ) : List Shape :=
  [shapeOf (5 * 2 ^ (c.oracle (i + 1)).fold) (c.oracle (i + 1)).logHeight,
   shapeOf (5 * groupSize c (i + 1)) c.maskLogDomain]

/-- The opening's trees. -/
def whirTrees (c : WhirConfig) : List Shape :=
  shapeOf (5 * groupSize c 0) c.maskLogDomain ::
    ((List.range c.nRounds).flatMap (switchTrees c) ++
      [shapeOf 5 (c.oracle c.nRounds).logHeight, shapeOf (5 * (sources c).length) c.maskLogDomain])

/-- The proof's trees: the table's, then the opening's if it is sent. -/
def stepTrees (c : WhirConfig) (ok : Bool) : List Shape :=
  shapeOf (2 ^ (c.oracle 0).fold) (c.oracle 0).logHeight :: if ok then whirTrees c else []

theorem hasTrees_switch (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation)
    (i : Switch c) : HasTrees (Seg.switch v d rho start i) (switchTrees c i.val) := by
  unfold Seg.switch
  exact HasTrees.cons (hasTrees_commit _ _) fun _ => HasTrees.cons (hasTrees_commit _ _) fun _ =>
    (hasTrees_efs _).skip fun _ => (hasTrees_send _ _).skip fun _ => (hasTrees_grind _).skip fun _ =>
    (hasTrees_indices _ _).skip fun _ => (hasTrees_reveal _ _ _).skip fun _ =>
    (hasTrees_act (x := .dup) id).skip fun _ => hasTrees_ef.skip fun _ =>
    (hasTrees_opening _ _ _).skip fun _ => hasTrees_ret _

theorem hasTrees_whir (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation) :
    HasTrees (Seg.whir v d rho start) (whirTrees c) := by
  unfold Seg.whir whirTrees
  have hs := hasTrees_seq ((List.finRange c.nRounds).map (Seg.switch v d rho start))
    ((List.finRange c.nRounds).map fun i => switchTrees c i.val) (by
      simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun i _ => hasTrees_switch _ _ _ _ i)
  have e : ((List.finRange c.nRounds).map fun i => switchTrees c i.val).flatten =
      (List.range c.nRounds).flatMap (switchTrees c) := by
    rw [List.flatMap]
    exact congrArg List.flatten (List.ext_getElem (by simp) fun i _ _ => by simp)
  rw [e] at hs
  refine (hasTrees_act (x := .dup) id).skip fun _ => hasTrees_ef.skip fun _ =>
    HasTrees.cons (hasTrees_commit _ _) fun _ => (hasTrees_opening _ _ _).skip fun _ => hs.then (ts' := [shapeOf 5 (c.oracle c.nRounds).logHeight,
      shapeOf (5 * (sources c).length) c.maskLogDomain]) (fun _ => ?_)
  exact HasTrees.cons (hasTrees_commit _ _) fun _ => HasTrees.cons (hasTrees_commit _ _) fun _ =>
    (hasTrees_send _ _).skip fun _ => hasTrees_ef.skip fun _ => (hasTrees_send _ _).skip fun _ =>
    (hasTrees_seq _ (List.ofFn fun _ : Mask c => []) (by
      rw [List.forall₂_iff_get]
      exact ⟨by simp, fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_ofFn]; exact hasTrees_send _ _⟩)).then
      (ts' := []) (fun _ => (hasTrees_grind _).skip fun _ => (hasTrees_indices _ _).skip fun _ =>
        (hasTrees_reveal _ _ _).skip fun _ => (hasTrees_act (x := .dup) id).skip fun _ =>
        hasTrees_ef.skip fun _ => (hasTrees_act (x := .dup) id).skip fun _ =>
        (hasTrees_indices _ _).skip fun _ => (hasTrees_reveal _ _ _).skip fun _ =>
        (hasTrees_rounds _ _ _ _).skip fun _ => hasTrees_ret _) (by simp)

theorem hasTrees_step (dims : List F) (v : ZeroKnowledge.View s c) (d : Draws c) (rho : OOD c)
    (start : Relation) : HasTrees (Seg.step dims v d rho start) (stepTrees c v.2.isSome) := by
  unfold Seg.step stepTrees
  refine (hasTrees_send _ _).skip fun _ => HasTrees.cons (hasTrees_commit _ _) fun _ =>
    (hasTrees_efs _).skip fun _ => (hasTrees_act (x := .dup) id).skip fun _ => hasTrees_ef.skip fun _ =>
    (hasTrees_act (x := .dup) id).skip fun _ => (hasTrees_efs _).skip fun _ =>
    (hasTrees_argument _).skip fun _ => fun R => ?_
  cases v.2.isSome
  · rfl
  · exact ((hasTrees_whir _ _ _ _).then fun _ => hasTrees_ret _) R

end LeanVM.Hiding
