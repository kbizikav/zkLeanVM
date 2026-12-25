module

public import LeanVM.Hiding.HonestWhir
public import LeanVM.Hiding.StepZk

@[expose] public section

/-!
# The honest prover is zero knowledge

The honest prover computes each message and tree from the challenges read before it
(`Seg.stepH`); its trees hold the rows of the algebraic model's real opening (`stepRows`). It
moves as the view's proof with those rows (`stepH_eq`), so its moves depend only on the
challenges before them (`causal_stepReal`), and each leaf it opens holds the row the view reads
there (`stepRows_view`). `step_zk` then holds of it on completeness alone (`step_zk_honest`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.Whir
  LeanVM.ZeroKnowledge LeanVM.ZeroKnowledge.Opening

set_option synthInstance.maxSize 1024

variable {s : Piop.Shape} {c : WhirConfig}

/-- The challenges read before the opening, the opening's never read. -/
def headOf (zeta : List EF) (gamma : EF) (beta : List EF) (arg : Seg.ArgDraws) : StepDraws :=
  ⟨zeta, gamma, beta, arg, silentDraws.whir⟩

/-- The opening's first relation on its multiplier `alpha`, from the argument's claim `cl`. -/
def startAt (cl : Option (List SparseStatement × PadClaim)) (alpha : EF) : Relation :=
  match cl with
  | none => ⟨0, [], [], []⟩
  | some (stm, pc) => Whir.startRel stm (some pc) c.numVariables alpha

section
variable (program : Piop.Instance) (shape : program.shape = s) (dims : List F) (w : Prover s)

/-- The argument's claim on the challenges `sd`, which reads none of the opening's. -/
def claimOf (cells : Piop.Coins s Pad.Cells) (sd : StepDraws) : Option (List SparseStatement × PadClaim) :=
  (publicOf (c := c) program shape sd).claim (tapeOf sd)
    (execution (tapeOf (c := c) sd) (publicOf (c := c) program shape sd) w cells)

/-- The rows the honest prover's trees hold on the challenges `sd`. -/
def stepRows : ProverCoins s c → StepDraws → ℕ → ℕ → List F
  | (cells, b, e, o, r, m, blind), sd => honestRows (drawsOf sd.whir) (w.table cells) b e o r m blind

/-- **The honest proof**, each message and tree computed from the challenges read before it. -/
def Seg.stepH : ProverCoins s c → Seg StepDraws
  | (cells, b, e, o, r, m, blind) =>
    (send dims.length dims).bind fun _ =>
    (commitH (honestRows (drawsOf (c := c) silentDraws.whir) (w.table cells) b e o r m blind 0)
      (2 ^ (c.oracle 0).fold) (c.oracle 0).logHeight).bind fun _ =>
    (efs zkPadVars).bind fun zeta => (act .dup).bind fun _ => ef.bind fun gamma =>
    (act .dup).bind fun _ => (efs 4).bind fun beta =>
    (argumentH w.piop (Piop.pads s (tapeOf (s := s) (c := c) (headOf zeta gamma beta silentDraws.arg)).1
      cells)).bind fun arg =>
    let cl := claimOf (c := c) program shape w cells (headOf zeta gamma beta arg)
    guard cl.isSome ((whirH (w.table cells) (startAt (c := c) cl) b e o r m blind).bind fun wd =>
      ret ⟨zeta, gamma, beta, arg, wd⟩)

theorem same_stepH (ω : ProverCoins s c) (v : ZeroKnowledge.View s c) (d : Draws c) (rho : OOD c)
    (start : Relation) : Same (Seg.stepH program shape dims w ω) (Seg.step dims v d rho start) := by
  obtain ⟨cells, b, e, o, r, m, blind⟩ := ω
  unfold Seg.stepH Seg.step
  exact (Same.refl _).bind fun _ => (same_commitH _ _ _).bind fun _ => (Same.refl _).bind fun _ =>
    (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (Same.refl _).bind fun _ => (same_argumentH _ _ _).bind fun _ =>
    same_guard ((same_whirH _ _ _ _ _ _ _ _ _ _ _ _).bind fun _ => Same.refl _)

theorem causal_bind_like {α β : Type} {s t : Seg α} {f g : α → Seg β} (hs : FullLike s t)
    (hf : ∀ a, Causal (f a).pat (f a).mv ∧ Same (f a) (g a))
    (hg : ∀ a, (g a).pat = (g (t.val (List.replicate (draws t.pat) default))).pat) :
    Causal (s.bind f).pat (s.bind f).mv ∧ Same (s.bind f) (t.bind g) := by
  obtain ⟨hfs, hp, hv⟩ := hs
  refine ⟨causal_bind hfs (fun a => ?_) fun a => (hf a).1, Same.bind (s := s) ⟨hp, hv⟩ fun a => (hf a).2⟩
  rw [(hf a).2.1, hg a, hp, hv, ← (hf _).2.1]

/-- **The honest proof's moves are fixed by the challenges before them.** -/
theorem causal_stepH (ω : ProverCoins s c) :
    Causal (Seg.stepH program shape dims w ω).pat (Seg.stepH program shape dims w ω).mv := by
  refine (?_ : _ ∧ Same (Seg.stepH program shape dims w ω) (Seg.step dims (silentView (s := s) (c := c))
    (drawsOf (c := c) silentDraws.whir) 0 ⟨0, [], [], []⟩)).1
  obtain ⟨cells, b, e, o, r, m, blind⟩ := ω
  unfold Seg.stepH Seg.step
  refine causal_bind_like ⟨full_send _ _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine causal_bind_like ⟨full_commitH _ _ _, same_commitH _ _ _⟩ (fun _ => ?_) fun _ => rfl
  refine causal_bind_like ⟨full_efs _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine causal_bind_like ⟨full_act _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine causal_bind_like ⟨full_ef, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine causal_bind_like ⟨full_act _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine causal_bind_like ⟨full_efs _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine causal_bind_like ⟨full_argumentH _ _, same_argumentH _ _ _⟩ (fun _ => ?_) fun _ => rfl
  exact ⟨causal_guard ((full_whirH _ _ _ _ _ _ _ _).bind' (fun _ => rfl) fun _ => full_ret _) _,
    same_guard ((same_whirH _ _ _ _ _ _ _ _ _ _ _ _).bind fun _ => Same.refl _)⟩

theorem realView_fst (a : Tape s c) (p : Public s c) (ω : ProverCoins s c) :
    (realView a p w ω).1 = execution a p w ω.1 := by
  obtain ⟨cells, b, e, o, r, m, blind⟩ := ω
  simp only [realView]
  split <;> rfl

/-- **The honest proof moves as the view's proof**, its trees holding `stepRows`. -/
theorem stepH_eq (ω : ProverCoins s c) (R : List Half) :
    (Seg.stepH program shape dims w ω).mv R = stepReal program shape dims w (stepRows w) ω R := by
  have hsd : readOf s c program shape dims R =
      (stepSeg s c program shape dims (stepView program shape dims w ω R) (readOf s c program shape dims R)).val R := by
    rw [(stepSeg_same _ _ _ _ _ _ _).2]; rfl
  obtain ⟨cells, b, e, o, r, m, blind⟩ := ω
  unfold stepReal stepMoves
  unfold stepView at hsd ⊢
  generalize readOf s c program shape dims R = sd at hsd ⊢
  unfold stepSeg Seg.step at hsd
  unfold stepSeg Seg.step Seg.stepH stepRows
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_send _ _) rfl ?_
  rw [Seg.val_bind] at hsd
  generalize List.drop _ R = R at hsd ⊢
  refine Seg.mv_bind_rows (same_commitH _ _ _) (hasTrees_commit _ _)
    (commitH_eq _ _ (honestRows_agree _ _ _ _ _ _ _ (by omega) fun j hj => absurd hj (by omega)) _) ?_
  rw [Seg.val_bind] at hsd
  generalize List.drop _ R = R at hsd ⊢
  simp only [List.length_singleton, Nat.zero_add]
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_efs _) rfl ?_
  rw [Seg.val_bind] at hsd
  generalize (Seg.efs _).val _ = zeta at hsd ⊢
  generalize List.drop _ R = R at hsd ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_act (x := .dup) id) rfl ?_
  rw [Seg.val_bind] at hsd
  generalize List.drop _ R = R at hsd ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) hasTrees_ef rfl ?_
  rw [Seg.val_bind] at hsd
  generalize Seg.ef.val _ = gamma at hsd ⊢
  generalize List.drop _ R = R at hsd ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_act (x := .dup) id) rfl ?_
  rw [Seg.val_bind] at hsd
  generalize List.drop _ R = R at hsd ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_efs _) rfl ?_
  rw [Seg.val_bind] at hsd
  generalize (Seg.efs _).val _ = beta at hsd ⊢
  generalize List.drop _ R = R at hsd ⊢
  have hz : sd.zeta = zeta := by conv_lhs => rw [hsd]
                                 rfl
  have hg : sd.gamma = gamma := by conv_lhs => rw [hsd]
                                   rfl
  have hb : sd.beta = beta := by conv_lhs => rw [hsd]
                                 rfl
  subst hz hg hb
  refine Seg.mv_bind_rows_skip (same_argumentH _ _ _) (hasTrees_argument _) ?_ ?_
  · have ha : sd.arg = (Seg.argument (s := s) 0).val
        (R.take (draws (Seg.argument (realView (tapeOf sd) (publicOf program shape sd) w
          (cells, b, e, o, r, m, blind)).1).pat)) := by
      rw [← (same_argument (realView (tapeOf sd) (publicOf program shape sd) w
        (cells, b, e, o, r, m, blind)).1 0).2]
      conv_lhs => rw [hsd]
      rfl
    rw [argumentH_eq _ _ sd ha, realView_fst]
    rfl
  rw [Seg.val_bind] at hsd
  generalize (Seg.argument _).val _ = arg at hsd ⊢
  generalize List.drop _ R = R at hsd ⊢
  have ha : sd.arg = arg := by conv_lhs => rw [hsd]
                               rfl
  subst ha
  dsimp only at hsd
  have hcl' : claimOf program shape w cells (headOf sd.zeta sd.gamma sd.beta sd.arg) =
      (publicOf (c := c) program shape sd).claim (tapeOf (c := c) sd)
        (execution (tapeOf (c := c) sd) (publicOf (c := c) program shape sd) w cells) := rfl
  rw [hcl']
  rw [realView_fst] at hsd ⊢
  rcases hcl : (publicOf (c := c) program shape sd).claim (tapeOf (c := c) sd)
      (execution (tapeOf (c := c) sd) (publicOf (c := c) program shape sd) w cells) with _ | ⟨stm, pc⟩
  · have hv : (realView (tapeOf (c := c) sd) (publicOf (c := c) program shape sd) w (cells, b, e, o, r, m, blind)).2 = none := by
      simp only [realView, hcl]
    rw [hv]
    rfl
  · have hv : (realView (tapeOf (c := c) sd) (publicOf (c := c) program shape sd) w (cells, b, e, o, r, m, blind)).2 =
        some (realD (w.table cells) (startAt (c := c) (some (stm, pc))) b e o r m blind sd.whir
          (vecOf sd.whir.finalPoint _)) := by
      simp only [realView, hcl]; rfl
    have hs : startOf (publicOf (c := c) program shape sd) (tapeOf (c := c) sd) (execution (tapeOf (c := c) sd) (publicOf (c := c) program shape sd) w
        (cells, b, e, o, r, m, blind).1) = startAt (c := c) (some (stm, pc)) sd.whir.alpha := by
      simp only [startOf, hcl]; rfl
    rw [hv, hs] at hsd ⊢
    have hW : sd.whir = (whirOf (w.table cells) (startAt (c := c) (some (stm, pc))) b e o r m blind sd.whir).val
        (R.take (draws (whirOf (w.table cells) (startAt (c := c) (some (stm, pc))) b e o r m blind sd.whir).pat)) := by
      conv_lhs => rw [hsd]
      rfl
    exact Seg.mv_bind_rows_ret (same_whirH _ _ _ _ _ _ _ _ _ _ _ _)
      (whirH_eq (w.table cells) (startAt (c := c) (some (stm, pc))) b e o r m blind sd.whir _ hW)

end

end LeanVM.Hiding
