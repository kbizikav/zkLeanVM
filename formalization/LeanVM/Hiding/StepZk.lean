module

public import LeanVM.Hiding.StepTrees
public import LeanVM.Hiding.SchedZk

@[expose] public section

/-!
# The masked proof is zero knowledge in the random-permutation model

The prover's coins are those of the algebraic model (`Security.real`): pad cells and the
opening's coins, drawn uniformly, with the salts of its trees. On each line of challenges it
sends the algebraic model's view on the coins those challenges are (`publicOf`, `tapeOf`), in the
verifier's order (`Seg.step`), and commits trees whose opened rows are the view's.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge
  LeanVM.ZeroKnowledge.Opening

set_option synthInstance.maxSize 1024

variable {s : Piop.Shape} {c : WhirConfig}

/-- Uniform coins on a finite type. -/
noncomputable def uniformC (α : Type) [Fintype α] [Nonempty α] : Coins α :=
  coin (Fintype.card α - 1) >>= fun i =>
    pure ((Fintype.equivFin α).symm (Fin.cast (Nat.sub_add_cancel Fintype.card_pos) i))

theorem ex_uniformC {α : Type} [Fintype α] [Nonempty α] (f : α → ℚ) :
    Ex (uniformC α) f = avg f := by
  rw [uniformC, ex_bind, ex_coin]
  simp only [ex_pure']
  have hc : ((Fintype.card α - 1 : ℕ) : ℚ) + 1 = Fintype.card α := by
    have := Fintype.card_pos (α := α); push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]; ring
  rw [hc, avg]
  congr 1
  exact Fintype.sum_equiv ((finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans
    (Fintype.equivFin α).symm) _ _ fun _ => rfl

/-- The prover's coins: the pad cells, then the opening's. -/
abbrev ProverCoins (s : Piop.Shape) (c : WhirConfig) :=
  Piop.Coins s Pad.Cells × Initial c × Later c × OOD c × BatchCoins c × MaskRows c × Base.Secret c

/-- The view of the prover `w` on its coins, as `Security.real` draws it. -/
def realView (a : Tape s c) (p : Public s c) (w : Prover s) (ω : ProverCoins s c) :
    ZeroKnowledge.View s c :=
  let (cells, b, e, o, r, m, blind) := ω
  let pre := execution a p w cells
  match p.claim a pre with
  | none => (pre, none)
  | some (stm, pc) =>
    let start := Whir.startRel stm (some pc) c.numVariables p.alpha
    (pre, some (disclose p.draws (oodPoints a) start p.finalPoint
      (Opening.real p.draws (oodPoints a) start
        (honest p.draws (oodPoints a) start (w.table cells)) b e o r m blind)))

theorem avg_realView (a : Tape s c) (p : Public s c) (w : Prover s)
    (g : ZeroKnowledge.View s c → ℚ) : avg (fun ω => g (realView a p w ω)) = real a p w g := by
  rw [avg_prod]
  refine congrArg avg (funext fun cells => ?_)
  simp only [realView]
  split
  · next h =>
    simp only [h]
    simp only [avg_const]
  · next stm pc h =>
    simp only [h, experiment]
    iterate 4
      rw [avg_prod]
      refine congrArg avg (funext fun _ => ?_)
    rw [avg_prod]

/-- A view never sent: it fills the reading of the schedule. -/
def silentView : ZeroKnowledge.View s c :=
  (((0, 0), fun _ => ((0, 0), (0, 0)), 0, (0, 0), (0, 0)), none)

/-- Challenges never read. -/
def silentDraws : StepDraws :=
  ⟨[], 0, [], ⟨0, [], [], 0, 0, [], 0, [], 0⟩, ⟨0, (0, []), [], 0, [], 0, [], []⟩⟩

/-- The opening's first relation, if the argument is accepted. -/
def startOf (p : Public s c) (a : Tape s c) (pre : Piop.View s) : Relation :=
  match p.claim a pre with
  | none => ⟨0, [], [], []⟩
  | some (stm, pc) => Whir.startRel stm (some pc) c.numVariables p.alpha

section
variable (s c) (program : Piop.Instance) (shape : program.shape = s) (dims : List F)

/-- The proof on the view `v`, the challenges `sd`. -/
def stepSeg (v : ZeroKnowledge.View s c) (sd : StepDraws) : Seg StepDraws :=
  Seg.step dims v (drawsOf sd) (rhoOf sd)
    (startOf (publicOf (c := c) program shape sd) (tapeOf sd) v.1)

/-- The proof's schedule. -/
def stepPat : List Slot := (stepSeg s c program shape dims silentView silentDraws).pat

/-- The challenges the proof reads from the rates `R`. -/
def readOf (R : List Half) : StepDraws := (stepSeg s c program shape dims silentView silentDraws).val R

/-- The proof's moves on the rates `R`, the view `v` and the trees' rows `rows`. -/
def stepMoves (rows : ℕ → List (List F)) (v : ZeroKnowledge.View s c) (R : List Half) : List Move :=
  withRows rows 0 ((stepSeg s c program shape dims v (readOf s c program shape dims R)).mv R)

theorem stepSeg_same (v : ZeroKnowledge.View s c) (sd : StepDraws) :
    Same (stepSeg s c program shape dims v sd) (stepSeg s c program shape dims silentView silentDraws) := by
  unfold stepSeg; exact same_step _ _ _ _ _ _ _ _ _

end

section
variable (program : Piop.Instance) (shape : program.shape = s) (dims : List F)
  (w : StepDraws → Prover s)

/-- The real view on the rates `R`. -/
def stepView (ω : ProverCoins s c) (R : List Half) : ZeroKnowledge.View s c :=
  let sd := readOf s c program shape dims R
  realView (tapeOf sd) (publicOf program shape sd) (w sd) ω

/-- The simulated view on the rates `R`. -/
def stepSimView (ωs : ZeroKnowledge.Coins s c) (R : List Half) : ZeroKnowledge.View s c :=
  let sd := readOf s c program shape dims R
  ZeroKnowledge.simulator (tapeOf sd) (publicOf program shape sd) ωs

open Classical in
/-- The rates whose challenges the algebraic simulation misses. -/
noncomputable def stepBad (R : List Half) : ℚ :=
  if ZeroKnowledge.Good (tapeOf (c := c) (s := s) (readOf s c program shape dims R)) then 0 else 1

theorem step_view (height : 0 < s.height) (folds : ∀ i : Round c, 0 < (c.oracle i.val).fold)
    (fits : Opening.Fits c)
    (ok : ∀ sd, ZeroKnowledge.Good (tapeOf (s := s) (c := c) sd) → Valid (tapeOf sd) (publicOf (c := c) program shape sd) (w sd))
    (R : List Half) (g : ZeroKnowledge.View s c → ℚ) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ 1) :
    |Ex (uniformC (ProverCoins s c)) (fun ω => g (stepView program shape dims w ω R))
      - Ex (uniformC (ZeroKnowledge.Coins s c)) (fun ωs => g (stepSimView program shape dims ωs R))|
      ≤ stepBad (c := c) program shape dims R := by
  rw [ex_uniformC, ex_uniformC]
  simp only [stepView, stepSimView, avg_realView, stepBad]
  split
  · next h =>
    rw [ZeroKnowledge.simulate _ _ _ height folds fits h (ok _ h), ZeroKnowledge.simulation, sub_self, abs_zero]
  · have h1 := avg_unit (A := ProverCoins s c) fun ω => hg (realView (tapeOf (readOf s c program shape dims R))
      (publicOf program shape (readOf s c program shape dims R)) (w (readOf s c program shape dims R)) ω)
    rw [avg_realView] at h1
    have h2 := avg_unit (A := ZeroKnowledge.Coins s c) fun ωs => hg (ZeroKnowledge.simulator
      (tapeOf (readOf s c program shape dims R)) (publicOf program shape (readOf s c program shape dims R)) ωs)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

variable (rowsReal : ProverCoins s c → StepDraws → ℕ → List (List F))
  (rowsView : ZeroKnowledge.View s c → StepDraws → ℕ → List (List F))

/-- The prover's moves on the rates `R`: its view, with the rows it commits. -/
def stepReal (ω : ProverCoins s c) (R : List Half) : List Move :=
  stepMoves s c program shape dims (rowsReal ω (readOf s c program shape dims R))
    (stepView program shape dims w ω R) R

/-- The moves a view determines on the rates `R`, the rows it opens put in. -/
def stepWire (R : List Half) (v : ZeroKnowledge.View s c) : List Move :=
  stepMoves s c program shape dims (rowsView v (readOf s c program shape dims R)) v R

theorem trees_stepMoves (v : ZeroKnowledge.View s c) (R : List Half) :
    trees ((stepSeg s c program shape dims v (readOf s c program shape dims R)).mv R) =
      stepTrees c v.2.isSome := by
  unfold stepSeg; exact hasTrees_step _ _ _ _ _ R

theorem shapes_le {f : Shape → ℕ} (ok : Bool) :
    ((stepTrees c ok).map f).sum ≤ ((stepTrees c true).map f).sum := by
  cases ok <;> simp [stepTrees]

theorem salts_stepMoves (rows : ℕ → List (List F)) (v : ZeroKnowledge.View s c) (R : List Half) :
    ∃ T, saltsOf (stepTrees c true) =
      allSalts (stepMoves s c program shape dims rows v R) >>= fun a => T >>= fun b => pure (a ++ b) := by
  rw [stepMoves, allSalts_withRows, trees_stepMoves]
  cases v.2.isSome
  · refine ⟨saltsOf (whirTrees c), ?_⟩
    simp only [stepTrees, Bool.false_eq_true, ite_false, ite_true]
    rw [show ∀ t ts, (t :: ts : List Shape) = [t] ++ ts from fun _ _ => rfl, saltsOf_append]
  · exact ⟨pure [], by simp⟩

theorem shapesFit_step {M : ℕ} (h : ShapesFit M (stepTrees c true)) (ok : Bool) :
    ShapesFit M (stepTrees c ok) := by
  cases ok
  · exact fun t ht => h t (by
      simp only [stepTrees, Bool.false_eq_true, ite_false, List.mem_singleton] at ht; simp [stepTrees, ht])
  · exact h

/-- **The masked proof is zero knowledge**: from the capacity `a₀` and the table `E₀`, the proof
followed by any distinguisher `D` that calls the permutation at most `QD` times is as likely to
satisfy `f` as the simulator's, which sees only the public data, followed by uniform capacities,
the sponge's edges built from them, and `D` answered from those edges first. The prover is any
whose moves are fixed by the challenges before them (`hcausal`) and whose trees open the view's
rows (`hrows`); the error adds to the algebraic simulation's (`hbad`) what the sponge, the
salted trees and the prover's own first block leak. -/
theorem step_zk {β : Type} (D : List Event → Comp β) {f : β → ℚ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1)
    {M QD NE N : ℕ} {ε : ℚ} (hD : ∀ τ, Free.QueryCostAtMost permutationCallCost (D τ) QD)
    (a₀ r₀ : Half) (E₀ : Edges) (hE₀ : Inj E₀)
    (height : 0 < s.height) (folds : ∀ i : Round c, 0 < (c.oracle i.val).fold)
    (fits : Opening.Fits c)
    (ok : ∀ sd, ZeroKnowledge.Good (tapeOf (s := s) (c := c) sd) →
      Valid (tapeOf sd) (publicOf (c := c) program shape sd) (w sd))
    (hcausal : ∀ ω, Causal (stepPat s c program shape dims) (stepReal program shape dims w rowsReal ω))
    (hrows : ∀ ω R, R.length = draws (stepPat s c program shape dims) → ∀ t j,
      (t, j) ∈ reveals ((stepSeg s c program shape dims (stepView program shape dims w ω R)
        (readOf s c program shape dims R)).mv R) →
      (rowsReal ω (readOf s c program shape dims R) t).getD j [] =
        (rowsView (stepView program shape dims w ω R) (readOf s c program shape dims R) t).getD j [])
    (hfit : ShapesFit M (stepTrees c true))
    (hbad : Ex (statesC (costS (stepPat s c program shape dims)))
      (fun us => stepBad (c := c) program shape dims (reads (stepPat s c program shape dims) r₀ us)) ≤ ε)
    (hNE : E₀.length + costOfShapes (stepTrees c true) ≤ NE) (hN : NE + QD ≤ N)
    (hNL : N + costS (stepPat s c program shape dims) < stateCount)
    (hM : N + (M + 1) < stateCount) :
    |Ex (uniformC (ProverCoins s c)) (fun ω => Ex (saltsOf (stepTrees c true)) fun σss =>
        Ex (((realRun (schedTalk r₀ (fun ω => build (stepPat s c program shape dims)
          (stepReal program shape dims w rowsReal ω)) ω σss) a₀ [] >>= D).interp lazyPermutation).run E₀)
          (fun p => f p.1))
      - Ex (((schedSim (uniformC (ZeroKnowledge.Coins s c)) (saltsOf (stepTrees c true))
          (stepPat s c program shape dims) r₀ (stepSimView program shape dims)
          (stepWire program shape dims rowsView) (costS (stepPat s c program shape dims)) >>= fun p =>
          liftC (statesC p.2.length) >>= fun us =>
          withEdges (stepEdges a₀ p.2 us).2 (D p.1)).interp lazyPermutation).run E₀) (fun p => f p.1)|
      ≤ Ex (uniformC (ProverCoins s c)) (fun ω => Ex (saltsOf (stepTrees c true)) fun σss =>
          Ex (((skelRun (schedTalk r₀ (fun ω => build (stepPat s c program shape dims)
            (stepReal program shape dims w rowsReal ω)) ω σss) []).interp lazyPermutation).run E₀)
            (fun p => ind (BlockHit a₀ p.1.2 [] p.2)))
        + costS (stepPat s c program shape dims) *
            (2 * NE + costS (stepPat s c program shape dims)) / (P : ℚ) ^ 8
        + (costS (stepPat s c program shape dims) * ((NE + costS (stepPat s c program shape dims)) /
            stateCount) + (costOfShapes (stepTrees c true) + QD) *
            (costS (stepPat s c program shape dims) / ((stateCount : ℚ) - N)))
        + (leavesOfShapes (stepTrees c true) * shownBound ((1 / (P : ℚ)) ^ 4) M
            (costOfShapes (stepTrees c true) + QD) N + ε) := by
  have hb := fun ω => build_spec _ _ (hcausal ω)
  refine sched_zk _ _ _ _ r₀ _ _ _ _ D hf (stepBad (c := c) program shape dims) hD a₀ E₀ hE₀
    (fun ω => (hb ω).1) le_rfl (fun ω R hR => ?_) (fun ω R hR => ?_) (fun ω R hR => ?_)
    (fun ωs R _ => salts_stepMoves _ _ _ _ _ _) (fun R _ g hg => step_view _ _ _ _ height folds fits ok R g hg)
    hbad hNE hN hNL hM
  · rw [(hb ω).2 R hR, stepReal, stepMoves]
    refine ⟨fits_withRows _ _ _ (by rw [trees_stepMoves]; exact shapesFit_step hfit _), ?_, ?_⟩
    · rw [costL_withRows, trees_stepMoves]; exact shapes_le _
    · rw [leavesOf_withRows, trees_stepMoves]; exact shapes_le _
  · rw [(hb ω).2 R hR, stepReal, stepWire, stepMoves, stepMoves]
    exact agree_withRows _ _ _ _ (hrows ω R hR)
  · rw [(hb ω).2 R hR]; exact salts_stepMoves _ _ _ _ _ _

end

end LeanVM.Hiding
