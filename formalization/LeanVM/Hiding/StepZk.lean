module

public import LeanVM.Hiding.StepTrees
public import LeanVM.Hiding.SchedZk
public import LeanVM.Hiding.StepRates

@[expose] public section

/-!
# The masked proof is zero knowledge in the random-permutation model

The prover's coins are those of the algebraic model (`Security.real`): pad cells and the
opening's coins, drawn uniformly, with the salts of its trees. On each line of challenges it
sends the algebraic model's view of its prover on those challenges (`publicOf`, `tapeOf`), in the
verifier's order (`Seg.step`), and commits trees whose opened rows are the view's. The algebraic
simulation then holds on each line of challenges but the exceptional tapes, whose chance the
proof's fresh rates bound (`step_bad`), and the sponge, the salted trees and the leading block
add theirs (`step_zk`).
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

theorem realView_fst (a : Tape s c) (p : Public s c) (w : Prover s) (ω : ProverCoins s c) :
    (realView a p w ω).1 = execution a p w ω.1 := by
  obtain ⟨cells, b, e, o, r, m, blind⟩ := ω
  simp only [realView]
  split <;> rfl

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

/-- The opening's first relation on its multiplier `alpha`, if the argument's claim `cl` is one. -/
def startAt (cl : Option (List SparseStatement × PadClaim)) (alpha : EF) : Relation :=
  match cl with
  | none => ⟨0, [], [], []⟩
  | some (stm, pc) => Whir.startRel stm (some pc) c.numVariables alpha

/-- The opening's first relation, if the argument is accepted. -/
def startOf (p : Public s c) (a : Tape s c) (pre : Piop.View s) : Relation :=
  startAt (c := c) (p.claim a pre) p.alpha

section
variable (s c) (program : Piop.Instance) (shape : program.shape = s) (dims : List F)

/-- The proof on the view `v`, the challenges `sd`. -/
def stepSeg (v : ZeroKnowledge.View s c) (sd : StepDraws) : Seg StepDraws :=
  Seg.step dims v (drawsOf sd.whir) (rhoOf sd.whir)
    (startOf (publicOf (c := c) program shape sd) (tapeOf sd) v.1)

/-- The proof's schedule. -/
def stepPat : List Slot := (stepSeg s c program shape dims silentView silentDraws).pat

/-- The challenges the proof reads from the rates `R`. -/
def readOf (R : List Half) : StepDraws := (stepSeg s c program shape dims silentView silentDraws).val R

/-- The proof's moves on the rates `R`, the view `v` and the trees' rows `rows`. -/
def stepMoves (rows : ℕ → ℕ → List F) (v : ZeroKnowledge.View s c) (R : List Half) : List Move :=
  withRows rows 0 ((stepSeg s c program shape dims v (readOf s c program shape dims R)).mv R)

theorem stepSeg_same (v : ZeroKnowledge.View s c) (sd : StepDraws) :
    Same (stepSeg s c program shape dims v sd) (stepSeg s c program shape dims silentView silentDraws) := by
  unfold stepSeg; exact same_step _ _ _ _ _ _ _ _ _

end

section
variable (program : Piop.Instance) (shape : program.shape = s) (dims : List F)
  (w : StepDraws → Prover s)

/-- The real view on the rates `R`: the view of the prover `w sd`, `sd` the challenges `R` gives. -/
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

/-- One uniform extension element is zero with chance `1 / P^5`. -/
theorem avg_zero : avg (fun x : EF => if x = 0 then (1 : ℚ) else 0) = 1 / (P : ℚ) ^ 5 := by
  unfold avg
  rw [Finset.sum_ite_eq' Finset.univ (0 : EF) fun _ => (1 : ℚ)]
  simp [card_EF]

open Classical in
/-- **The tape is exceptional with chance at most `error s c`**: on the proof's fresh rates, the
pad point and each challenge the tape holds are uniform. -/
theorem step_bad (hsealed : 0 < s.sealed) (hdeg : 1 < s.degree) (hcols : 0 < s.columns)
    (r₀ : Half) :
    Ex (statesC (costS (stepPat s c program shape dims)))
      (fun us => stepBad (c := c) program shape dims (reads (stepPat s c program shape dims) r₀ us))
      ≤ ZeroKnowledge.error s c := by
  have hf : fresh false (stepPat s c program shape dims) ≠ none := by
    obtain ⟨o, ho, -⟩ := fr_step hsealed hdeg hcols dims silentView (drawsOf (c := c) silentDraws.whir)
      (rhoOf silentDraws.whir) (startOf (publicOf (c := c) program shape silentDraws)
        (tapeOf silentDraws) silentView.1) false
    unfold stepPat stepSeg
    rw [ho]
    simp
  rw [ex_reads hf]
  let t := stepSeg s c program shape dims silentView silentDraws
  have point (h : EF → ℚ) (k : Fin (s.layers + 2)) :
      t.mean (fun sd => h ((tapeOf (s := s) (c := c) sd).2 (.inl k))) = avg h := by
    simp only [t, stepSeg, tapeOf]
    rw [Seg.mean_step_arg (g := fun a => h (if k.val = 0 then a.top
      else if k.val ≤ s.layers then (a.layers.getD (k.val - 1) (0, 0, [], 0, 0)).2.2.2.1
      else a.last))]
    split
    · exact Seg.mean_argument_top _ h
    · split
      · exact Seg.mean_argument_layer _ (by omega) h
      · exact Seg.mean_argument_last _ h
  have ood (h : EF → ℚ) (i : Switch c) (j : Fin (oodCount c i)) :
      t.mean (fun sd => h ((tapeOf (s := s) (c := c) sd).2 (.inr ⟨i, j⟩))) = avg h := by
    simp only [t, stepSeg, tapeOf]
    rw [Seg.mean_step_whir (g := fun w => h ((w.switches.getD i.val ([], [], 0, 0, [])).1.getD j.val 0)),
      Seg.mean_whir_switch (g := fun x => h (x.1.getD j.val 0)),
      Seg.mean_switch_rhos (g := fun l => h (l.getD j.val 0))]
    exact avgList_getD 0 _ _ j.isLt h
  have pad : t.mean (fun sd => if Pad.Good (tapeOf (s := s) (c := c) sd).1 then (0 : ℚ) else 1) ≤
      Pad.error := by
    simp only [t, stepSeg, tapeOf]
    refine le_of_eq_of_le ((Seg.mean_step_zeta _ _ _ _ _ fun l =>
      if Pad.Good (l.getD 0 0, l.getD 1 0, l.getD 2 0) then (0 : ℚ) else 1).trans ?_) Pad.bad_le
    rw [show zkPadVars = 0 + 1 + 1 + 1 from rfl, avgList_cons, avg_prod]
    refine congrArg avg (funext fun x => ?_)
    rw [avgList_cons, avg_prod]
    refine congrArg avg (funext fun y => ?_)
    rw [avgList_cons]
    refine congrArg avg (funext fun z => ?_)
    rw [avgList_zero]
    rfl
  show t.mean (fun sd => if ZeroKnowledge.Good (tapeOf (s := s) (c := c) sd) then 0 else 1) ≤ _
  refine (Seg.mean_mono t (h' := fun sd =>
    (if Pad.Good (tapeOf (s := s) (c := c) sd).1 then (0 : ℚ) else 1) +
      ∑ i, if (tapeOf (s := s) (c := c) sd).2 i = 0 then (1 : ℚ) else 0) fun sd => ?_).trans ?_
  · have hs : ∀ i, (0 : ℚ) ≤ if (tapeOf (s := s) (c := c) sd).2 i = 0 then 1 else 0 :=
      fun i => by split <;> norm_num
    by_cases hp : Pad.Good (tapeOf (s := s) (c := c) sd).1
    · by_cases hz : ∀ i, (tapeOf (s := s) (c := c) sd).2 i ≠ 0
      · simp only [ZeroKnowledge.Good, hp, hz, ne_eq, not_false_eq_true, implies_true, and_self,
          ↓reduceIte, zero_add]
        simp
      · push Not at hz
        obtain ⟨i, hi⟩ := hz
        simp only [ZeroKnowledge.Good, hp, true_and, ↓reduceIte, zero_add]
        have hn : ¬ ∀ j, (tapeOf (s := s) (c := c) sd).2 j ≠ 0 := fun h => h i hi
        simp only [hn, ↓reduceIte]
        simpa [hi] using Finset.single_le_sum (f := fun j =>
          if (tapeOf (s := s) (c := c) sd).2 j = 0 then (1 : ℚ) else 0) (fun j _ => hs j)
          (Finset.mem_univ i)
    · simp only [ZeroKnowledge.Good, hp, false_and, ↓reduceIte]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hs i)
  rw [Seg.mean_add, Seg.mean_sum]
  have hi : ∀ i : Index s c,
      t.mean (fun sd => if (tapeOf (s := s) (c := c) sd).2 i = 0 then (1 : ℚ) else 0) =
        1 / (P : ℚ) ^ 5 := by
    rintro (k | ⟨i, j⟩)
    · exact (point (fun x => if x = 0 then 1 else 0) k).trans avg_zero
    · exact (ood (fun x => if x = 0 then 1 else 0) i j).trans avg_zero
  simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZeroKnowledge.error]
  refine add_le_add pad (le_of_eq ?_)
  simp only [Index, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  push_cast
  ring

theorem step_view (height : 0 < s.height) (folds : ∀ i : Round c, 0 < (c.oracle i.val).fold)
    (fits : Opening.Fits c)
    (ok : ∀ R, let sd := readOf s c program shape dims R
      ZeroKnowledge.Good (tapeOf (s := s) (c := c) sd) → Valid (tapeOf sd) (publicOf (c := c) program shape sd) (w sd))
    (R : List Half) (g : ZeroKnowledge.View s c → ℚ) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ 1) :
    |Ex (uniformC (ProverCoins s c)) (fun ω => g (stepView program shape dims w ω R))
      - Ex (uniformC (ZeroKnowledge.Coins s c)) (fun ωs => g (stepSimView program shape dims ωs R))|
      ≤ stepBad (c := c) program shape dims R := by
  rw [ex_uniformC, ex_uniformC]
  simp only [stepView, stepSimView, avg_realView, stepBad]
  split
  · next h =>
    rw [ZeroKnowledge.simulate _ _ _ height folds fits h (ok R h), ZeroKnowledge.simulation, sub_self, abs_zero]
  · have h1 := avg_unit (A := ProverCoins s c) fun ω => hg (realView (tapeOf (readOf s c program shape dims R))
      (publicOf program shape (readOf s c program shape dims R)) (w (readOf s c program shape dims R)) ω)
    rw [avg_realView] at h1
    have h2 := avg_unit (A := ZeroKnowledge.Coins s c) fun ωs => hg (ZeroKnowledge.simulator
      (tapeOf (readOf s c program shape dims R)) (publicOf program shape (readOf s c program shape dims R)) ωs)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

variable (rowsReal : ProverCoins s c → StepDraws → ℕ → ℕ → List F)

/-- The prover's moves on the rates `R`: its view, with the rows it commits. -/
def stepReal (ω : ProverCoins s c) (R : List Half) : List Move :=
  stepMoves s c program shape dims (rowsReal ω (readOf s c program shape dims R))
    (stepView program shape dims w ω R) R

/-- The moves a view determines on the rates `R`, with the rows it opens (`viewRows`). -/
def stepWire (R : List Half) (v : ZeroKnowledge.View s c) : List Move :=
  stepMoves s c program shape dims (viewRows v (readOf s c program shape dims R)) v R

theorem trees_stepMoves (v : ZeroKnowledge.View s c) (R : List Half) :
    trees ((stepSeg s c program shape dims v (readOf s c program shape dims R)).mv R) =
      stepTrees c v.2.isSome := by
  unfold stepSeg; exact hasTrees_step _ _ _ _ _ R

theorem shapes_le {f : Shape → ℕ} (ok : Bool) :
    ((stepTrees c ok).map f).sum ≤ ((stepTrees c true).map f).sum := by
  cases ok <;> simp [stepTrees]

theorem salts_stepMoves (rows : ℕ → ℕ → List F) (v : ZeroKnowledge.View s c) (R : List Half) :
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

/-- The prover with the coins `ω`, on the proof's schedule. -/
def stepProver (ω : ProverCoins s c) : Tr :=
  build (stepPat s c program shape dims) (stepReal program shape dims w rowsReal ω)

/-- The simulator on rates, from the rate `r₀`: the simulated view's moves on uniform states. -/
noncomputable def stepSim (r₀ : Half) : Comp (List Event × List Step) :=
  schedSim (uniformC (ZeroKnowledge.Coins s c)) (saltsOf (stepTrees c true))
    (stepPat s c program shape dims) r₀ (stepSimView program shape dims)
    (stepWire program shape dims) (costS (stepPat s c program shape dims))

/-- The error of `step_zk` but for the leading block: the sponge's, `NE` bounding the table and
`N` the table with the distinguisher's calls; the salted trees', `M` bounding their leaves'
blocks; and the algebraic simulation's. -/
noncomputable def stepError (M QD NE N : ℕ) : ℚ :=
  let L := costS (stepPat s c program shape dims)
  let Qp := costOfShapes (stepTrees c true)
  L * (2 * NE + L) / (P : ℚ) ^ 8 + (L * ((NE + L) / stateCount) + (Qp + QD) * (L / ((stateCount : ℚ) - N)))
    + (leavesOfShapes (stepTrees c true) * shownBound ((1 / (P : ℚ)) ^ 4) M (Qp + QD) N
      + ZeroKnowledge.error s c)

theorem stepProver_moves (hcausal : ∀ ω, Causal (stepPat s c program shape dims)
      (stepReal program shape dims w rowsReal ω)) {M : ℕ} (hfit : ShapesFit M (stepTrees c true))
    (ω : ProverCoins s c) (R : List Half) (hR : R.length = draws (stepPat s c program shape dims)) :
    Fits M (flat (stepProver program shape dims w rowsReal ω) R) ∧
      costL (flat (stepProver program shape dims w rowsReal ω) R) ≤ costOfShapes (stepTrees c true) ∧
      leavesOf (flat (stepProver program shape dims w rowsReal ω) R) ≤
        leavesOfShapes (stepTrees c true) := by
  rw [stepProver, (build_spec _ _ (hcausal ω)).2 R hR, stepReal, stepMoves]
  refine ⟨fits_withRows _ _ _ (by rw [trees_stepMoves]; exact shapesFit_step hfit _), ?_, ?_⟩
  · rw [costL_withRows, trees_stepMoves]; exact shapes_le _
  · rw [leavesOf_withRows, trees_stepMoves]; exact shapes_le _

/-- **The masked proof is zero knowledge**: from the capacity `a₀` and the table `E₀`, the proof
followed by any distinguisher `D` that calls the permutation at most `QD` times is as likely to
satisfy `f` as the simulator's, which sees only the public data, followed by uniform capacities,
the sponge's edges built from them, and `D` answered from those edges first. The prover is any
complete one (`ok`) whose moves are fixed by the challenges before them (`hcausal`) and whose
trees open the view's rows (`hrows`, `viewRows`). The error is `stepError` and the chance that the table at the
end of the prover's run holds an input of the sponge's leading block. -/
theorem step_zk {β : Type} (D : List Event → Comp β) {f : β → ℚ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1)
    {M QD NE N : ℕ} (hD : ∀ τ, Free.QueryCostAtMost permutationCallCost (D τ) QD)
    (a₀ r₀ : Half) (E₀ : Edges) (hE₀ : Inj E₀)
    (height : 0 < s.height) (folds : ∀ i : Round c, 0 < (c.oracle i.val).fold)
    (fits : Opening.Fits c)
    (ok : ∀ R, let sd := readOf s c program shape dims R
      ZeroKnowledge.Good (tapeOf (s := s) (c := c) sd) → Valid (tapeOf sd) (publicOf (c := c) program shape sd) (w sd))
    (hcausal : ∀ ω, Causal (stepPat s c program shape dims) (stepReal program shape dims w rowsReal ω))
    (hrows : ∀ ω R, R.length = draws (stepPat s c program shape dims) → ∀ t j,
      (t, j) ∈ reveals ((stepSeg s c program shape dims (stepView program shape dims w ω R)
        (readOf s c program shape dims R)).mv R) →
      rowsReal ω (readOf s c program shape dims R) t j =
        viewRows (stepView program shape dims w ω R) (readOf s c program shape dims R) t j)
    (hfit : ShapesFit M (stepTrees c true))
    (hsealed : 0 < s.sealed) (hdeg : 1 < s.degree) (hcols : 0 < s.columns)
    (hNE : E₀.length + costOfShapes (stepTrees c true) ≤ NE) (hN : NE + QD ≤ N)
    (hNL : N + costS (stepPat s c program shape dims) < stateCount)
    (hM : N + (M + 1) < stateCount) :
    |Ex (uniformC (ProverCoins s c)) (fun ω => Ex (saltsOf (stepTrees c true)) fun σss =>
        Ex (((realRun (schedTalk r₀ (stepProver program shape dims w rowsReal) ω σss) a₀ [] >>= D).interp
          lazyPermutation).run E₀) (fun p => f p.1))
      - Ex (((stepSim (c := c) program shape dims r₀ >>= fun p =>
          liftC (statesC p.2.length) >>= fun us =>
          withEdges (stepEdges a₀ p.2 us).2 (D p.1)).interp lazyPermutation).run E₀) (fun p => f p.1)|
      ≤ Ex (uniformC (ProverCoins s c)) (fun ω => Ex (saltsOf (stepTrees c true)) fun σss =>
          Ex (((skelRun (schedTalk r₀ (stepProver program shape dims w rowsReal) ω σss) []).interp
            lazyPermutation).run E₀) (fun p => ind (BlockHit a₀ p.1.2 [] p.2)))
        + stepError (s := s) (c := c) program shape dims M QD NE N := by
  have hb := fun ω => build_spec _ _ (hcausal ω)
  refine (sched_zk (uniformC (ProverCoins s c)) (uniformC (ZeroKnowledge.Coins s c))
    (saltsOf (stepTrees c true)) (stepPat s c program shape dims) r₀
    (stepProver program shape dims w rowsReal) (stepView program shape dims w)
    (stepSimView program shape dims) (stepWire program shape dims) D hf (stepBad (c := c) program shape dims) hD a₀ E₀ hE₀
    (fun ω => (hb ω).1) le_rfl (stepProver_moves program shape dims w rowsReal hcausal hfit)
    (fun ω R hR => ?_) (fun ω R hR => ?_)
    (fun ωs R _ => salts_stepMoves _ _ _ _ _ _) (fun R _ g hg => step_view _ _ _ _ height folds fits ok R g hg)
    (step_bad program shape dims hsealed hdeg hcols r₀) hNE hN hNL hM).trans (le_of_eq ?_)
  · rw [stepProver, (hb ω).2 R hR, stepReal, stepWire, stepMoves, stepMoves]
    exact agree_withRows _ _ _ _ (hrows ω R hR)
  · rw [stepProver, (hb ω).2 R hR]; exact salts_stepMoves _ _ _ _ _ _
  · simp only [stepError]
    ring

/-- **Zero knowledge from a uniform starting capacity**: averaged over a starting capacity drawn
independently of the table, as a fresh answer of the permutation is, the proof and the
simulator differ by at most `NE / P^8` beyond `stepError`. -/
theorem step_zk_fresh {β : Type} (D : List Event → Comp β) {f : β → ℚ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1)
    {M QD NE N : ℕ} (hD : ∀ τ, Free.QueryCostAtMost permutationCallCost (D τ) QD)
    (r₀ : Half) (E₀ : Edges) (hE₀ : Inj E₀)
    (height : 0 < s.height) (folds : ∀ i : Round c, 0 < (c.oracle i.val).fold)
    (fits : Opening.Fits c)
    (ok : ∀ R, let sd := readOf s c program shape dims R
      ZeroKnowledge.Good (tapeOf (s := s) (c := c) sd) → Valid (tapeOf sd) (publicOf (c := c) program shape sd) (w sd))
    (hcausal : ∀ ω, Causal (stepPat s c program shape dims) (stepReal program shape dims w rowsReal ω))
    (hrows : ∀ ω R, R.length = draws (stepPat s c program shape dims) → ∀ t j,
      (t, j) ∈ reveals ((stepSeg s c program shape dims (stepView program shape dims w ω R)
        (readOf s c program shape dims R)).mv R) →
      rowsReal ω (readOf s c program shape dims R) t j =
        viewRows (stepView program shape dims w ω R) (readOf s c program shape dims R) t j)
    (hfit : ShapesFit M (stepTrees c true))
    (hsealed : 0 < s.sealed) (hdeg : 1 < s.degree) (hcols : 0 < s.columns)
    (hNE : E₀.length + costOfShapes (stepTrees c true) ≤ NE) (hN : NE + QD ≤ N)
    (hNL : N + costS (stepPat s c program shape dims) < stateCount)
    (hM : N + (M + 1) < stateCount) :
    Ex anyState (fun u =>
      |Ex (uniformC (ProverCoins s c)) (fun ω => Ex (saltsOf (stepTrees c true)) fun σss =>
          Ex (((realRun (schedTalk r₀ (stepProver program shape dims w rowsReal) ω σss) (capS u) []
            >>= D).interp lazyPermutation).run E₀) (fun p => f p.1))
        - Ex (((stepSim (c := c) program shape dims r₀ >>= fun p =>
            liftC (statesC p.2.length) >>= fun us =>
            withEdges (stepEdges (capS u) p.2 us).2 (D p.1)).interp lazyPermutation).run E₀)
            (fun p => f p.1)|)
      ≤ NE / (P : ℚ) ^ 8 + stepError (s := s) (c := c) program shape dims M QD NE N := by
  refine (ex_mono anyState fun u => step_zk program shape dims w rowsReal D hf hD (capS u)
    r₀ E₀ hE₀ height folds fits ok hcausal hrows hfit hsealed hdeg hcols hNE hN hNL hM).trans ?_
  rw [ex_add_const]
  exact add_le_add (ex_blockHit _ _ _ r₀ _ E₀ (fun ω => (build_spec _ _ (hcausal ω)).1) le_rfl
    (fun ω R hR => ⟨(stepProver_moves program shape dims w rowsReal hcausal hfit ω R hR).1,
      (stepProver_moves program shape dims w rowsReal hcausal hfit ω R hR).2.1⟩) hNE) le_rfl

end

end LeanVM.Hiding
