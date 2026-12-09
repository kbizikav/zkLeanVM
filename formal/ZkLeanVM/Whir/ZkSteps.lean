module

public import ZkLeanVM.Whir.ZkStart
public import ZkLeanVM.Whir.ZkBase
public import ZkLeanVM.Whir.Steps

@[expose] public section

/-!
# The hiding opening's steps

The hiding verifier as its parts: the first challenge and its batch, a code switch with its
batch (`zkSwitchP`), the base case (`zkBaseP`); `verifyZkWhirP_eq`. And what its readings escape
with: the rows of a salted tree (`E_readOpeningsP`), messages one after another (`Eavg_reads`),
the rows of all the mask trees (`E_maskRows`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs

variable {ε : ℚ}

/-! ## The oracles' sizes -/

theorem oracle_vars_zero (cfg : WhirConfig) : (cfg.oracle 0).vars = cfg.numVariables := by
  simp [WhirConfig.oracle]

theorem oracle_vars_succ (cfg : WhirConfig) (i : ℕ) :
    (cfg.oracle (i + 1)).vars = (cfg.oracle i).vars - cfg.factorAt i := by
  simp only [WhirConfig.oracle, List.range_succ, List.map_append, List.foldl_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  omega

/-! ## The rows of a salted tree -/

/-- **A row of a committed word**, as the hiding verifier reads it: a leaf of the right length,
without its salt. -/
def zkRow (w : Word) (lh width : ℕ) (base : Bool) (j : ℕ) : Option (List EF) :=
  (w lh j).bind fun data =>
    if data.length = leafWidth (if base then width else 5 * width) then
      some (if base then (data.take (if base then width else 5 * width)).map EF.ofBase
        else embedEF (data.take (if base then width else 5 * width)))
    else none

/-- **The rows of a committed word**: zero where the word has none. -/
def zkTable (w : Word) (lh width : ℕ) (base : Bool) (j : ℕ) : List EF :=
  (zkRow w lh width base j).getD (List.replicate width 0)

theorem le_leafWidth (x : ℕ) : x ≤ leafWidth x := by
  simp only [leafWidth, zkLeafSalt]
  omega

theorem length_zkTable (w : Word) (lh width : ℕ) (base : Bool) (j : ℕ) :
    (zkTable w lh width base j).length = width := by
  unfold zkTable zkRow
  cases w lh j with
  | none => simp
  | some data =>
    cases base
    · by_cases hl : data.length = leafWidth (5 * width)
      · have := le_leafWidth (5 * width)
        simp [hl, length_embedEF]
        omega
      · simp [hl]
    · by_cases hl : data.length = leafWidth width
      · have := le_leafWidth width
        simp [hl]
        omega
      · simp [hl]

/-- **Rows read**: the word's, all of them. -/
theorem E_readOpeningsP {root : List F} {w : Word} {h : List Ev} (hw : wordOf h root = some w)
    (indices : List ℕ) (lh width : ℕ) (base : Bool) (v : View)
    (K : List (List EF) → List Ev → View → ℚ) :
    E ε (readOpeningsP root indices lh width base) K h v
      = if ∀ j ∈ indices, (zkRow w lh width base j).isSome = true then
          K (indices.map (zkTable w lh width base)) h v else 0 := by
  unfold readOpeningsP
  refine E_mapM _ (fun j => (zkRow w lh width base j).isSome = true) (zkTable w lh width base)
    h v (fun j K => ?_) indices K
  simp only [E_seq, E_openingP, answer, hw, Option.bind_some, E_pure]
  cases hd : w lh j with
  | none => simp [zkRow, hd]
  | some data =>
    cases base
    · by_cases hl : data.length = leafWidth (5 * width) <;> simp [zkRow, zkTable, hd, hl]
    · by_cases hl : data.length = leafWidth width <;> simp [zkRow, zkTable, hd, hl]

/-- **Rows read and folded.** -/
theorem E_readFoldedRowsP {cfg : WhirConfig} {root : List F} {w : Word} {h : List Ev}
    (hw : wordOf h root = some w) (index : ℕ) (positions : List ℕ) (gammas : List EF) (v : View)
    (K : List EF → List Ev → View → ℚ) :
    E ε (readFoldedRowsP cfg root index positions gammas) K h v
      = if ∀ j ∈ positions, (zkRow w (cfg.oracle index).logHeight (2 ^ (cfg.oracle index).fold)
            (index == 0) j).isSome = true then
          K (positions.map fun j => evalMultilinearByEvals
            (zkTable w (cfg.oracle index).logHeight (2 ^ (cfg.oracle index).fold) (index == 0) j)
            gammas) h v else 0 := by
  unfold readFoldedRowsP
  simp only [E_seq, E_readOpeningsP hw, E_pure, List.map_map, Function.comp_def]

/-! ## Messages one after another -/

/-- **Messages read one after another**, in a group: they escape with at most `ε`, if what
follows them does as a group. -/
theorem Eavg_reads (hε0 : 0 ≤ ε) {α : Type} (len : α → ℕ) (hpos : ∀ a, 0 < len a) :
    ∀ (l : List α) {K : List (List EF) → List Ev → View → ℚ} (h : List Ev),
    (∀ vals h', h <+: h' → List.Forall₂ (fun (rv : List EF) a => rv.length = len a) vals l →
      avg (fun r : Rate => K vals h' (View.permuted (List.ofFn r))) ≤ ε) →
    avg (fun r : Rate => E ε (l.mapM fun a => nextEFsP (len a)) K h
      (View.permuted (List.ofFn r))) ≤ ε
  | [], K, h, hK => by
    simp only [List.mapM_nil, E_pure]
    exact hK [] h List.prefix_rfl List.Forall₂.nil
  | a :: l, K, h, hK => by
    refine le_trans (avg_le fun r => le_of_eq ?_) hε0
    rw [List.mapM_cons, E_seq]
    refine E_nextEFsP (hpos a) fun values hl => ?_
    simp only [E_seq, E_pure]
    refine Eavg_reads hε0 len hpos l _ fun vals h' hp hF => ?_
    exact hK _ h' ((List.prefix_append _ _).trans hp)
      (List.Forall₂.cons (by rw [length_embedEF, hl]; omega) hF)

/-! ## Loops -/

/-- A loop that only computes: its fold. -/
theorem forIn_pure_foldl {α β : Type} (f : β → α → β) (g : α → β → VP (ForInStep β))
    (hg : ∀ x s, g x s = pure (ForInStep.yield (f s x))) :
    ∀ (l : List α) (init : β), forIn l init g = pure (l.foldl f init)
  | [], init => by simp
  | x :: l, init => by
    rw [List.forIn_cons, hg, pure_bind, List.foldl_cons]
    exact forIn_pure_foldl f g hg l _

/-- A mask tree: its rows and their width. -/
abbrev MTree : Type := (ℕ → List EF) × ℕ

/-- The trees of the roots, in a history: the rows of the words committed under them. -/
def TreesOf (mld : ℕ) (h : List Ev) (roots : List (List F × ℕ)) (trees : List MTree) : Prop :=
  List.Forall₂ (fun (t : List F × ℕ) (tr : MTree) =>
    ∃ wm, wordOf h t.1 = some wm ∧ tr = (zkTable wm mld t.2 false, t.2)) roots trees

theorem TreesOf.mono {mld : ℕ} {h h' : List Ev} (hp : h <+: h') {roots : List (List F × ℕ)}
    {trees : List MTree} (ht : TreesOf mld h roots trees) : TreesOf mld h' roots trees :=
  List.Forall₂.imp (fun _ _ ⟨wm, hw, e⟩ => ⟨wm, wordOf_mono hp hw, e⟩) ht

theorem TreesOf.length {mld : ℕ} {h : List Ev} {roots : List (List F × ℕ)}
    {trees : List MTree} (ht : TreesOf mld h roots trees) : trees.length = roots.length :=
  (List.Forall₂.length_eq ht).symm

theorem TreesOf.widths {mld : ℕ} {h : List Ev} : ∀ {roots : List (List F × ℕ)}
    {trees : List MTree}, TreesOf mld h roots trees → widths trees = (roots.map (·.2)).sum
  | _, _, .nil => rfl
  | _, _, .cons ⟨_, _, e⟩ ht => by
    have := TreesOf.widths ht
    rw [widths_cons, this, e, List.map_cons, List.sum_cons]

theorem TreesOf.row_length {mld : ℕ} {h : List Ev} {roots : List (List F × ℕ)}
    {trees : List MTree} (ht : TreesOf mld h roots trees) :
    ∀ t ∈ trees, ∀ j, (t.1 j).length = t.2 := by
  induction ht with
  | nil => simp
  | cons hx _ ih =>
    obtain ⟨wm, _, e⟩ := hx
    intro t htm j
    rcases List.mem_cons.mp htm with rfl | htm
    · rw [e]
      exact length_zkTable _ _ _ _ _
    · exact ih t htm j

theorem TreesOf.snoc {mld : ℕ} {h : List Ev} {roots : List (List F × ℕ)} {trees : List MTree}
    (ht : TreesOf mld h roots trees) {root : List F} {wm : Word} (hw : wordOf h root = some wm)
    (width : ℕ) :
    TreesOf mld h (roots ++ [(root, width)]) (trees ++ [(zkTable wm mld width false, width)]) :=
  List.rel_append ht (List.Forall₂.cons ⟨wm, hw, rfl⟩ .nil)

/-- The rows of trees side by side. -/
def stackRow (trees : List MTree) (j : ℕ) : List EF := trees.flatMap (·.1 j)

theorem length_stackRow : ∀ (trees : List MTree), (∀ t ∈ trees, ∀ j, (t.1 j).length = t.2) →
    ∀ j, (stackRow trees j).length = widths trees
  | [], _, _ => rfl
  | t :: trees, h, j => by
    have ih := length_stackRow trees (fun t ht => h t (List.mem_cons_of_mem _ ht)) j
    simp only [stackRow, List.flatMap_cons, List.length_append, widths_cons] at ih ⊢
    rw [ih, h t List.mem_cons_self]

/-- **The rows of all the mask trees**, read tree by tree: nothing, or the rows side by side. -/
theorem E_maskRows {mld : ℕ} {h : List Ev} (positions : List ℕ) (v : View)
    (K : List (List EF) → List Ev → View → ℚ) : ∀ {roots : List (List F × ℕ)}
    {trees : List MTree}, TreesOf mld h roots trees → ∀ acc : ℕ → List EF,
    E ε (forIn roots (positions.map acc) fun x carried => (do
        let rows ← readOpeningsP x.1 positions mld x.2 false
        pure (ForInStep.yield (List.zipWith (· ++ ·) carried rows)) :
          VP (ForInStep (List (List EF))))) K h v = 0
      ∨ E ε (forIn roots (positions.map acc) fun x carried => (do
        let rows ← readOpeningsP x.1 positions mld x.2 false
        pure (ForInStep.yield (List.zipWith (· ++ ·) carried rows)) :
          VP (ForInStep (List (List EF))))) K h v
        = K (positions.map fun j => acc j ++ stackRow trees j) h v
  | _, _, .nil, acc => by
    right
    rw [E_forIn_nil]
    simp [stackRow]
  | _, _, .cons (a := t) ⟨wm, hw, e⟩ ht, acc => by
    rw [E_forIn_cons, E_seq, E_readOpeningsP hw]
    split
    · rw [E_pure]
      simp only [loopK, List.zipWith_map, List.zipWith_self]
      rcases E_maskRows positions v K ht (fun j => acc j ++ zkTable wm mld t.2 false j) with h0 | h1
      · exact Or.inl h0
      · right
        rw [h1, e]
        simp [stackRow, List.append_assoc]
    · exact Or.inl rfl

theorem all_zip_map {α β γ : Type} (f : α → β) (g : α → γ) (c : α × β × γ → Bool) :
    ∀ l : List α, (l.zip ((l.map f).zip (l.map g))).all c = l.all fun j => c (j, f j, g j)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, all_zip_map f g c l]

theorem lastN_append (pre g : List EF) : lastN (pre ++ g) g.length = g := by
  rw [lastN, List.length_append, Nat.add_sub_cancel, List.drop_left]

/-! ## The verifier's parts -/

/-- The verifier's state between code switches: the mask trees' roots and widths, the relation,
the root of the oracle. -/
abbrev ZSt : Type := List (List F × ℕ) × Relation × List F

/-- The answers a code switch joins to the relation: the out-of-domain ones, and the rows
opened. -/
def swAnswers (lh maskSlots slots : ℕ) (rhos oodAnswers : List EF) (indices : List ℕ)
    (rowValues : List EF) : List (EF × EF × ℕ) :=
  (List.zip rhos oodAnswers).map (fun (rho, answer) => (rho, answer, maskSlots))
    ++ (List.zip indices rowValues).map fun (index, value) =>
      (EF.ofBase ((twoAdicGenerator lh).pow index), value, slots)

theorem mem_zip_map_self {α β : Type} (f : α → β) : ∀ {l : List α} {j : α}, j ∈ l →
    (j, f j) ∈ l.zip (l.map f)
  | a :: l, j, h => by
    rw [List.map_cons, List.zip_cons_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_map_self f h)

theorem exists_zip_of_mem {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length)
    {x : α} (hx : x ∈ l) : ∃ y, (x, y) ∈ l.zip l' := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨l'[n]'(h ▸ hn), List.mem_iff_getElem.mpr ⟨n, by simp [← h, hn], by simp⟩⟩

theorem mem_swAnswers_ood {lh M t : ℕ} {rhos answers : List EF} {idx : List ℕ} {vals : List EF}
    {x : EF × EF} (hx : x ∈ rhos.zip answers) :
    (x.1, x.2, M) ∈ swAnswers lh M t rhos answers idx vals :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem mem_swAnswers_query {lh M t : ℕ} {rhos answers : List EF} {idx : List ℕ} (f : ℕ → EF)
    {j : ℕ} (hj : j ∈ idx) :
    (domPt lh j, f j, t) ∈ swAnswers lh M t rhos answers idx (idx.map f) :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(j, f j), mem_zip_map_self f hj, rfl⟩)

theorem slots_swAnswers {lh M t : ℕ} (ht : t ≤ M) {rhos answers : List EF} {idx : List ℕ}
    {vals : List EF} : ∀ x ∈ swAnswers lh M t rhos answers idx vals, x.2.2 ≤ M := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
    exact le_rfl
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
    exact ht

theorem length_swAnswers (lh M t : ℕ) (rhos answers : List EF) (idx : List ℕ) (vals : List EF) :
    (swAnswers lh M t rhos answers idx vals).length
      = min rhos.length answers.length + min idx.length vals.length := by
  simp [swAnswers]

/-- A code switch and the batch after it. -/
def zkSwitchP (cfg : WhirConfig) (round : ℕ) (s : ZSt) : VP (ForInStep ZSt) := do
  let newRoot ← rootP
  let maskRoot ← rootP
  let rhos ← sampleEFsP (cfg.rounds.getD round default).oodSamples
  let oodAnswers ← nextEFsP (cfg.rounds.getD round default).oodSamples
  checkPowGrindingP (cfg.rounds.getD round default).queryPowBits
  requireP (decide ((cfg.oracle round).logHeight ≤ 24))
  let indices ← sampleInRangeP (cfg.oracle round).logHeight (cfg.oracle round).randomness
  let rowValues ← readFoldedRowsP cfg s.2.2 round indices
    (lastN s.2.1.challenges (cfg.oracle round).fold)
  duplexP
  let nu ← sampleEFP
  let sw ← forIn (swAnswers (cfg.oracle round).logHeight
      ((cfg.oracle round).randomness + (cfg.rounds.getD round default).oodSamples)
      (cfg.oracle round).randomness rhos oodAnswers indices rowValues)
    (List.replicate ((cfg.oracle round).randomness + (cfg.rounds.getD round default).oodSamples)
      (0 : EF), ([] : List Term), s.2.1.target, nu)
    fun x st => (pure (ForInStep.yield
      (swStep (cfg.oracle (round + 1)).vars
        ((cfg.oracle round).randomness + (cfg.rounds.getD round default).oodSamples)
        s.2.1.challenges.length nu st x)) : VP (ForInStep (List EF × List Term × EF × EF)))
  let rel ← replayBatchP (swRel s.2.1 sw) (cfg.oracle (round + 1)).fold
    (cfg.rounds.getD (round + 1) default).foldingPowBits
  pure (ForInStep.yield (s.1 ++ [(maskRoot, 1 + (cfg.oracle (round + 1)).fold)], rel, newRoot))

/-- The base case, after its reveals. -/
def zkBaseTailP (cfg : WhirConfig) (s : ZSt) (freshRoot blindRoot : List F) (blindClaim gamma : EF)
    (finalMessage : List EF) (reveals : List (List EF)) : VP (List EF) := do
  checkPowGrindingP (cfg.rounds.getD cfg.nRounds default).queryPowBits
  requireP (decide ((cfg.oracle cfg.nRounds).logHeight ≤ 24))
  let positions ← sampleInRangeP (cfg.oracle cfg.nRounds).logHeight
    (cfg.oracle cfg.nRounds).randomness
  let rowValues ← readFoldedRowsP cfg s.2.2 cfg.nRounds positions
    (lastN s.2.1.challenges (cfg.oracle cfg.nRounds).fold)
  let fresh ← readOpeningsP freshRoot positions (cfg.oracle cfg.nRounds).logHeight 1 false
  forIn (List.zip positions (List.zip rowValues fresh)) PUnit.unit fun x _ => (do
    requireP (evalUnivariate finalMessage
        (EF.ofBase ((twoAdicGenerator (cfg.oracle cfg.nRounds).logHeight).pow x.1))
      == x.2.2.headD 0 + gamma * x.2.1)
    pure (ForInStep.yield PUnit.unit) : VP (ForInStep PUnit))
  duplexP
  let combination ← sampleEFP
  duplexP
  requireP (decide (cfg.maskLogDomain ≤ 24))
  let positions ← sampleInRangeP cfg.maskLogDomain cfg.maskQueries
  let carried ← forIn s.1 (positions.map fun _ => ([] : List EF)) fun x carried => (do
    let rows ← readOpeningsP x.1 positions cfg.maskLogDomain x.2 false
    pure (ForInStep.yield (List.zipWith (· ++ ·) carried rows)) :
      VP (ForInStep (List (List EF))))
  let blinds ← readOpeningsP blindRoot positions cfg.maskLogDomain s.2.1.masks.length false
  forIn (List.zip positions (List.zip carried blinds)) PUnit.unit fun x _ => (do
    requireP (evalUnivariate
        ((List.range ((reveals.map List.length).foldl max 0)).map fun i =>
          dotProduct (powers combination reveals.length) (reveals.map (·.getD i 0)))
        (EF.ofBase ((twoAdicGenerator cfg.maskLogDomain).pow x.1))
      == dotProduct (powers combination reveals.length)
        (List.zipWith (fun blind mask => blind + gamma * mask) x.2.2 x.2.1))
    pure (ForInStep.yield PUnit.unit) : VP (ForInStep PUnit))
  let x ← verifySumcheckP
    ((List.zip reveals s.2.1.masks).foldl
      (fun claim (x : List EF × List EF) => claim - dotProduct x.1 x.2)
      (blindClaim + gamma * s.2.1.target))
    ((cfg.oracle cfg.nRounds).vars - (cfg.oracle cfg.nRounds).fold) 2 0
  requireP (x.2 == evalMultilinearByCoeffs
      (finalMessage.take (2 ^ ((cfg.oracle cfg.nRounds).vars - (cfg.oracle cfg.nRounds).fold)))
      x.1.reverse
    * sum (s.2.1.terms.map fun t => t.evaluate ((s.2.1.challenges ++ x.1).drop t.skip)))
  pure (s.2.1.challenges ++ x.1)

/-- The base case. -/
def zkBaseP (cfg : WhirConfig) (s : ZSt) : VP (List EF) := do
  let freshRoot ← rootP
  let blindRoot ← rootP
  let blindClaim ← nextEFP
  let gamma ← sampleEFP
  let finalMessage ← nextEFsP
    (2 ^ ((cfg.oracle cfg.nRounds).vars - (cfg.oracle cfg.nRounds).fold)
      + (cfg.oracle cfg.nRounds).randomness)
  let reveals ← s.2.1.masks.mapM fun covector => nextEFsP (covector.length + cfg.maskQueries)
  zkBaseTailP cfg s freshRoot blindRoot blindClaim gamma finalMessage reveals

/-! ## Parts of programs -/

theorem Eavg_seq {α β : Type} (p : VP α) (f : α → VP β) (K : β → List Ev → View → ℚ)
    (h : List Ev) :
    avg (fun r : Rate => E ε (p >>= f) K h (View.permuted (List.ofFn r)))
      = Eavg ε p (fun a h v => E ε (f a) K h v) h := by
  simp only [Eavg, E_seq]

theorem E_require_le {β : Type} {c : Bool} {b : ℚ} (hb : 0 ≤ b) {f : Unit → VP β}
    {K : β → List Ev → View → ℚ} {h : List Ev} {v : View}
    (hK : c = true → E ε (f ()) K h v ≤ b) : E ε (requireP c >>= f) K h v ≤ b := by
  rw [E_seq, E_requireP]
  split
  · next hc => exact hK hc
  · exact hb

theorem Eavg_require_le {β : Type} {c : Bool} {b : ℚ} (hb : 0 ≤ b) {f : Unit → VP β}
    {K : β → List Ev → View → ℚ} {h : List Ev}
    (hK : c = true → avg (fun r : Rate => E ε (f ()) K h (View.permuted (List.ofFn r))) ≤ b) :
    avg (fun r : Rate => E ε (requireP c >>= f) K h (View.permuted (List.ofFn r))) ≤ b := by
  cases c
  · refine le_trans (avg_le fun r => ?_) hb
    rw [E_seq, E_requireP]
    simp
  · refine le_trans (le_of_eq (congrArg avg (funext fun r => ?_))) (hK rfl)
    rw [E_seq, E_requireP]
    simp

set_option maxHeartbeats 1600000 in
theorem verifyZkWhirP_eq (cfg : WhirConfig) (root : List F) (statement : List SparseStatement)
    (pads : Option PadClaim) :
    verifyZkWhirP cfg root statement pads = (do
      requireP (decide (cfg.firstFoldingFactor + cfg.maxNumVariablesToSendCoeffs
        ≤ cfg.numVariables))
      requireP (decide (cfg.subsequentFoldingFactor > 0) && cfg.rounds.length == cfg.nRounds + 1)
      requireP (validInitialStatement statement cfg.numVariables)
      requireP (pads.all (·.fits statement cfg.numVariables))
      duplexP
      let alpha ← sampleEFP
      let maskRoot ← rootP
      let rel ← replayBatchP (startRel statement pads cfg.numVariables alpha) (cfg.oracle 0).fold
        (cfg.rounds.getD 0 default).foldingPowBits
      let s ← forIn (List.range' 0 cfg.nRounds)
        (([(maskRoot, (cfg.oracle 0).fold)], rel, root) : ZSt) (zkSwitchP cfg)
      zkBaseP cfg s) := by
  unfold verifyZkWhirP
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  cases pads <;> rfl

end ZkLeanVM.Whir
