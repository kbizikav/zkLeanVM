module

public import ZkSolidity.WhirAlgebra
public import ZkSolidity.Schedule
import ZkSolidity.TranscriptProof

@[expose] public section

namespace ZkSolidity.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

theorem round_count (cfg : WhirConfig) :
    (encodeSchedule cfg).rounds.length = cfg.nRounds := by
  simp only [encodeSchedule, List.length_map, List.length_range]

theorem loaded_round {cfg : WhirConfig} {i : Nat} (hi : i < cfg.nRounds) :
    ((encodeSchedule cfg).rounds.getD i (encodeSchedule cfg).finalRound).params =
      roundAt cfg i := by
  have within : i < (encodeSchedule cfg).rounds.length := by rwa [round_count]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within, Option.getD_some]
  simp only [encodeSchedule, List.getElem_map, List.getElem_range, encodeRound,
    Abi.Round.params, Nat.log2_two_pow]
  rfl

theorem loaded_final (cfg : WhirConfig) :
    (encodeSchedule cfg).finalRound.params =
      {roundAt cfg cfg.nRounds with ood := 0, foldingPow := 0} := by
  simp only [encodeSchedule, encodeRound, Abi.Round.params, Nat.log2_two_pow]
  rfl

theorem parse_replays (hash : Hash) (p : Round) :
    Replays (parse hash p) (parseCommitment (hashK hash) p.variables p.ood) :=
  readDigest_replays.bind fun _ => (sampleMany_replays _ _).bind fun _ =>
    (readExtension_replays _).bind fun _ => Replays.pure _

theorem indices_replays (hash : Hash) {cfg : WhirConfig} (valid : Schedule cfg)
    {i : Nat} (hi : i ≤ cfg.nRounds) :
    Replays (indices hash (roundAt cfg i))
      (queryIndices (hashK hash) (height cfg i) cfg.rounds[i]!) := by
  obtain ⟨pos, bound⟩ := valid.height_bounds hi
  apply Replays.terminalGuard (decide_eq_true bound)
  apply (grinding_replays _ _).bind
  intro _
  exact Replays.mapM _ fun _ _ => sampleBits_replays hash pos

theorem openThree_replays (hash : Hash) (params : Round) (roots : Roots) (lambda : EF)
    (point : List EF) (rows : List Nat) :
    Replays (openThree hash params roots lambda point rows) (do
      let perTree ← roots.list.mapM fun r =>
        openLeaves (hashK hash) r params.height rows true params.fold point
      pure ((List.range rows.length).map fun q =>
        dotProduct (powers lambda 3) (perTree.map fun folds => folds.getD q 0))) := by
  intro s result t run
  obtain ⟨folds, u, read, eq⟩ := run_bind_iff.mp run
  suffices same : Replays (Merkle.serial hash roots.execution roots.fixed roots.helpers
      params.height rows params.fold point >>= fun (execution, fixed, helpers) =>
        pure ((List.range rows.length).map fun i =>
          mix lambda (execution.getD i 0) (fixed.getD i 0) (helpers.getD i 0))) _ from
    same (run_bind_iff.mpr ⟨folds, u, Merkle.serialize read, eq⟩)
  simp only [Merkle.serial, Three.list, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind,
    List.map_cons, List.map_nil, mix_dot]
  apply (Merkle.openBatch_replays _ _ _ _ _ _ _).bind
  intro _
  apply (Merkle.openBatch_replays _ _ _ _ _ _ _).bind
  intro _
  apply (Merkle.openBatch_replays _ _ _ _ _ _ _).bind
  intro _
  exact Replays.pure _

/-- Reference accumulator in the order of the local variables in `verifyWhirMany`. -/
abbrev TerminalState := List Row × List EF × EF × List EF × Nat × Nat × List F

def terminalState (cfg : WhirConfig) (first : Row) (i : Nat) (s : Progress) : TerminalState :=
  (first :: s.constraints.map Constraints.row, s.last, s.target, s.point, remainingVariables cfg i,
    logDomain cfg i, s.root)

def terminalRound (hash : Hash) (cfg : WhirConfig) (roots : Roots) (lambda : EF) (i : Nat)
    (s : TerminalState) : KM Id (ForInStep TerminalState) := do
  let params := cfg.rounds[i]!
  let (constraints, last, target, challenges, remaining, domain, root) := s
  let factor := cfg.factorAt i
  need (factor ≤ domain)
  let h := domain - factor
  let next ← parseCommitment (hashK hash) remaining params.oodSamples
  let rows ← queryIndices (hashK hash) h params
  let folds ←
    if i = 0 then do
      let perTree ← roots.list.mapM fun r => openLeaves (hashK hash) r h rows true factor last
      pure ((List.range rows.length).map fun q =>
        dotProduct (powers lambda 3) (perTree.map fun folds => folds.getD q 0))
    else openLeaves (hashK hash) root h rows false factor last
  let statements := next.oodsConstraints ++ stirStatements h remaining rows folds
  need (reduction cfg i ≤ domain)
  absorbZeros
  let gamma ← drawEF (hashK hash)
  let (combined, coefficients) := combineWhirConstraints target statements gamma true
  let nextFactor := cfg.factorAt (i+1)
  let (point, claim) ← ZkLeanVM.Terminal.sumcheck (hashK hash) combined nextFactor 2
    cfg.rounds[i+1]!.foldingPowBits
  need (nextFactor ≤ remaining)
  pure (.yield (constraints ++ [(coefficients, statements)], point, claim, challenges ++ point,
    remaining - nextFactor, domain - reduction cfg i, next.root))

private theorem replayBranch {α β γ : Type} {c : Prop} [Decidable c]
    {p r : Action α} {q t : KM Id α} {f : α → Action β} {g : α → KM Id γ}
    {k : β → Action γ} (left : Replays p q) (right : Replays r t)
    (next : ∀ a, Replays (f a >>= k) (g a)) :
    Replays ((if c then p >>= f else r >>= f) >>= k) (if c then q >>= g else t >>= g) := by
  split <;> rw [bind_assoc]
  · exact left.bind next
  · exact right.bind next

theorem advance_replays (hash : Hash) {cfg : WhirConfig} (valid : Schedule cfg) (roots : Roots)
    (lambda : EF) (first : Row) (i : Nat) (hi : i < cfg.nRounds) (s : Progress) :
    Replays (advance hash (encodeSchedule cfg) roots lambda s i >>= fun t =>
        pure (.yield (terminalState cfg first (i+1) t)))
      (terminalRound hash cfg roots lambda i (terminalState cfg first i s)) := by
  have le := Nat.le_of_lt hi
  simp only [advance, loaded_round hi, terminalRound, terminalState]
  rw [bind_assoc]
  apply Replays.terminalGuard (decide_eq_true (Nat.le_of_lt (valid.factor_lt le)))
  apply (parse_replays hash (roundAt cfg i)).bind
  intro next
  rw [bind_assoc]
  apply Replays.sourceGuard
  intro _
  rw [bind_assoc]
  apply (indices_replays hash valid le).bind
  intro rows
  conv =>
    rhs
    arg 2
    rw [← bind_assoc]
  apply replayBranch (openThree_replays hash (roundAt cfg i) roots lambda s.last rows)
    (Merkle.openBatch_replays hash s.root _ rows false _ s.last)
  intro folds
  simp only [bind_assoc, pure_bind]
  apply Replays.terminalGuard (decide_eq_true (valid.reduction_le hi))
  apply duplex_replays.bind
  intro _
  apply (sample_replays hash).bind
  intro gamma
  let c : Constraints := ⟨gamma, next.oodsConstraints, roundAt cfg i, rows, folds⟩
  have work : (roundAt cfg i).foldingPow = cfg.rounds[i+1]!.foldingPowBits :=
    ite_eq_left hi
  have eq : combineWhirConstraints s.target (next.oodsConstraints ++
      stirStatements (logDomain cfg i - cfg.factorAt i) (remainingVariables cfg i) rows folds)
      gamma true = (c.combine s.target, c.row.1) := (combine_eq c s.target).symm
  rw [eq, work]
  apply (Polynomial.sumcheck_replays hash _ _ _ _).bind
  intro result
  apply Replays.terminalGuard (decide_eq_true (valid.next_le hi))
  rw [remainingVariables_succ, domain_succ, List.map_append, List.map_cons, List.map_nil, List.cons_append]
  exact Replays.pure _

def terminalFinalRound (hash : Hash) (cfg : WhirConfig) (s : TerminalState) : KM Id Unit := do
  let (constraints, last, target, challenges, remaining, domain, root) := s
  let factor := cfg.factorAt cfg.nRounds
  need (factor ≤ domain)
  let h := domain - factor
  let coefficients ← readEFs (2 ^ remaining)
  let rows ← queryIndices (hashK hash) h cfg.rounds[cfg.nRounds]!
  let folds ← openLeaves (hashK hash) root h rows false factor last
  need ((List.zip rows folds).all fun (i, value) =>
    evalUnivariate coefficients (domainPoint h i) == value)
  let (point, claim) ← ZkLeanVM.Terminal.sumcheck (hashK hash) target remaining 2 0
  let s ← forIn constraints (challenges ++ point, (0 : EF), 0) (accumulate cfg)
  need (claim == s.2.1 * evalMultilinearByCoeffs coefficients point.reverse)

theorem reduce_replays (hash : Hash) {cfg : WhirConfig} (valid : Schedule cfg)
    (groups : Groups) (initial : Initial) (s : Progress)
    (hood : (values initial.ood).length = cfg.commitmentOodSamples) :
    Replays (reduce hash (encodeSchedule cfg) s >>= finishThree initial groups)
      (terminalFinalRound hash cfg (terminalState cfg (firstRow cfg.commitmentOodSamples groups initial)
        cfg.nRounds s)) := by
  simp only [reduce, loaded_final, terminalFinalRound, terminalState, bind_assoc, pure_bind]
  apply Replays.terminalGuard (decide_eq_true (Nat.le_of_lt (valid.factor_lt (Nat.le_refl _))))
  apply (readExtension_replays _).bind
  intro coefficients
  apply Replays.sourceGuard
  intro _
  apply (indices_replays hash valid (Nat.le_refl _)).bind
  intro rows
  apply (Merkle.openBatch_replays _ _ _ _ _ _ _).bind
  intro folds
  simp only [Polynomial.horner_eq]
  apply (Replays.check _).bind
  intro _
  apply (Polynomial.sumcheck_replays _ _ _ _ _).bind
  intro final
  apply Replays.sourceGuard
  intro _
  apply Replays.sourceGuard
  intro count
  have len : coefficients.length = 2 ^ final.1.reverse.length := by
    rw [List.length_reverse]
    exact beq_iff_eq.mp count
  rw [Polynomial.coefficients_eq _ _ len]
  rw [accumulate_all cfg _ groups initial s.constraints _ (fun w => need
    (final.2 == w * evalMultilinearByCoeffs coefficients final.1.reverse)) hood]
  exact Replays.check _

def terminalRounds (hash : Hash) (cfg : WhirConfig) (roots : Roots) (groups : Groups)
    (initial : Initial) (target : EF) : KM Id Unit := do
  let (first, claim) ← ZkLeanVM.Terminal.sumcheck (hashK hash) target
    (cfg.factorAt 0) 2 cfg.rounds[0]!.foldingPowBits
  let s ← forIn [0:cfg.nRounds]
    (([firstRow cfg.commitmentOodSamples groups initial], first, claim, first,
      cfg.numVariables - cfg.factorAt 0, cfg.numVariables + cfg.logInvRate, []) : TerminalState)
    (terminalRound hash cfg roots initial.lambda)
  terminalFinalRound hash cfg s

theorem rounds_replays (hash : Hash) {cfg : WhirConfig} (valid : Schedule cfg) (roots : Roots)
    (groups : Groups) (initial : Initial)
    (hood : (values initial.ood).length = cfg.commitmentOodSamples) :
    Replays (threeCommitmentRounds hash (encodeSchedule cfg) roots initial.target initial.lambda >>=
        finishThree initial groups)
      (terminalRounds hash cfg roots groups initial initial.target) := by
  simp only [threeCommitmentRounds, round_count, terminalRounds, bind_assoc]
  apply (Polynomial.sumcheck_replays _ _ _ _ _).bind
  intro result
  let row := firstRow cfg.commitmentOodSamples groups initial
  let start : Progress := ⟨[], result.1, result.2, result.1, []⟩
  have h := Replays.foldlM_forIn cfg.nRounds (terminalState cfg row)
    (advance hash (encodeSchedule cfg) roots initial.lambda)
    (terminalRound hash cfg roots initial.lambda) start (advance_replays hash valid roots initial.lambda row)
  have eq : terminalState cfg row 0 start = ([row], result.1, result.2, result.1,
      cfg.numVariables - cfg.factorAt 0, cfg.numVariables + cfg.logInvRate, []) := by
    simp [terminalState, start, remainingVariables_zero, domain_zero]
  rw [eq] at h
  exact Replays.bindAs _ h fun s => reduce_replays hash valid groups initial s hood

end ZkSolidity.Whir
