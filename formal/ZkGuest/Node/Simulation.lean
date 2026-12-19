module

public import ZkGuest.Node.Readers
public import ZkGuest.Node.Batch
public import ZkGuest.Node.Prover

@[expose] public section

/-! Run a node prover as a prover for either pair of standalone checks.
All terminal hashes are answered from one persistent random-oracle table.
The hash budget also applies to branches reached only in the ideal game. -/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain ZkLeanVM.Fs
open ZkLeanVM.Terminal ZkLeanVM.Extract ZkGuest.Recursion

variable {α : Type} {Q q n : ℕ}

def Proposal.after (next : α → Proposal n) : HComp α → Proposal n
  | .pure a => next a
  | .query x k => .ask x fun r => after next (k r)

private theorem observe_after (next : α → Proposal n) (p : HComp α) :
    (Proposal.after next p).observe = (p >>= fun a => (next a).observe) := by
  induction p with
  | pure => rfl
  | query x _ ih => exact congrArg (Free.query x) (funext ih)

-- Keep the root setup in the same oracle table as the proposal.
attribute [local irreducible] setup

def TracedProver.tree (A : TracedProver Q q) : Proposal q :=
  Proposal.after (fun d => A.propose (encode240 d)) (setup vectorConfig 23)

def selected (f : Execution → α) (b : Submission) (hashes : HLog) : Option α :=
  (extractParent b.1 hashes).map f

/-- The table caches unique inputs. The extraction log also contains repeated queries.
Changing a permutation answer can reach a branch outside the original hash budget. -/
def Proposal.simulate {m : Type → Type} [Monad m] (f : Execution → α)
    (draw : (n : ℕ) → m (Fin (n + 1))) (call : PoseidonState → m PoseidonState) :
    {n : ℕ} → Proposal n → ℕ → HLog → HLog → m (Option α)
  | _, .send b, _, hashes, _ => pure (selected f b hashes)
  | _, .ask x k, fuel, hashes, table =>
    if hashCost x ≤ fuel then do
      let (r, t) ← (lazyOracle x table).interp draw
      simulate f draw call (k r) (fuel - hashCost x) (hlogAdd x r hashes) t
    else pure none
  | _, .poseidon x k, fuel, hashes, table => do
    let y ← call x
    simulate f draw call (k y) fuel hashes table

def drawCoin (n : ℕ) : Comp (Fin (n + 1)) := Free.ask (Query.coin n)

private theorem coins_free (c : Coins α) :
    (c.interp drawCoin).QueryCostAtMost permutationCallCost 0 := by
  induction c with
  | pure => trivial
  | query _ _ ih => exact ⟨le_rfl, ih⟩

theorem Proposal.simulate_cost (p : Proposal n) (f : Execution → α) (fuel : ℕ) (hashes table : HLog) :
    (p.simulate f drawCoin queryPermutation fuel hashes table).QueryCostAtMost permutationCallCost n := by
  induction p generalizing fuel hashes table with
  | send => trivial
  | @ask n x k ih =>
    rw [simulate]
    split
    · refine qc_mono (Nat.zero_add n).le (qc_bind _ _ (coins_free _) ?_)
      rintro ⟨r, t⟩
      exact ih r _ _ t
    · trivial
  | poseidon x k ih =>
    rw [simulate]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun r => ih r _ _ _⟩

def idealOutputs (A : TracedProver Q q) (f : Execution → α) : Comp (Option α) :=
  A.tree.simulate f drawCoin queryPermutation Q [] []

def recordCall (x : PoseidonState) : StateT Edges Coins PoseidonState := fun es =>
  let y := permuteState x
  pure (y, (x, y) :: es)

def drawLocal (n : ℕ) : StateT Edges Coins (Fin (n + 1)) := StateT.lift (coin n)

private theorem local_coins (c : Coins α) (es : Edges) :
    (c.interp drawLocal).run es = (c >>= fun a => pure (a, es)) := by
  induction c with
  | pure => rfl
  | query n _ ih => exact congrArg (Free.query n) (funext ih)

def projected (f : Execution → α) (o : Observation q × HLog) : Option α × Edges :=
  (selected f o.1.1 o.2, o.1.2.edges)

private theorem run_fixed (p : Proposal n) (f : Execution → α) (fuel : ℕ)
    (budget : p.run.QueryCostAtMost hashCost fuel) (hashes table : HLog)
    (es : Edges) (fixed : Fixed es) (bound : es.length + n ≤ q) :
    (p.simulate f drawLocal recordCall fuel hashes table).run es =
      (((((p.record es fixed bound).interp hrecord).run hashes).interp lazyOracle).run table >>=
        fun o => pure (projected f o.1)) := by
  induction p generalizing fuel hashes table es with
  | send => rfl
  | ask x k ih =>
    rw [Proposal.run, Free.QueryCostAtMost] at budget
    rw [Proposal.simulate, ite_eq_left budget.1]
    change (((lazyOracle x table).interp drawLocal).run es >>= _) =
      ((lazyOracle x table >>= _) >>= _)
    rw [local_coins, bind_assoc, bind_assoc]
    apply congrArg (Bind.bind _)
    funext v
    obtain ⟨r, t⟩ := v
    exact ih r _ (budget.2 r) (hlogAdd x r hashes) t es fixed bound
  | poseidon x k ih =>
    rw [Proposal.simulate, Proposal.record]
    exact ih (permuteState x) fuel budget hashes table _ _ _

def fixedOutputs (A : TracedProver Q q) (f : Execution → α) : Coins (Option α × Edges) :=
  (A.tree.simulate f drawLocal recordCall Q [] []).run []

theorem fixed_outputs_eq (A : TracedProver Q q) (f : Execution → α) :
    fixedOutputs A f = (localTrials A >>= fun o => pure (projected f o)) := by
  have obs : A.tree.observe = A.submit := observe_after _ _
  have budget : A.tree.run.QueryCostAtMost hashCost Q := by
    rw [← Proposal.erase (q := q) A.tree [] (by simp [Chain.Fixed]) (by simp)]
    change (A.tree.observe >>= fun a => pure a.1).QueryCostAtMost hashCost Q
    rw [obs, A.erase]
    exact A.budget
  have run := run_fixed (q := q) A.tree f Q budget [] [] [] (by simp [Chain.Fixed]) (by simp)
  change fixedOutputs A f =
    ((((A.tree.observe.interp hrecord).run []).interp lazyOracle).run [] >>=
      fun o => pure (projected f o.1)) at run
  have keep : withHashes A.submit Prod.mk = (A.submit.interp hrecord).run [] := by
    unfold withHashes
    exact bind_pure _
  rw [run, obs, localTrials, keep, hrun, StateT.run', ← bind_pure_comp, bind_assoc]
  simp only [pure_bind]
  rfl

/-- One test with the explicit calls and public checks switched together.
There is no bound on this difference for a public permutation. -/
noncomputable def switchGap (A : TracedProver Q q) (f : Execution → α)
    (test : Option α × Edges → Bool) (ideal : Comp (Option α) → Comp Bool) : ℚ :=
  max 0 (Pr (fixedOutputs A f) (fun v => test v = true) -
    Pr (Rpm.run (ideal (idealOutputs A f))) (· = true))

private theorem switch_bound (A : TracedProver Q q) (f : Execution → α)
    (test : Option α × Edges → Bool) (ideal : Comp (Option α) → Comp Bool) {ε : ℚ}
    (bound : Pr (Rpm.run (ideal (idealOutputs A f))) (· = true) ≤ ε) :
    Pr (localTrials A) (fun o => test (projected f o) = true) ≤ ε + switchGap A f test ideal := by
  have eq : Pr (fixedOutputs A f) (fun v => test v = true) =
      Pr (localTrials A) (fun o => test (projected f o) = true) := by
    rw [fixed_outputs_eq, pr_eq_ex, ex_bind, pr_eq_ex]
    simp only [ex_pure']
  rw [← eq, switchGap]
  exact sub_le_iff_le_add'.mp ((sub_le_sub_left bound _).trans (le_max_right _ _))

def fixedReaderTest (v : Option Requests × Edges) : Bool :=
  readerTest (m := Id) Poseidon.permute (indexEdges v.2.reverse) v.1

noncomputable def readerGap (A : TracedProver Q q) : ℚ :=
  switchGap A requests fixedReaderTest readerExperiment

theorem fixed_reader_bound (A : TracedProver Q q) :
    Pr (localTrials A) (fun o => fixedReaderTest (projected requests o) = true) ≤
      fsBound Reader.error (2 * liftCalls) 2 q + readerGap A :=
  switch_bound A requests fixedReaderTest readerExperiment
    (reader_pair_knowledge _ (A.tree.simulate_cost requests Q [] []))

def fixedBatchTest (v : Option Batches × Edges) : Bool :=
  batchTest (m := Id) Poseidon.permute v.1

noncomputable def batchGap (A : TracedProver Q q) : ℚ :=
  switchGap A reductions fixedBatchTest (· >>= batchTest oraclePermutation)

theorem fixed_batch_bound (A : TracedProver Q q) :
    Pr (localTrials A) (fun o => fixedBatchTest (projected reductions o) = true) ≤
      batchError q + batchGap A :=
  switch_bound A reductions fixedBatchTest (· >>= batchTest oraclePermutation)
    (batch_soundness _ (A.tree.simulate_cost reductions Q [] []))

end ZkGuest.Node
