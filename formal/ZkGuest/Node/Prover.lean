module

public import ZkGuest.Node.Game
public import ZkGuest.Node.Output
public import ZkGuest.Node.Trace
public import ZkLeanVM.Extract.Observe

@[expose] public section

/-!
# One pass over a Node prover

`trials` pairs a submission and its recorded calls with the terminal
verdict. `produceOneLevel` only needs the submission and the two logs.
It checks the recovered claims locally, including the two Lift proofs.
The public verifier never sees the local log.
-/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain ZkLeanVM.Terminal ZkLeanVM.Extract

abbrev Observation (q : ℕ) := Submission × Observed q
abbrev Trial (q : ℕ) := Observation q × HLog × Bool

/-- The index bounds the number of explicit local calls on every branch.
A prover can still compute with public constants outside this interface. -/
inductive Proposal : ℕ → Type where
  | send {n : ℕ} (b : Submission) : Proposal n
  | ask {n : ℕ} (x : HQuery) (next : x.Answer → Proposal n) : Proposal n
  | poseidon {n : ℕ} (x : PoseidonState) (next : PoseidonState → Proposal n) : Proposal (n + 1)

namespace Proposal

variable {q n : ℕ}

def run : {n : ℕ} → Proposal n → HComp Submission
  | _, .send b => pure b
  | _, .ask x next => .query x fun r => (next r).run
  | _, .poseidon x next => (next (permuteState x)).run

def record : {n : ℕ} → Proposal n → (log : Edges) → Fixed log →
    log.length + n ≤ q → HComp (Observation q)
  | _, .send b, log, real, size => pure (b, ⟨log, real, by omega⟩)
  | _, .ask x next, log, real, size => .query x fun r => (next r).record log real size
  | _, .poseidon x next, log, real, size =>
    let y := permuteState x
    (next y).record ((x, y) :: log) (by
      intro e h
      rcases List.mem_cons.mp h with rfl | h
      · exact permuteState_eq x
      · exact real _ h) (by rw [List.length_cons]; omega)

def observe (p : Proposal q) : HComp (Observation q) :=
  p.record [] (by simp [Chain.Fixed]) (by simp)

theorem erase (p : Proposal n) (log : Edges) (real : Fixed log) (size : log.length + n ≤ q) :
    (p.record log real size >>= fun a => pure a.1) = p.run := by
  induction p generalizing log with
  | send => rfl
  | ask x _ ih =>
    apply congrArg (Free.query x)
    funext r
    exact ih r log real size
  | poseidon x _ ih =>
    rw [record, run]
    exact ih (permuteState x) _ _ _

end Proposal

-- Unfolding setup here would evaluate the entire program commitment.
attribute [local irreducible] setup

structure TracedProver (Q q : ℕ) where
  propose : List F → Proposal q
  root : ∀ r E₀ b E₁, HRuns (propose r).run E₀ b E₁ → b.1.fixed.root = r
  budget : (setup vectorConfig 23 >>= fun d => (propose (encode240 d)).run).QueryCostAtMost hashCost Q

variable {Q q : ℕ} (A : TracedProver Q q)

def TracedProver.submit : HComp (Observation q) :=
  setup vectorConfig 23 >>= fun d => (A.propose (encode240 d)).observe

def TracedProver.forget : Prover vectorConfig 23 Q :=
  ⟨fun r => (A.propose r).run, A.root, A.budget⟩

theorem TracedProver.erase :
    (A.submit >>= fun a => pure a.1) =
      (setup vectorConfig 23 >>= fun d => A.forget.propose (encode240 d)) := by
  rw [submit, bind_assoc]
  apply congrArg (Bind.bind _)
  funext d
  exact Proposal.erase (q := q) (A.propose (encode240 d)) [] (by simp [Chain.Fixed]) (by simp)

theorem TracedProver.submit_cost : A.submit.QueryCostAtMost hashCost Q := by
  have h := A.forget.budget
  rw [← A.erase] at h
  suffices ∀ {n : ℕ} (p : HComp (Observation q)),
      (p >>= fun a => pure a.1).QueryCostAtMost hashCost n →
      p.QueryCostAtMost hashCost n from this _ h
  intro n p cost
  induction p generalizing n with
  | pure => trivial
  | query x _ ih => exact ⟨cost.1, fun r => ih r (cost.2 r)⟩

def outcome (o : Trial q) : Outcome := (o.1.1, o.2)

def trials : Coins (Trial q) :=
  hrun (kexperiment A.submit (fun a => tVerify nodeTable vectorProfile 17 a.1))

/-- The terminal verdict is never sampled in this experiment. -/
def localTrials : Coins (Observation q × HLog) :=
  hrun (withHashes A.submit Prod.mk)

theorem public_marginal (P : Outcome → Prop) :
    Pr (trials A) (fun o => P (outcome o)) = Pr (experiment vectorProfile A.forget) P := by
  unfold trials outcome
  rw [public_experiment A.submit Prod.fst (tVerify nodeTable vectorProfile 17) P,
    A.erase]
  rfl

def attach (a : Observation q) (log : HLog) : Submission × Option OneLevel :=
  (a.1, (extractOneLevel a.1.1 log a.2.edges).filter (fun w => checkClaims a.1.1 w.parent))

theorem attach_iff {a : Observation q} {log : HLog} {w : OneLevel} :
    (attach a log).2 = some w ↔
      extractOneLevel a.1.1 log a.2.edges = some w ∧ w.Sound a.1.1 := by
  simp only [attach, Option.filter_eq_some_iff]
  rw [checkClaims_iff, OneLevel.Sound]
  exact and_congr_right fun found => (and_iff_right (extractOneLevel_valid found).1).symm

def produceOneLevel : HComp (Submission × Option OneLevel) :=
  withHashes A.submit attach

/-- Every return is sound for that submission and comes from the recorded run.
No terminal acceptance, capacity premise or oracle probability bound is needed. -/
theorem produceOneLevel_sound {E E' : HLog} {b : Submission} {w : OneLevel}
    (run : HRuns (produceOneLevel A) E (b, some w) E') :
    w.Sound b.1 ∧ ∃ localLog hashes,
      HRuns ((A.submit.interp hrecord).run []) E ((b, localLog), hashes) E' ∧
      w.FromLogs b.1 hashes localLog.edges := by
  rw [produceOneLevel, withHashes, hruns_bind] at run
  obtain ⟨⟨⟨b', localLog⟩, hashes⟩, E₁, log, ret⟩ := run
  obtain ⟨eq, rfl⟩ := (hruns_pure _ _ _ _).mp ret
  obtain ⟨rfl, hit⟩ := Prod.mk.inj eq
  obtain ⟨found, sound⟩ := (attach_iff (a := (b, localLog)) (log := hashes)).mp hit.symm
  exact ⟨sound, localLog, hashes, log, extractOneLevel_source found⟩

/-- Keeping only the submission recovers the same hash and coin query tree,
with the same return value on every branch. -/
theorem produceOneLevel_straight_line :
    (produceOneLevel A >>= fun v => pure v.1) =
      (setup vectorConfig 23 >>= fun d => A.forget.propose (encode240 d)) := by
  have erase (p : HComp (Observation q)) :
      (withHashes p attach >>= fun v => pure v.1) = (p >>= fun a => pure a.1) := by
    rw [withHashes, bind_assoc]
    generalize ([] : HLog) = log
    induction p generalizing log with
    | pure => rfl
    | query x _ ih =>
      apply congrArg (Free.query x)
      funext r
      exact ih r (hlogAdd x r log)
  rw [produceOneLevel, erase, A.erase]

theorem produceOneLevel_cost : (produceOneLevel A).QueryCostAtMost hashCost Q :=
  withHashes_cost A.submit attach A.submit_cost

theorem produceOneLevel_marginal (P : Submission × Option OneLevel → Prop) :
    Pr (trials A) (fun o => P (attach o.1 o.2.1)) = Pr (hrun (produceOneLevel A)) P :=
  withHashes_marginal A.submit _ attach P

end ZkGuest.Node
