module

public import Guest.Node.Game
public import LeanVM.Chain.Permutation
public import LeanVM.Terminal.Observe

@[expose] public section

/-!
# A Node prover that records its calls to fixed Poseidon

A `TracedProver` makes each explicit Poseidon call through `Proposal.poseidon`
and so leaves a log of input-output edges, newest first. `trials` pairs the
submission and that log with the terminal verdict. The public verifier never
sees the log, and erasing it leaves the public experiment unchanged
(`public_marginal`).
-/

namespace Guest.Node

open LeanVMStatement LeanVMStatement.Rpm LeanVM LeanVM.Chain LeanVM.Terminal

/-- Calls identified by their input-output edges, newest first. Repeats are allowed. -/
structure Observed (q : ℕ) where
  edges : Edges
  fixed : Fixed edges
  bound : edges.length ≤ q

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

/-- A terminal prover for the chain `C` that records its calls to fixed Poseidon. -/
structure TracedProver (C : Programs BClaim) (Q q : ℕ) where
  propose : List F → Proposal q
  root : ∀ r E₀ b E₁, HRuns (propose r).run E₀ b E₁ → b.1.fixed.root = r
  budget : (setup C vectorConfig 23 >>= fun d => (propose (encode240 d)).run).QueryCostAtMost hashCost Q

variable {C : Programs BClaim} {Q q : ℕ} (A : TracedProver C Q q)

def TracedProver.submit : HComp (Observation q) :=
  setup C vectorConfig 23 >>= fun d => (A.propose (encode240 d)).observe

def TracedProver.forget : Prover C vectorConfig 23 Q :=
  ⟨fun r => (A.propose r).run, A.root, A.budget⟩

theorem TracedProver.erase :
    (A.submit >>= fun a => pure a.1) =
      (setup C vectorConfig 23 >>= fun d => A.forget.propose (encode240 d)) := by
  rw [submit, bind_assoc]
  apply congrArg (Bind.bind _)
  funext d
  exact Proposal.erase (q := q) (A.propose (encode240 d)) [] (by simp [Chain.Fixed]) (by simp)

def outcome (o : Trial q) : Outcome := (o.1.1, o.2)

def trials : Coins (Trial q) :=
  hrun (kexperiment A.submit (fun a => tVerify nodeTable vectorProfile 17 a.1))

theorem public_marginal (P : Outcome → Prop) :
    Pr (trials A) (fun o => P (outcome o)) = Pr (experiment vectorProfile A.forget) P := by
  unfold trials outcome
  rw [public_experiment A.submit Prod.fst (tVerify nodeTable vectorProfile 17) P,
    A.erase]
  rfl

/-- The calls the prover made to fixed Poseidon, newest first. -/
def recorded (o : Trial q) : Edges := o.1.2.edges

end Guest.Node
