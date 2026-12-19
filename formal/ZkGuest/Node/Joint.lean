module

public import ZkGuest.Node.Readers
public import ZkGuest.Node.Batch
public import ZkGuest.Node.Collision

@[expose] public section

/-! All public checks continue on the prover's permutation. The two
decoders use only the log recorded before the checks start. -/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Extract ZkGuest.Recursion

variable {α : Type} {q : ℕ}

structure LocalInput where
  batches : Option Batches
  messages : Option Messages
  proofs : Option Requests

def localTest {m : Type → Type} [Monad m] (π : List F → m (List F))
    (idx : IndexData) (v : LocalInput) : m Bool := do
  if ← batchTest π v.batches then return true
  if ← collisionTest π v.messages then return true
  readerTest π idx v.proofs

theorem localTest_fixed (idx : IndexData) (v : LocalInput) :
    localTest (m := Id) Poseidon.permute idx v =
      (v.batches.any inconsistentReduction || (v.messages.any recordCollision ||
        readerTest (m := Id) Poseidon.permute idx v.proofs)) := by
  unfold localTest
  rw [batchTest_fixed, collisionTest_fixed]
  dsimp only [Bind.bind, Pure.pure]
  cases v.batches.any inconsistentReduction <;> cases v.messages.any recordCollision <;> rfl

def localExperiment (A : Comp α) (choose : α → IndexData → LocalInput) : Comp Bool := do
  let (a, log) ← (A.interp recordQuery).run []
  let idx := index log
  localTest oraclePermutation idx (choose a idx)

private theorem either_check (A : Comp α) (first next : α → Comp Bool) :
    Pr (Rpm.run (A >>= fun a => first a >>= fun r => if r then pure true else next a))
      (· = true) ≤
    Pr (Rpm.run (A >>= first)) (· = true) +
      Pr (Rpm.run (A >>= fun a => first a >>= fun _ => next a)) (· = true) := by
  have outcome (x : Comp Bool) : Pr (Rpm.run x) (· = true) =
      Ex ((x.interp lazyPermutation).run []) (fun a => if a.1 then 1 else 0) := by
    change Pr (Prod.fst <$> (x.interp lazyPermutation).run []) _ = _
    rw [pr_eq_ex, ex_map]
    exact congrArg (Ex _) (funext fun a => by cases h : a.1 <;> simp [h])
  simp only [outcome, run_bind_eq, ex_bind]
  rw [← ex_add]
  apply ex_mono
  rintro ⟨a, E⟩
  rw [← ex_add]
  apply ex_mono
  rintro ⟨r, H⟩
  cases r
  · simp
  · have ret {x : Bool} (f : Bool × Edges → ℚ) :
        Ex ((Free.interp lazyPermutation (pure x : Comp Bool)).run H) f = f (x, H) :=
      ex_pure' _ _
    simp only [↓reduceIte, ret, le_add_iff_nonneg_right]
    exact ex_nonneg _ (by intro; split <;> norm_num)

def preReaderCalls : ℕ := batchCalls + 34

noncomputable def jointError (q : ℕ) : ℚ :=
  batchError q + fsBound Reader.error (preReaderCalls + 2 * liftCalls) 2 q

/-- After the adaptive prover stops, its output and its entire log can be
used to select all three submissions. No independence between checks is needed. -/
theorem joint_soundness (A : Comp α) (cost : A.QueryCostAtMost permutationCallCost q)
    (choose : α → IndexData → LocalInput) :
    Pr (Rpm.run (localExperiment A choose)) (· = true) ≤ jointError q := by
  let pick (v : α × Log) := choose v.1 (index v.2)
  let batches (v : α × Log) := batchTest oraclePermutation (pick v).batches
  let collision (v : α × Log) := collisionTest oraclePermutation (pick v).messages
  let other (v : α × Log) : Comp Bool := do
    if ← collision v then return true
    readerTest oraclePermutation (index v.2) (pick v).proofs
  let submit := (A.interp recordQuery).run []
  refine (either_check submit batches other).trans (add_le_add ?_ ?_)
  · have h := batch_soundness (submit >>= fun v => pure (pick v).batches)
      (qc_bind (n₂ := 0) _ _ (cost_record A _ _ cost) (fun _ => trivial))
    rw [bind_assoc] at h
    simp only [pure_bind, Nat.add_zero] at h
    exact h
  · let pre (v : α × Log) := batches v >>= fun _ => collision v
    have bound (v) : (pre v).QueryCostAtMost permutationCallCost preReaderCalls :=
      qc_bind _ _ (batchTest_cost _) fun _ => collisionTest_cost _
    have clean (v E) (hit : MayIn E (pre v) true) (good : NoFail E) : False := by
      obtain ⟨_, _, h⟩ := (mayIn_bind _ _ _ _).mp hit
      exact collision_failure h good
    have after := reader_after A cost pre (fun v => (pick v).proofs) bound clean
    simp only [pre, bind_assoc] at after
    exact after

theorem joint_error_40 : jointError (2 ^ 40) < (1001 / 1000) / 2 ^ 60 := by
  unfold jointError preReaderCalls
  refine lt_of_lt_of_le (add_lt_add_left batch_error_40 _) ?_
  rw [batch_size, lift_size]
  decide +kernel

end ZkGuest.Node
