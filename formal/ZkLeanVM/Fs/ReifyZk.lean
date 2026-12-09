module

public import ZkLeanVM.Fs.Reify
public import ZkLeanVM.Fs.CodeZk

@[expose] public section

/-!
# The masked proof's verifier is its tree

A computation with a ledger (`ZkM`) and a tree with a ledger (`ZkP`) built alike are one: from
each ledger, the tree's reading is the computation (`ReifiedZ`, by the tactic `reifyZ`). This for
the masked proof's operations (`readSealed`, `zkSumcheck`, `line`, `finish`), its GKR and its
buses.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier

variable {α β γ : Type}

/-- A computation of the statement with a ledger, for every monad and permutation. -/
abbrev CodeZ (α : Type) : Type 1 :=
  (m : Type → Type) → [Monad m] → (List F → m (List F)) → ZkM m α

/-- **A computation with a ledger is a program with a ledger**: from each ledger, the program's
reading is the computation. -/
def ReifiedZ (N : List (List F)) (x : CodeZ α) (p : ZkP α) : Prop :=
  ∀ l : Ledger, Reified N (fun m _ π => (x m π).run l) (p.run l)

namespace ReifiedZ

variable {N : List (List F)}

theorem congr {x y : CodeZ α} {p : ZkP α} (hx : ReifiedZ N x p)
    (h : ∀ (m : Type → Type) [Monad m] [LawfulMonad m] (π : List F → m (List F)), y m π = x m π) :
    ReifiedZ N y p :=
  fun l => (hx l).congr fun m _ _ π => by rw [h m π]

theorem pure (a : α) : ReifiedZ N (fun m _ _ => (Pure.pure a : ZkM m α)) (Pure.pure a) :=
  fun l => Reified.pure (a, l)

theorem failure :
    ReifiedZ N (fun m _ _ => (Alternative.failure : ZkM m α)) Alternative.failure := by
  intro l
  simp only [StateT.run_failure]
  exact Reified.failure

theorem bind {x : CodeZ α} {f : α → CodeZ β} {p : ZkP α} {g : α → ZkP β}
    (hx : ReifiedZ N x p) (hf : ∀ a, ReifiedZ N (f a) (g a)) :
    ReifiedZ N (fun m _ π => x m π >>= fun a => f a m π) (p >>= g) :=
  fun l => Reified.bind (hx l) fun r => hf r.1 r.2

/-- A computation without a ledger, in one with. -/
theorem lift {x : Code α} {p : VP α} (hx : Reified N x p) :
    ReifiedZ N (fun m _ π => (monadLift (x m π) : ZkM m α)) (monadLift p) :=
  fun l => hx.bind fun a => Reified.pure (a, l)

theorem modifyGet (f : Ledger → α × Ledger) :
    ReifiedZ N (fun m _ _ => (MonadStateOf.modifyGet f : ZkM m α)) (MonadStateOf.modifyGet f) :=
  fun l => Reified.pure (f l)

theorem get : ReifiedZ N (fun m _ _ => (MonadState.get : ZkM m Ledger)) MonadState.get :=
  fun l => Reified.pure (l, l)

theorem ite (c : Prop) [Decidable c] {x y : CodeZ α} {p q : ZkP α} (hx : ReifiedZ N x p)
    (hy : ReifiedZ N y q) :
    ReifiedZ N (fun m _ π => if c then x m π else y m π) (if c then p else q) := by
  intro l
  split
  · exact hx l
  · exact hy l

theorem forInList {f : γ → β → CodeZ (ForInStep β)} {g : γ → β → ZkP (ForInStep β)}
    (l : List γ) : (∀ a ∈ l, ∀ b, ReifiedZ N (f a b) (g a b)) → ∀ init : β,
      ReifiedZ N (fun m _ π => forIn l init fun a b => f a b m π) (forIn l init g) := by
  induction l with
  | nil =>
    intro _ init
    rw [List.forIn_nil]
    exact (pure init).congr fun m _ _ π => by simp
  | cons a l ih =>
    intro hf init
    have step : ∀ r : ForInStep β, ReifiedZ N (fun m _ π =>
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b fun a b => f a b m π : ZkM m β))
        (match r with
          | .done b => Pure.pure b
          | .yield b => forIn l b g) := fun r => by
      cases r with
      | done b => exact pure b
      | yield b => exact ih (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) b
    rw [List.forIn_cons]
    refine ((hf a (by simp) init).bind step).congr fun m _ _ π => ?_
    rw [List.forIn_cons]
    refine congrArg _ (funext fun r => ?_)
    cases r <;> rfl

theorem forInRange {f : ℕ → β → CodeZ (ForInStep β)} {g : ℕ → β → ZkP (ForInStep β)}
    (hf : ∀ a b, ReifiedZ N (f a b) (g a b)) (r : Std.Legacy.Range) (init : β) :
    ReifiedZ N (fun m _ π => forIn r init fun a b => f a b m π) (forIn r init g) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (forInList (List.range' r.start r.size r.step) (fun a _ => hf a) init).congr
    fun m _ _ π => by simp

theorem mapM {f : γ → CodeZ β} {g : γ → ZkP β} (hf : ∀ a, ReifiedZ N (f a) (g a)) (l : List γ) :
    ReifiedZ N (fun m _ π => l.mapM fun a => f a m π) (l.mapM g) := by
  induction l with
  | nil =>
    rw [List.mapM_nil]
    exact (pure []).congr fun m _ _ π => by simp
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((hf a).bind fun b => ih.bind fun bs => pure (b :: bs)).congr fun m _ _ π => by simp

theorem alloc (n : ℕ) : ReifiedZ N (fun m _ _ => (Verifier.alloc n : ZkM m ℕ)) (allocP n) :=
  modifyGet _

theorem assertZero (form : Affine) :
    ReifiedZ N (fun m _ _ => (Verifier.assertZero form : ZkM m Unit)) (assertZeroP form) :=
  modifyGet _

end ReifiedZ

/-- The computations with a ledger already known to be programs. -/
syntax "reifyZ_leaf" : tactic

macro_rules | `(tactic| reifyZ_leaf) => `(tactic| with_reducible_and_instances exact ReifiedZ.pure _)
macro_rules | `(tactic| reifyZ_leaf) => `(tactic| with_reducible_and_instances exact ReifiedZ.get)
macro_rules
  | `(tactic| reifyZ_leaf) => `(tactic| with_reducible_and_instances exact ReifiedZ.failure)
macro_rules
  | `(tactic| reifyZ_leaf) => `(tactic| with_reducible_and_instances exact ReifiedZ.alloc _)
macro_rules
  | `(tactic| reifyZ_leaf) => `(tactic| with_reducible_and_instances exact ReifiedZ.assertZero _)
macro_rules
  | `(tactic| reifyZ_leaf) =>
    `(tactic| ((with_reducible_and_instances refine ReifiedZ.lift ?_); reify))

/-- Relates a computation and a program with a ledger built alike, following their shape. -/
syntax "reifyZ" : tactic

macro_rules
  | `(tactic| reifyZ) =>
    `(tactic| ((try dsimp only [List.nil_append, List.cons_append]); first
    | reifyZ_leaf
    | ((with_reducible_and_instances refine ReifiedZ.bind ?_ ?_)
       · reifyZ
       · intro r; destruct_pair r; reifyZ)
    | ((with_reducible_and_instances refine ReifiedZ.ite _ ?_ ?_) <;> reifyZ)
    | ((with_reducible_and_instances refine ReifiedZ.forInRange ?_ _ _); intro _ r; destruct_pair r;
        reifyZ)
    | ((with_reducible_and_instances refine ReifiedZ.forInList _ ?_ _); intro i _ r;
        destruct_pair i; destruct_pair r; reifyZ)
    | ((with_reducible_and_instances refine ReifiedZ.mapM ?_ _); intro _; reifyZ)
    | (split <;> (first
        | (exfalso; solve_by_elim)
        | ((try (rename_i h; simp only [*, Option.some.injEq] at h; subst h)); reifyZ)))))

namespace ReifiedZ

variable {N : List (List F)}

theorem readSealed : ReifiedZ N (fun _ _ π => Verifier.readSealed π) readSealedP := by
  unfold Verifier.readSealed readSealedP
  reifyZ

macro_rules
  | `(tactic| reifyZ_leaf) => `(tactic| with_reducible_and_instances exact ReifiedZ.readSealed)

theorem zkSumcheck (nRounds degree : ℕ) (claim : Affine) :
    ReifiedZ N (fun _ _ π => Verifier.zkSumcheck π nRounds degree claim)
      (zkSumcheckP nRounds degree claim) := by
  unfold Verifier.zkSumcheck zkSumcheckP
  reifyZ

theorem line (len degree : ℕ) (f : List EF → EF) :
    ReifiedZ N (fun _ _ π => Verifier.line π len degree f) (lineP len degree f) := by
  unfold Verifier.line lineP
  reifyZ

theorem finish : ReifiedZ N (fun _ _ π => Verifier.finish π) finishP := by
  unfold Verifier.finish finishP
  reifyZ

macro_rules
  | `(tactic| reifyZ_leaf) => `(tactic| with_reducible_and_instances exact ReifiedZ.zkSumcheck _ _ _)
macro_rules
  | `(tactic| reifyZ_leaf) => `(tactic| with_reducible_and_instances exact ReifiedZ.line _ _ _)
macro_rules
  | `(tactic| reifyZ_leaf) => `(tactic| with_reducible_and_instances exact ReifiedZ.finish)

theorem verifyGkrQuotientZk (nVars : ℕ) :
    ReifiedZ N (fun _ _ π => Verifier.verifyGkrQuotientZk π nVars) (verifyGkrQuotientZkP nVars) := by
  unfold Verifier.verifyGkrQuotientZk verifyGkrQuotientZkP
  reifyZ

theorem logupClaimsZk (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (gkrPoint : List EF) :
    ReifiedZ N (fun _ _ π => Verifier.logupClaims (V := Affine)
        (fun n => (List.range n).mapM fun _ => Verifier.readSealed π) gamma beta betaEq
        logMemory bytecode tables gkrPoint)
      (Verifier.logupClaims (V := Affine) (fun n => (List.range n).mapM fun _ => readSealedP)
        gamma beta betaEq logMemory bytecode tables gkrPoint) := by
  unfold Verifier.logupClaims
  reifyZ

theorem verifyLogupZk (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) :
    ReifiedZ N (fun _ _ π => Verifier.verifyLogupZk π gamma beta betaEq logMemory bytecode tables)
      (verifyLogupZkP gamma beta betaEq logMemory bytecode tables) := by
  unfold Verifier.verifyLogupZk verifyLogupZkP
  refine ReifiedZ.bind (verifyGkrQuotientZk _) ?_; intro r
  refine ReifiedZ.bind (ReifiedZ.assertZero _) ?_; intro _
  refine ReifiedZ.bind (logupClaimsZk _ _ _ _ _ _ _) ?_; intro r
  reifyZ

end ReifiedZ

end ZkLeanVM.Fs

namespace ZkLeanVM

open ZkStatement ZkStatement.Verifier

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

/-- The masked argument, after the challenges of the buses: the statements, and the checks as one
claim on the pads. -/
def zkArgument (publicInput : List F) (gamma : EF) (beta : List EF) (logMemory : Nat)
    (bytecode : List F) (withHeights : List (Table × Nat)) (tallest stackedNVars : Nat) :
    ZkM m (List (Statement Affine) × List EF × EF) := do
  let bytecodeLogSize := Nat.log2 bytecode.length - 4
  let betaEq := evalEq beta
  let nConstraints := (tables.map (·.nConstraints)).foldl (· + ·) 0
  let degree := (tables.map (·.airDegree + 1)).foldl max 0
  let nColumns := (tables.map fun t => t.nColumns + t.nShift).foldl (· + ·) 0
  let claims ← verifyLogupZk π gamma beta betaEq logMemory bytecode withHeights
  let alpha ← (sampleEF π : VerifierM m EF)
  let alphaPowers := powers alpha nConstraints
  let (scPoint, summand) ← zkSumcheck π tallest degree (airInitialSum claims gamma alphaPowers)
  let (colForms, image) ← line π nColumns (degree - 1)
    (airFinalValue withHeights claims.gkrPoint scPoint betaEq alphaPowers)
  assertZero (Affine.combine [(1, summand), (0 - 1, image)])
  let publicMemoryPoint ← (sampleEFs π 3 : VerifierM m (List EF))
  let publicMemoryEval := evalMultilinearByEvals (publicInput.map EF.ofBase) publicMemoryPoint
  let statements := globalStatements stackedNVars logMemory bytecodeLogSize withHeights claims
    scPoint colForms publicMemoryPoint publicMemoryEval
  let (covector, target) ← finish π
  pure (statements, covector, target)

/-- The verification of a masked proof, from the proof's first element on: `verifyExecutionM`
after the public input is absorbed, with the masked proof's branch. -/
def zkBody (whirConfig : (logInvRate numVariables : Nat) → Option WhirConfig)
    (profile : Option Profile) (bytecode publicInput : List F) : VerifierM m Unit := do
  let zkWhir := profile.any (·.zkWhir)
  let bytecodeLogSize := Nat.log2 bytecode.length - 4
  let dims ← nextBaseScalars π (2 + tables.length)
  let logInvRate := (dims.getD 0 0).val
  let logMemory := (dims.getD 1 0).val
  let heights := (dims.drop 2).map (·.val)
  let withHeights := List.zip tables heights
  let tallest := heights.foldl max 0
  require (profile.all (·.logInvRate == logInvRate))
  require (16 ≤ logMemory && logMemory ≤ 26)
  require (8 ≤ bytecodeLogSize && bytecodeLogSize ≤ 22)
  require (max tallest bytecodeLogSize ≤ logMemory)
  require (withHeights.all fun (t, h) => 8 ≤ h && h ≤ t.maxLogHeight)
  let entries := 2 * 2 ^ logMemory + 2 ^ max bytecodeLogSize tallest
    + (withHeights.map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0
  let padCells := zkPadCells logMemory bytecodeLogSize withHeights
  let stackedNVars := log2Ceil (entries + padCells)
  require (profile.all (·.fits stackedNVars))
  let some cfg := whirConfig logInvRate stackedNVars | failure
  require (cfg.logInvRate == logInvRate && cfg.numVariables == stackedNVars)
  require (profile.all fun p =>
    cfg.firstFoldingFactor == p.firstFoldingFactor
      && cfg.subsequentFoldingFactor == p.subsequentFoldingFactor
      && cfg.rsDomainInitialReductionFactor == p.rsDomainInitialReductionFactor
      && cfg.maxNumVariablesToSendCoeffs == p.maxNumVariablesToSendCoeffs)
  require (log2Ceil entries + logInvRate ≤ 24 + cfg.firstFoldingFactor)
  let commitment ← WhirCommitment.parse π stackedNVars (if zkWhir then 0 else cfg.commitmentOodSamples)
  let padZeta ← sampleEFs π zkPadVars
  duplex π
  let gamma ← sampleEF π
  duplex π
  let beta ← sampleEFs π 4
  let ((statements, covector, target), _) ←
    (zkArgument π publicInput gamma beta logMemory bytecode withHeights tallest stackedNVars).run {}
  let pads : PadClaim :=
    { firstCell := 2 ^ stackedNVars - padCells, zeta := padZeta, covector, target,
      corrections := statementCorrections statements }
  let _ ← verifyZkWhir π cfg commitment.root (statements.map (·.constants)) (some pads)
  fullyConsumed

end

end ZkLeanVM

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier

variable {N : List (List F)}

theorem ReifiedZ.zkArgument (publicInput : List F) (gamma : EF) (beta : List EF) (logMemory : ℕ)
    (bytecode : List F) (withHeights : List (Table × ℕ)) (tallest stackedNVars : ℕ) :
    ReifiedZ N (fun _ _ π => ZkLeanVM.zkArgument π publicInput gamma beta logMemory bytecode
        withHeights tallest stackedNVars)
      (zkArgumentP publicInput gamma beta logMemory bytecode withHeights tallest stackedNVars) := by
  unfold ZkLeanVM.zkArgument zkArgumentP
  refine ReifiedZ.bind (ReifiedZ.verifyLogupZk _ _ _ _ _ _) ?_; intro r
  reifyZ

theorem Reified.zkArgumentRun (publicInput : List F) (gamma : EF) (beta : List EF)
    (logMemory : ℕ) (bytecode : List F) (withHeights : List (Table × ℕ))
    (tallest stackedNVars : ℕ) (l : Ledger) :
    Reified N (fun _ _ π => (ZkLeanVM.zkArgument π publicInput gamma beta logMemory bytecode
        withHeights tallest stackedNVars).run l)
      ((zkArgumentP publicInput gamma beta logMemory bytecode withHeights tallest
        stackedNVars).run l) :=
  ReifiedZ.zkArgument _ _ _ _ _ _ _ _ l

macro_rules
  | `(tactic| reify_leaf) =>
    `(tactic| with_reducible_and_instances exact Reified.zkArgumentRun _ _ _ _ _ _ _ _ _)

/-- **The verification of a masked proof is its program**, from the proof's first element on,
and the program opens the roots it has read. -/
theorem Reified.zkBody (whirConfig : (logInvRate numVariables : ℕ) → Option WhirConfig)
    (profile : Option Profile) (bytecode publicInput : List F) :
    Reified [] (fun _ _ π => ZkLeanVM.zkBody π whirConfig profile bytecode publicInput)
      (zkBodyP whirConfig profile bytecode publicInput) := by
  unfold ZkLeanVM.zkBody zkBodyP
  reify

end ZkLeanVM.Fs
