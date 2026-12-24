module

public import LeanVM.ZeroKnowledge.Cells
public import LeanVM.ZeroKnowledge.Disclosure
public import LeanVM.ZeroKnowledge.Error
public import LeanVM.ZeroKnowledge.Ledger

@[expose] public section

/-!
# Statistical simulation of the direct proof's algebraic view

The verifier has independent coins. The tape includes the shared pad point and all
line and OOD challenges. Other public coins may be fixed arbitrarily. No transcript
hash, commitment digests or authentication paths are part of this experiment.
-/

namespace LeanVM.ZeroKnowledge

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs

set_option synthInstance.maxSize 1024

/-- Inputs shared by both experiments. -/
structure Public (s : Piop.Shape) (c : WhirConfig) where
  program : Piop.Instance
  shape : program.shape = s
  piop : Piop.Draws s
  alpha : EF
  draws : Opening.Draws c
  finalPoint : Vec (Opening.Base.finalVars c) EF

/-- Use `Piop.stack data unused` for the concrete pad layout. The simulation works
for any table function satisfying the same deterministic opening equations. -/
structure Prover (s : Piop.Shape) where
  piop : Piop.Input s
  table : Piop.Coins s Pad.Cells → List F

/-- A public failure of the PIOP stops the opening. -/
abbrev View (s : Piop.Shape) (c : WhirConfig) := Piop.View s × Option (Opening.Disclosure c)

variable {s : Piop.Shape} {c : WhirConfig}

/-- Run the verifier tree and assemble the statements and pads as in `verifyExecutionM`. -/
def Public.claim (p : Public s c) (a : Tape s c) (pre : Piop.View s) :
    Option (List SparseStatement × PadClaim) := do
  let (statements, covector, target) ← Piop.ledger p.program c.numVariables p.piop (lines a) pre
  let q := a.1
  let pc : PadClaim :=
    { firstCell := 2 ^ c.numVariables - p.program.padCells, zeta := [q.1, q.2.1, q.2.2],
      covector, target, corrections := statementCorrections statements }
  return (statements.map (·.constants), pc)

def execution (a : Tape s c) (p : Public s c) (w : Prover s) (cells : Piop.Coins s Pad.Cells) :
    Piop.View s :=
  Piop.messages (Piop.withDraws p.piop w.piop) (lines a) (Piop.pads s a.1 cells)

/-- Ordinary completeness at the PIOP/opening boundary. Whenever the public replay
reaches WHIR, the queries and pad equation are well-formed and true on the table. -/
def Valid (a : Tape s c) (p : Public s c) (w : Prover s) : Prop :=
  ∀ cells stm pc, p.claim a (execution a p w cells) = some (stm, pc) →
    (w.table cells).length = 2 ^ c.numVariables ∧
      (∀ st ∈ stm, st.totalNumVariables = c.numVariables) ∧
      pc.fits stm c.numVariables = true ∧
      ZkHoldsW ((w.table cells).map EF.ofBase) c.numVariables stm pc

noncomputable def real (a : Tape s c) (p : Public s c) (w : Prover s)
    (test : View s c → ℚ) : ℚ :=
  avg fun cells =>
    let pre := execution a p w cells
    match p.claim a pre with
    | none => test (pre, none)
    | some (stm, pc) =>
      let start := Whir.startRel stm (some pc) c.numVariables p.alpha
      Opening.experiment p.draws (oodPoints a) start
        (Opening.honest p.draws (oodPoints a) start (w.table cells))
        (fun o => test (pre, some (Opening.disclose p.draws (oodPoints a) start p.finalPoint o)))

abbrev Coins (s : Piop.Shape) (c : WhirConfig) :=
  Piop.View s × Opening.Initial c × Opening.Later c × Opening.OOD c × Opening.Batches c ×
    Opening.MaskRows c × Opening.Base.Secret c

/-- The simulator on one random tape. The first component is already a uniform PIOP
view. The remaining coins generate the opening without unmasked data or real pad cells. -/
def simulator (a : Tape s c) (p : Public s c) (coins : Coins s c) : View s c :=
  let (pre, b, e, o, r, m, reveal) := coins
  (pre, (p.claim a pre).map fun (stm, pc) =>
    let start := Whir.startRel stm (some pc) c.numVariables p.alpha
    let view := Opening.simulator p.draws (oodPoints a) start b e o r m reveal
    Opening.disclose p.draws (oodPoints a) start p.finalPoint view)

noncomputable def simulation (a : Tape s c) (p : Public s c) (test : View s c → ℚ) : ℚ :=
  avg fun coins => test (simulator a p coins)

private theorem simulation_eq (a : Tape s c) (p : Public s c) (test : View s c → ℚ) :
    simulation a p test =
    avg fun pre : Piop.View s =>
      match p.claim a pre with
      | none => test (pre, none)
      | some (stm, pc) =>
        let start := Whir.startRel stm (some pc) c.numVariables p.alpha
        Opening.simulation p.draws (oodPoints a) start
          (fun o => test (pre, some (Opening.disclose p.draws (oodPoints a) start p.finalPoint o))) := by
  rw [simulation, avg_prod]
  refine congrArg avg (funext fun pre => ?_)
  cases h : p.claim a pre with
  | none => simp only [simulator, h, Option.map_none, avg_const]
  | some x =>
    obtain ⟨stm, pc⟩ := x
    simp only [simulator, h, Option.map_some]
    iterate 4
      rw [avg_prod]
      refine congrArg avg (funext fun _ => ?_)
    rw [avg_prod]

theorem simulate (a : Tape s c) (p : Public s c) (w : Prover s)
    (height : 0 < s.height) (folds : ∀ i : Opening.Round c, 0 < (c.oracle i.val).fold)
    (fits : Opening.Fits c) (good : Good a) (ok : Valid a p w) (test : View s c → ℚ) :
    real a p w test = simulation a p test := by
  rw [simulation_eq, ← Piop.simulate (Piop.withDraws p.piop w.piop) height good.1 (t := lines a)
    (fun i => good.2 (.inl i))]
  refine congrArg avg (funext fun cells => ?_)
  dsimp only [execution]
  split
  · rfl
  · next stm pc h =>
    obtain ⟨ht, hn, hf, hv⟩ := ok cells stm pc h
    exact Opening.simulate p.draws (oodPoints a) _ _ folds (fun i j => good.2 (.inr ⟨i,j⟩))
      (Opening.honest_of_holds p.draws (oodPoints a) p.alpha fits ht hn hf hv)
      (fun o => test (execution a p w cells, some (Opening.disclose p.draws (oodPoints a)
        (Whir.startRel stm (some pc) c.numVariables p.alpha) p.finalPoint o)))

private theorem avg_unit {I : Type} [Fintype I] [Nonempty I] {f : I → ℚ}
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ avg f ∧ avg f ≤ 1 :=
  ⟨avg_nonneg fun i => (h i).1, avg_le fun i => (h i).2⟩

/-- Every [0,1]-valued rational test, including every event, sees at most `error s c`
difference. The test sees the verifier tape and **both** parts of the view together. -/
theorem algebraic_zk (p : Public s c) (w : Tape s c → Prover s)
    (height : 0 < s.height) (folds : ∀ i : Opening.Round c, 0 < (c.oracle i.val).fold)
    (fits : Opening.Fits c) (ok : ∀ a, Good a → Valid a p (w a))
    (test : Tape s c → View s c → ℚ) (ht : ∀ a v, 0 ≤ test a v ∧ test a v ≤ 1) :
    |avg (fun a => real a p (w a) (test a)) -
      avg (fun a => simulation a p (test a))| ≤ error s c := by
  refine distance_le _ _ ?_ ?_ (fun a h => simulate _ _ _ height folds fits h (ok a h) _)
  · intro a
    unfold real
    refine avg_unit fun _ => ?_
    dsimp only
    split
    · exact ht _ _
    · unfold Opening.experiment
      iterate 6 refine avg_unit fun _ => ?_
      exact ht _ _
  · exact fun a => avg_unit fun _ => ht a _

end LeanVM.ZeroKnowledge
