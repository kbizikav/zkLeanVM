module

public import ZkSolidity.ClaimInputs
public import ZkSolidity.GroupedProof
public import ZkSolidity.WhirProof
import ZkLeanVM.Logup.Cells
import ZkSolidity.TranscriptProof

@[expose] public section

/-! # The acceptance implication at the typed Solidity interface -/

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

/-- At the last call the suffix must be empty. Before that call `Replays` allows
any suffix and the two byte cursors must still agree on the transcript. -/
def ReplaysToEnd (p : Action Unit) (q : KM Id Unit) : Prop :=
  ∀ ⦃s t⦄, p.run s = some ((), t) → finished t →
    ∃ paths, t.tr.openings = s.tr.openings ++ paths ∧
      runK q {s.tr with openings := paths} = some ((), {t.tr with openings := []})

namespace ReplaysToEnd

variable {α : Type} {p : Action Unit} {q : KM Id Unit}

theorem finish (h : Replays p q) : ReplaysToEnd p (q >>= fun _ => consumed) := by
  intro s t run ok
  obtain ⟨paths, eq, replay⟩ := h run
  specialize replay []
  rw [List.append_nil] at replay
  simp only [finished, Bool.and_eq_true] at ok
  refine ⟨paths, eq, ?_⟩
  rw [runK_bind, replay, Option.bind_some, consumed]
  simp only [runK_bind, runK_get, Option.bind_some, runK_need, ok.1,
    List.isEmpty_nil, Bool.and_self, ↓reduceIte]

theorem bindOfRun {a : Action α} {b : KM Id α} {f : α → Action Unit} {g : α → KM Id Unit}
    (step : Replays a b) (next : ∀ {s x u}, a.run s = some (x, u) → ReplaysToEnd (f x) (g x)) :
    ReplaysToEnd (a >>= f) (b >>= g) := by
  intro s t run ok
  obtain ⟨x, u, hs, hu⟩ := run_bind_iff.mp run
  obtain ⟨xs, ex, hx⟩ := step hs
  obtain ⟨ys, ey, hy⟩ := next hs hu ok
  refine ⟨xs ++ ys, by rw [ey, ex, List.append_assoc], ?_⟩
  rw [runK_bind, hx]
  exact hy

theorem bind {a : Action α} {b : KM Id α} {f : α → Action Unit} {g : α → KM Id Unit}
    (step : Replays a b) (next : ∀ x, ReplaysToEnd (f x) (g x)) :
    ReplaysToEnd (a >>= f) (b >>= g) :=
  bindOfRun step fun _ => next _

theorem sourceGuard (c : Bool) (h : c = true → ReplaysToEnd p q) :
    ReplaysToEnd (expect c >>= fun _ => p) q := by
  intro s t run
  obtain ⟨hc, next⟩ := run_guard run
  exact h hc next

theorem terminalGuard {c : Bool} (hc : c = true) (h : ReplaysToEnd p q) :
    ReplaysToEnd p (need c >>= fun _ => q) := by
  subst c
  rw [need, ite_eq_left rfl, pure_bind]
  exact h

end ReplaysToEnd

variable {k : Key} {b : Submission} {table : ConfigTable} {profile : Profile}

theorem openClaim_replays (hash : Hash) (key : k.Pinned table profile) (checked : InputShape k b)
    (c : Claimed) (code : c.dims.bytecodeLog = k.bytecodeLog)
    (draws : c.beta.length = 4) (len : c.rows.length = c.dims.helpers.1.length)
    (width : ∀ a ∈ c.dims.helpers.1.zip c.rows, a.2.length = Dimensions.claimCount a.1.kind) :
    ReplaysToEnd (openClaim hash k.program b c) (do
      verifyWhirMany (hashK hash) k.cfg batchingPowBits c.roots.list
        (groupedStatements k.cfg.numVariables c.dims.memoryLog k.bytecodeLog
          (3 <<< (k.bytecodeLog + 4)) c.dims.helpers.1 c.rows c.point c.beta c.dims.heights
          c.initial (b.fixed k).statements)
      consumed) := by
  rw [checked.statements, ← code, ← Statements.build_eq _ _ _ _ _ _ _ draws len width, openClaim,
    show k.program.root.endingPc = 2 ^ c.dims.bytecodeLog - 1 by rw [code]; rfl]
  apply ReplaysToEnd.sourceGuard
  intro _
  exact ReplaysToEnd.finish (Whir.verify_replays hash (Whir.schedule_of_pinned key) _ _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem claim_replays (hash : Hash) (key : k.Pinned table profile) (checked : InputShape k b) :
    ReplaysToEnd (claim hash k.program b >>= openClaim hash k.program b)
      (terminalBody (hashK hash) table profile k.bytecodeLog b.applicationRoot
        (b.region k) (b.fixed k)) := by
  simp only [claim, bind_assoc, pure_bind, terminalBody,
    show k.program.root.bytecodeLog = k.bytecodeLog from rfl,
    show k.program.root.whir.variables = k.cfg.numVariables from rfl]
  apply ReplaysToEnd.bindOfRun (read_replays 5)
  intro s dims t hdims
  let d := Dimensions.read k.bytecodeLog dims
  obtain ⟨heights, tallest⟩ := Dimensions.parse (read_length hdims) k.bytecodeLog
  apply ReplaysToEnd.sourceGuard
  intro rate
  apply ReplaysToEnd.sourceGuard
  intro hv
  have ok := Dimensions.fits hv
  apply ReplaysToEnd.sourceGuard
  intro range
  have r : (dims.getD 0 0).val = profile.logInvRate := (beq_iff_eq.mp rate).trans key.rate
  rw [← heights, ← tallest, r]
  apply ReplaysToEnd.terminalGuard (beq_self_eq_true _)
  apply ReplaysToEnd.terminalGuard ok.memory
  apply ReplaysToEnd.terminalGuard ok.code
  apply ReplaysToEnd.terminalGuard (decide_eq_true ok.bounded)
  apply ReplaysToEnd.terminalGuard ok.tables
  apply ReplaysToEnd.terminalGuard
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft, publicNodeInfo_eq] at range
    change decide (4096 + (b.region k).values.length ≤ 2 ^ d.memoryLog) = true
    exact decide_eq_true (by unfold d; omega)
  have size := ok.size
  dsimp only [Dimensions.stackSize] at size
  erw [size]
  apply ReplaysToEnd.terminalGuard key.fits
  rw [key.tableRow]
  apply ReplaysToEnd.terminalGuard
  · simp [key.rate]
  apply ReplaysToEnd.terminalGuard
  · simp [key.first, key.subsequent, key.reduction, key.coeffs]
  apply ReplaysToEnd.terminalGuard
  · have fits := (Whir.schedule_of_pinned key).fits
    rw [← key.rate]
    exact decide_eq_true (by omega)
  apply ReplaysToEnd.bind readDigest_replays
  intro primary
  apply ReplaysToEnd.terminalGuard (beq_self_eq_true _)
  apply ReplaysToEnd.bind readDigest_replays
  intro secondary
  apply ReplaysToEnd.sourceGuard
  intro roots
  apply ReplaysToEnd.terminalGuard (beq_iff_eq.mpr (Digest.eq_of_same roots))
  apply ReplaysToEnd.bind (sample_replays hash)
  intro gamma
  apply ReplaysToEnd.bind duplex_replays
  intro _
  apply ReplaysToEnd.bindOfRun (sampleMany_replays hash 4)
  intro _ beta _ hbeta
  have size : (evalEq beta).length = 16 := by
    rw [ZkLeanVM.Logup.length_evalEq, sampleMany_length hbeta]
    decide
  erw [checked.programOffset, ← d.helpers_eq]
  apply ReplaysToEnd.terminalGuard (decide_eq_true ok.helpers)
  apply ReplaysToEnd.bind readDigest_replays
  intro helper
  apply ReplaysToEnd.bind duplex_replays
  intro _
  rw [← d.maximum_eq]
  apply ReplaysToEnd.bindOfRun (sampleMany_replays hash d.maximum)
  intro u equality v he
  apply ReplaysToEnd.bind (sample_replays _)
  intro alpha
  apply ReplaysToEnd.bind (sample_replays _)
  intro balance
  rw [sampleMany_length he]
  apply ReplaysToEnd.bind (Polynomial.sumcheck_replays _ _ _ _ _)
  rintro ⟨point, value⟩
  apply ReplaysToEnd.bindOfRun (readClaims_replays d)
  intro a rows z hr
  obtain ⟨len, width⟩ := readClaims_shape hr
  have stored := orderedClaims_storeClaims (d := d) (rows := rows) (by rw [len, ← d.kinds, List.length_map])
  rw [stored]
  apply ReplaysToEnd.sourceGuard
  intro ha
  apply ReplaysToEnd.terminalGuard (beq_iff_eq.mpr (Grouped.evaluate_eq size len width
    (beq_iff_eq.mp ha)))
  apply ReplaysToEnd.sourceGuard
  intro _
  apply ReplaysToEnd.bindOfRun (sampleMany_replays _ _)
  intro _ pub _ hp
  rw [publicNodeInfo_eq]
  apply ReplaysToEnd.bindOfRun (sampleMany_replays _ _)
  intro _ region _ hrgn
  have size := sampleMany_length hrgn
  rw [checked.region] at size
  have statements := publicStatements_eq checked (sampleMany_length hp) size
  rw [statements]
  have done := openClaim_replays hash key checked
    ⟨⟨primary, secondary, helper⟩, d, storeClaims d rows, point, beta,
      publicStatements k.program b pub region⟩ rfl (sampleMany_length hbeta)
        (by simp only [Claimed.rows, stored, len]) (by
          simp only [Claimed.rows, stored]
          exact width)
  simp only [Claimed.rows, stored, statements] at done
  exact done

theorem run_replays (hash : Hash) (key : k.Pinned table profile) (b : Submission) :
    ReplaysToEnd (run hash k.program k.program b) (verifyTerminalM (hashK hash) table profile k.bytecodeLog
      b.applicationRoot (b.region k) (b.fixed k)) := by
  simp only [run, claimProof, observeInput, bind_assoc, verifyTerminalM]
  apply ReplaysToEnd.sourceGuard
  intro dims
  apply ReplaysToEnd.sourceGuard
  intro root
  apply ReplaysToEnd.sourceGuard
  intro length
  apply ReplaysToEnd.sourceGuard
  intro _
  apply ReplaysToEnd.sourceGuard
  intro _
  apply ReplaysToEnd.sourceGuard
  intro size
  simp only [Bool.and_eq_true, beq_iff_eq] at dims
  have checked : InputShape k b :=
    ⟨dims.1, dims.2, beq_iff_eq.mp root, publicNodeInfo_eq k b ▸ beq_iff_eq.mp length,
      of_decide_eq_true size⟩
  apply ReplaysToEnd.terminalGuard key.valid
  apply ReplaysToEnd.terminalGuard
  · simp [checked.fixed_valid, checked.region_valid, checked.bound key.lifted]
  apply ReplaysToEnd.terminalGuard (beq_iff_eq.mpr checked.application)
  rw [checked.observation, publicNodeInfo_eq]
  iterate 5
    apply ReplaysToEnd.bind (observe_replays _)
    intro _
  exact claim_replays hash key checked

/-- No witnesses or paths are supplied by the caller of the theorem. Every
successful trace replays at the same public input, key, and transcript. -/
theorem trace_accepted {hash : Hash} (key : k.Pinned table profile) {proof : Proof}
    (ok : trace hash k b = some proof) :
    proof.transcript = b.transcript ∧
    verifyTerminal (hashK hash) table profile k.initialCapacity k.bytecodeLog
      b.applicationRoot (b.region k) (b.fixed k) proof = true := by
  unfold trace at ok
  obtain ⟨⟨_, t⟩, h, ok⟩ := Option.bind_eq_some_iff.mp ok
  by_cases done : finished t
  · simp only [guard, done, ↓reduceIte] at ok
    cases ok
    obtain ⟨paths, eq, hit⟩ := run_replays hash key b h done
    change t.tr.openings = [] ++ paths at eq
    rw [List.nil_append] at eq
    refine ⟨rfl, ?_⟩
    change (runK (verifyTerminalM (hashK hash) table profile k.bytecodeLog b.applicationRoot
      (b.region k) (b.fixed k)) { (start k.program b).tr with openings := t.tr.openings }).isSome = true
    rw [eq, hit]
    rfl
  · simp only [guard, done] at ok
    cases ok

theorem accepts_iff_trace : accepts k.program k.program b ↔ (trace keccak256 k b).isSome := by
  unfold accepts trace
  cases (run keccak256 k.program k.program b).run (start k.program b) with
  | none => simp
  | some result =>
    rcases result with ⟨_, t⟩
    cases h : finished t <;> simp [h, guard]

theorem accepted_implies_verifyTerminal (key : k.Pinned table profile) (ok : accepts k.program k.program b) :
    ∃ proof, trace keccak256 k b = some proof ∧ proof.transcript = b.transcript ∧
      verifyTerminal (hashK keccak256) table profile k.initialCapacity k.bytecodeLog
        b.applicationRoot (b.region k) (b.fixed k) proof = true := by
  obtain ⟨proof, hp⟩ := Option.isSome_iff_exists.mp (accepts_iff_trace.mp ok)
  exact ⟨proof, hp, trace_accepted key hp⟩

end ZkSolidity
