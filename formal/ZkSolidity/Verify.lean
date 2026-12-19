module

public import ZkSolidity.Finish
import ZkLeanVM.Logup.Cells

@[expose] public section

/-! # The acceptance implication at the typed Solidity interface -/

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

variable {k : Key} {b : Submission} {table : ConfigTable} {profile : Profile}

theorem open_final (hash : Hash) (key : k.Pinned table profile) (checked : Checked k b)
    (c : Claimed) (code : c.dims.bytecodeLog = k.bytecodeLog)
    (draws : c.beta.length = 4) (len : c.rows.length = c.dims.helpers.1.length)
    (width : ∀ a ∈ c.dims.helpers.1.zip c.rows, a.2.length = Dimensions.claimCount a.1.kind) :
    Final (openClaim hash k.program b c) (do
      verifyWhirMany (hashK hash) k.cfg batchingPowBits c.roots.list
        (groupedStatements k.cfg.numVariables c.dims.memoryLog k.bytecodeLog
          (3 <<< (k.bytecodeLog + 4)) c.dims.helpers.1 c.rows c.point c.beta c.dims.heights
          c.initial (b.fixed k).statements)
      consumed) := by
  rw [checked.statements, ← code, ← Statements.build_eq _ _ _ _ _ _ _ draws len width, openClaim,
    show k.program.root.endingPc = 2 ^ c.dims.bytecodeLog - 1 by rw [code]; rfl]
  apply Final.left
  intro _
  exact Final.finish (Whir.verify_sim hash (Whir.schedule_of_pinned key) _ _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem claim_final (hash : Hash) (key : k.Pinned table profile) (checked : Checked k b) :
    Final (claim hash k.program b >>= openClaim hash k.program b)
      (terminalBody (hashK hash) table profile k.bytecodeLog b.applicationRoot
        (b.region k) (b.fixed k)) := by
  simp only [claim, bind_assoc, pure_bind, terminalBody,
    show k.program.root.bytecodeLog = k.bytecodeLog from rfl,
    show k.program.root.whir.variables = k.cfg.numVariables from rfl]
  apply Final.bind' (read_sim 5)
  intro s dims t hdims
  let d := Dimensions.read k.bytecodeLog dims
  obtain ⟨heights, tallest⟩ := Dimensions.parse (read_length hdims) k.bytecodeLog
  apply Final.left
  intro rate
  apply Final.left
  intro hv
  have ok := Dimensions.fits hv
  apply Final.left
  intro range
  have r : (dims.getD 0 0).val = profile.logInvRate := (beq_iff_eq.mp rate).trans key.rate
  rw [← heights, ← tallest, r]
  apply Final.right (beq_self_eq_true _)
  apply Final.right ok.memory
  apply Final.right ok.code
  apply Final.right (decide_eq_true ok.bounded)
  apply Final.right ok.tables
  apply Final.right
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft, publicNodeInfo_eq] at range
    change decide (4096 + (b.region k).values.length ≤ 2 ^ d.memoryLog) = true
    exact decide_eq_true (by unfold d; omega)
  have size := ok.size
  dsimp only [Dimensions.stackSize] at size
  erw [size]
  apply Final.right key.fits
  rw [key.tableRow]
  apply Final.right
  · simp [key.rate]
  apply Final.right
  · simp [key.first, key.subsequent, key.reduction, key.coeffs]
  apply Final.right
  · have fits := (Whir.schedule_of_pinned key).fits
    rw [← key.rate]
    exact decide_eq_true (by omega)
  apply Final.bind readDigest_sim
  intro primary
  apply Final.right (beq_self_eq_true _)
  apply Final.bind readDigest_sim
  intro secondary
  apply Final.left
  intro roots
  apply Final.right (beq_iff_eq.mpr (Digest.eq_of_same roots))
  apply Final.bind (sample_sim hash)
  intro gamma
  apply Final.bind duplex_sim
  intro _
  apply Final.bind' (sampleMany_sim hash 4)
  intro _ beta _ hbeta
  have size : (evalEq beta).length = 16 := by
    rw [ZkLeanVM.Logup.length_evalEq, sampleMany_length hbeta]
    decide
  erw [checked.programOffset, ← d.helpers_eq]
  apply Final.right (decide_eq_true ok.helpers)
  apply Final.bind readDigest_sim
  intro helper
  apply Final.bind duplex_sim
  intro _
  rw [← d.maximum_eq]
  apply Final.bind' (sampleMany_sim hash d.maximum)
  intro u equality v he
  apply Final.bind (sample_sim _)
  intro alpha
  apply Final.bind (sample_sim _)
  intro balance
  rw [sampleMany_length he]
  apply Final.bind (Polynomial.sumcheck_sim _ _ _ _ _)
  rintro ⟨point, value⟩
  apply Final.bind' (readClaims_sim d)
  intro a rows z hr
  have stored := stored_rows (d := d) (mapLength hr)
  have len : rows.length = d.helpers.1.length := by
    rw [mapLength hr, ← d.kinds, List.length_map]
  rw [stored]
  apply Final.left
  intro ha
  apply Final.right (beq_iff_eq.mpr (Grouped.evaluate_eq size len (readClaims_width hr)
    (beq_iff_eq.mp ha)))
  apply Final.left
  intro _
  apply Final.bind' (sampleMany_sim _ _)
  intro _ pub _ hp
  rw [publicNodeInfo_eq]
  apply Final.bind' (sampleMany_sim _ _)
  intro _ region _ hrgn
  have size := sampleMany_length hrgn
  rw [checked.region] at size
  have statements := publicStatements_eq checked (sampleMany_length hp) size
  rw [statements]
  have done := open_final hash key checked
    ⟨⟨primary, secondary, helper⟩, d, storeClaims d rows, point, beta,
      publicStatements k.program b pub region⟩ rfl (sampleMany_length hbeta)
        (by simp only [Claimed.rows, stored, len]) (by
          simp only [Claimed.rows, stored]
          exact readClaims_width hr)
  simp only [Claimed.rows, stored, statements] at done
  exact done

theorem run_final (hash : Hash) (key : k.Pinned table profile) (b : Submission) :
    Final (run hash k.program k.program b) (verifyTerminalM (hashK hash) table profile k.bytecodeLog
      b.applicationRoot (b.region k) (b.fixed k)) := by
  simp only [run, claimProof, observeInput, bind_assoc, verifyTerminalM]
  apply Final.left
  intro dims
  apply Final.left
  intro root
  apply Final.left
  intro length
  apply Final.left
  intro _
  apply Final.left
  intro _
  apply Final.left
  intro size
  simp only [Bool.and_eq_true, beq_iff_eq] at dims
  have checked : Checked k b :=
    ⟨dims.1, dims.2, beq_iff_eq.mp root, publicNodeInfo_eq k b ▸ beq_iff_eq.mp length,
      of_decide_eq_true size⟩
  apply Final.right key.valid
  apply Final.right
  · simp [checked.fixed_valid, checked.region_valid, checked.bound key.lifted]
  apply Final.right (beq_iff_eq.mpr checked.application)
  rw [checked.observation, publicNodeInfo_eq]
  apply Final.bind (observe_sim _)
  intro _
  apply Final.bind (observe_sim _)
  intro _
  apply Final.bind (observe_sim _)
  intro _
  apply Final.bind (observe_sim _)
  intro _
  apply Final.bind (observe_sim _)
  intro _
  exact claim_final hash key checked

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
    obtain ⟨paths, eq, hit⟩ := run_final hash key b h done
    change t.tr.openings = [] ++ paths at eq
    rw [List.nil_append] at eq
    refine ⟨rfl, ?_⟩
    change (runK (verifyTerminalM (hashK hash) table profile k.bytecodeLog b.applicationRoot
      (b.region k) (b.fixed k)) { (start k.program b).tr with openings := t.tr.openings }).isSome = true
    rw [eq, hit]
    rfl
  · simp only [guard, done] at ok
    cases ok

theorem accepts_iff : accepts k.program k.program b ↔ (trace keccak256 k b).isSome := by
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
  obtain ⟨proof, hp⟩ := Option.isSome_iff_exists.mp (accepts_iff.mp ok)
  exact ⟨proof, hp, trace_accepted key hp⟩

end ZkSolidity
