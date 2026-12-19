module

public import ZkSolidity.WhirRounds
import ZkSolidity.TranscriptProof

@[expose] public section

namespace ZkSolidity.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

private theorem group_valid (n : Nat) {xs : List SparseStatement}
    (h : validInitial n xs = true) : validGroup n xs = true := by
  simp only [validInitial, validGroup, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun x hx => by
    obtain ⟨⟨⟨⟨a,b⟩,c⟩,_⟩,e⟩ := h.2 x hx
    exact ⟨⟨⟨a,c⟩,b⟩,e⟩⟩

private theorem ood_count (n : Nat) (points answers : List EF) :
    (values (WhirCommitment.oodsConstraints ⟨n, [], points, answers⟩)).length =
      min points.length answers.length := by
  induction points generalizing answers with
  | nil => exact (Nat.zero_min _).symm
  | cons x xs ih =>
    cases answers with
    | nil => exact (Nat.min_zero _).symm
    | cons y ys =>
      change (y :: values (WhirCommitment.oodsConstraints ⟨n, [], xs, ys⟩)).length = _
      rw [List.length_cons, ih, List.length_cons, List.length_cons, Nat.succ_min_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem verify_replays (hash : Hash) {cfg : WhirConfig} (valid : Schedule cfg) (work : Nat)
    (roots : Roots) (groups : Groups) :
    Replays (verify hash (encodeSchedule cfg) work roots groups)
      (verifyWhirMany (hashK hash) cfg work roots.list groups.list) := by
  unfold verify beginThree verifyWhirMany
  simp only [bind_assoc, pure_bind]
  apply Replays.sourceGuard
  intro hc
  simp only [Bool.and_eq_true, bne_iff_ne] at hc
  have ho : 0 < cfg.commitmentOodSamples := Nat.pos_of_ne_zero hc.2
  apply Replays.terminalGuard (decide_eq_true (Nat.le_of_lt valid.size))
  apply Replays.terminalGuard
  · simp [valid.next, valid.positive, valid.rounds]
  apply Replays.terminalGuard
  · simp [Three.list, ho]
  apply Replays.sourceGuard
  intro hg
  apply Replays.terminalGuard
  · exact List.all_eq_true.mpr fun _ hx => group_valid _ (List.all_eq_true.mp hg _ hx)
  apply duplex_replays.bind
  intro _
  apply (sample_replays hash).bind
  intro gamma
  apply (readExtension_replays 6).bind
  intro cross
  apply (grinding_replays _ _).bind
  intro _
  apply duplex_replays.bind
  intro _
  apply (sample_replays hash).bind
  intro lambda
  apply duplex_replays.bind
  intro _
  apply (sampleMany_replays _ _).bindOfRun
  intro s points u hp
  apply (readExtension_replays _).bindOfRun
  intro t answers v ha
  apply duplex_replays.bind
  intro _
  apply (sample_replays hash).bind
  intro theta
  let ood := WhirCommitment.oodsConstraints ⟨cfg.numVariables, [], points, answers⟩
  let initial : Initial := ⟨gamma, lambda, theta, ood,
    firstClaim cfg.commitmentOodSamples groups answers cross gamma lambda theta⟩
  have hood : (values ood).length = cfg.commitmentOodSamples := by
    unfold ood
    rw [ood_count, readExtension_length ha, sampleMany_length hp, Nat.min_self]
    rfl
  rw [claims_eq groups (readExtension_length ha)]
  exact rounds_replays hash valid roots groups initial hood

end ZkSolidity.Whir
