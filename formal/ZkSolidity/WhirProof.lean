module

public import ZkSolidity.Rounds

@[expose] public section

namespace ZkSolidity

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal Transcript

theorem mapLength {α β : Type} {p : α → Action β} {xs : List α} {ys : List β}
    {s t : State} (run : (xs.mapM p).run s = some (ys, t)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil =>
    rw [List.mapM_nil] at run
    cases run
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_, u, _, rest⟩ := run_bind.mp run
    obtain ⟨zs, v, h, eq⟩ := run_bind.mp rest
    cases eq
    simp only [List.length_cons, ih h]

theorem Transcript.sampleMany_length {hash : Hash} {n : Nat} {xs : List EF}
    {s t : State} (run : (sampleMany hash n).run s = some (xs, t)) : xs.length = n :=
  (mapLength run).trans List.length_range

namespace Whir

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
  | nil => simp [WhirCommitment.oodsConstraints, values]
  | cons x xs ih =>
    cases answers with
    | nil => simp [WhirCommitment.oodsConstraints, values]
    | cons y ys =>
      change (y :: values (WhirCommitment.oodsConstraints ⟨n, [], xs, ys⟩)).length = _
      simp only [List.length_cons, ih]
      omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem verify_sim (hash : Hash) {cfg : WhirConfig} (valid : Schedule cfg) (work : Nat)
    (roots : Roots) (groups : Groups) :
    Sim (verify hash (encodeSchedule cfg) work roots groups)
      (verifyWhirMany (hashK hash) cfg work roots.list groups.list) := by
  unfold verify beginThree verifyWhirMany
  simp only [bind_assoc, pure_bind]
  apply Sim.requireLeft
  intro hc
  simp only [Bool.and_eq_true, bne_iff_ne] at hc
  have ho : 0 < cfg.commitmentOodSamples := Nat.pos_of_ne_zero hc.2
  apply Sim.requireRight (decide_eq_true (Nat.le_of_lt valid.size))
  apply Sim.requireRight
  · simp [valid.next, valid.positive, valid.rounds]
  apply Sim.requireRight
  · simp [Three.list, ho]
  apply Sim.requireLeft
  intro hg
  apply Sim.requireRight
  · exact List.all_eq_true.mpr fun _ hx => group_valid _ (List.all_eq_true.mp hg _ hx)
  apply duplex_sim.bind
  intro _
  apply (sample_sim hash).bind
  intro gamma
  apply (readExtension_sim 6).bind
  intro cross
  apply (grinding_sim _ _).bind
  intro _
  apply duplex_sim.bind
  intro _
  apply (sample_sim hash).bind
  intro lambda
  apply duplex_sim.bind
  intro _
  apply (sampleMany_sim _ _).bind'
  intro s points u hp
  apply (readExtension_sim _).bind'
  intro t answers v ha
  apply duplex_sim.bind
  intro _
  apply (sample_sim hash).bind
  intro theta
  let ood := WhirCommitment.oodsConstraints ⟨cfg.numVariables, [], points, answers⟩
  let initial : Initial := ⟨gamma, lambda, theta, ood,
    firstClaim cfg.commitmentOodSamples groups answers cross gamma lambda theta⟩
  have hood : (values ood).length = cfg.commitmentOodSamples := by
    unfold ood
    rw [ood_count, readExtension_length ha, sampleMany_length hp, Nat.min_self]
    rfl
  rw [claims_eq groups (readExtension_length ha)]
  exact rounds_sim hash valid roots groups initial hood

end Whir

end ZkSolidity
