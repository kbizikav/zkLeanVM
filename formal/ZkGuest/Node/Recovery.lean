module

public import ZkGuest.Node.Prover
public import ZkLeanVM.Extract.Recovery

@[expose] public section

/-! Stronger row agreement pins down the exact execution on each side,
including the two reader frames used to select the child commitments. -/

namespace ZkGuest.Node

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Extract ZkLeanVM.Terminal
open ZkGuest.Recursion

private theorem extracts_iff {b : TInput} {hashes : HLog} {prior : Edges} {v : OneLevel}
    (valid : v.Valid b) :
    extractOneLevel b hashes prior = some v ↔
      extractParent b hashes = some v.parent ∧
      ∀ j, extractChild (indexEdges prior.reverse) v.parent j = some (v.children j) := by
  constructor
  · exact fun hit => (extractOneLevel_valid hit).2
  rintro ⟨root, child⟩
  obtain ⟨w, hit, same⟩ := extractOneLevel_of_children root
    (fun j => ⟨_, child j, (valid.2 j).2⟩)
  have sides : w.children = v.children := by
    funext j
    have selected := (extractOneLevel_valid hit).2.2 j
    rw [same, child] at selected
    exact (Option.some.inj selected).symm
  have eq : w = v := by cases v; cases w; congr
  exact eq ▸ hit

theorem recover_one_level {q : ℕ} {a : Observation q} {hashes : HLog} {w v : OneLevel}
    (parent : Committed vectorConfig 14932883 17 a.1.1.proof.transcript
      (HashLog.word (HashLog.index hashes)) w.parent)
    (children : ∀ j, Committed Reader.liftConfig 6748814 17 (liftPrefix w.parent j)
      (Reader.liftWord (indexEdges a.2.edges.reverse)) (w.children j)) :
    (attach a hashes).2 = some v ↔ v = w ∧ v.Sound a.1.1 := by
  rw [attach_iff]
  refine and_congr_left fun sound => ?_
  rw [extracts_iff sound.1]
  have root : extractParent a.1.1 hashes = some v.parent ↔ v.parent = w.parent := by
    have claims := (readClaims_iff _ _ _).mpr sound.2.1.input
    simp only [extractParent, sound.1.1.1.2.1, beq_self_eq_true, claims, Option.isSome_some,
      Bool.and_self, ↓reduceIte, decodeParent_eq, terminalExecution, terminalCandidates_eq]
    exact recover_plain Decoder.reference node_checks (by decide +kernel) (by decide +kernel)
      parent fun steps => (checkRegion_iff ..).mpr ⟨steps, sound.1.1⟩
  rw [root]
  have eq : v = w ↔ v.parent = w.parent ∧ ∀ j, v.children j = w.children j := by
    cases v; cases w; simp [funext_iff]
  rw [eq]
  refine and_congr_right fun same => forall_congr' fun j => ?_
  rw [extractChild, decodeLift_eq, Reader.extractLift]
  have src := children j
  rw [← same] at src
  exact recover_plain Decoder.reference Reader.lift_checks (by decide +kernel) (by decide +kernel)
    src fun steps => (verify_iff ..).mpr ⟨steps, (sound.1.2 j).1⟩

end ZkGuest.Node
