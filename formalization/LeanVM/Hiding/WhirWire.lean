module

public import LeanVM.Hiding.PiopWire

@[expose] public section

/-!
# The hiding opening's messages, trees and challenges, in the verifier's order

The opening's disclosure (`Opening.Disclosure`) is sent as `verifyZkWhirP` reads it. The rows of
each tree are put in apart, by the tree's place (`withRows`): the prover has all of them, a view
only those opened. The trees are, in order, the table's (place 0, committed before the argument), the
first masks' (1), then for each switch the next oracle's (2 i + 2) and its masks' (2 i + 3), and
last the fresh code's (2 n + 2) and the blinds' (2 n + 3); so oracle `i` is at `2 i` and the
masks of group `g` at `2 g + 1`. Each sumcheck's constants are restored from the relation the
verifier holds there, and the leaves opened are read, from all the challenges `d` and `rho`.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs LeanVM.ZeroKnowledge
  LeanVM.ZeroKnowledge.Opening

namespace Seg

/-- Indices below `2 ^ bits` (`sampleInRangeP`). -/
def indices (bits n : ℕ) : Seg (List ℕ) :=
  (rates ((n + rate - 1) / rate)).bind fun flat => ret ((flat.take n).map fun x => x.val % 2 ^ bits)

/-- A tree of `2 ^ height` rows of `width` elements, each leaf salted to a multiple of eight. Its
rows are put in apart (`withRows`): here they are empty. -/
def commit (width height : ℕ) : Seg Unit :=
  act (.commit [] (leafWidth width - width) (leafWidth width / 8 - 1) height)

/-- The first `n` of the leaves `js` of each tree in `trees`, a tree after another. -/
def reveal (trees : List ℕ) (n : ℕ) (js : List ℕ) : Seg Unit :=
  ⟨List.replicate (trees.length * n) (.act 0),
   fun _ => trees.flatMap fun t => (List.range n).map fun k => .reveal t (js.getD k 0), fun _ => ()⟩

/-- A masked batch of the opening (`replayBatchP`) on the claim `target`: the mask sum, the
multiplier, the rounds. -/
def opening {n : ℕ} (bits : ℕ) (target : EF) (m : Batch.View n (zkWhirEll - 1)) :
    Seg (EF × List EF) :=
  (sendEFs 1 [m.2]).bind fun _ => ef.bind fun eps =>
    (rounds (zkWhirEll - 1) bits (List.ofFn fun j => List.ofFn (m.1 j)) (eps * target + m.2)).bind
      fun xs => ret (eps, xs)

end Seg

variable {c : WhirConfig}

/-- The relation after the batch of round `i`. -/
def relAfter (d : Draws c) (rho : OOD c) (start : Relation) (v : Prefix c) (i : ℕ) : Relation :=
  ((List.finRange c.nRounds).take i).foldl (replaySwitch d rho v) (replayBatch d v start 0)

/-- How many masks the tree of group `g` holds. -/
def groupSize (c : WhirConfig) (g : ℕ) : ℕ := if g = 0 then (c.oracle 0).fold else 1 + (c.oracle g).fold

/-- What a code switch reads: its OOD points, its indices, its multiplier, its batch's. -/
abbrev SwitchDraws := List EF × List ℕ × EF × EF × List EF

/-- A code switch, round `i` (the loop of `verifyZkWhirP`). -/
def Seg.switch (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation)
    (i : Switch c) : Seg SwitchDraws :=
  let old := c.oracle i.val
  let new := c.oracle (i.val + 1)
  let params := c.rounds.getD i.val default
  (commit (5 * 2 ^ new.fold) new.logHeight).bind fun _ =>
  (commit (5 * groupSize c (i.val + 1)) c.maskLogDomain).bind fun _ =>
  (efs params.oodSamples).bind fun rhos =>
  (sendEFs params.oodSamples (List.ofFn (v.pre.answers i))).bind fun _ =>
  (grind params.queryPowBits).bind fun _ =>
  (indices old.logHeight old.randomness).bind fun idx =>
  (reveal [2 * i.val] old.randomness (List.ofFn (d.positions.oracle i.castSucc))).bind fun _ =>
  (act .dup).bind fun _ => ef.bind fun nu =>
  (opening (c.rounds.getD (i.val + 1) default).foldingPowBits
    (switchRel d rho v.pre (relAfter d rho start v.pre i.val) i).target (v.pre.batches i.succ)).bind
    fun b => ret (rhos, idx, nu, b.1, b.2)

/-- What the opening reads. -/
structure WhirDraws where
  alpha : EF
  first : EF × List EF
  switches : List SwitchDraws
  gamma : EF
  positions : List ℕ
  combination : EF
  maskPositions : List ℕ
  finalPoint : List EF

/-- The claim the last sumcheck starts from. -/
def messageClaim (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation) : EF :=
  let rel := relation d rho start v.pre
  (List.zip (List.ofFn v.reveals) rel.masks).foldl
    (fun claim (reveal, covector) => claim - dotProduct reveal covector)
    (v.blindClaim + d.gamma * rel.target)

/-- The opening (`verifyZkWhirP`) after the table's tree. -/
def Seg.whir (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation)
    : Seg WhirDraws :=
  let n := c.nRounds
  let last := c.oracle n
  (act .dup).bind fun _ => ef.bind fun alpha =>
  (commit (5 * groupSize c 0) c.maskLogDomain).bind fun _ =>
  (opening (c.rounds.getD 0 default).foldingPowBits start.target (v.pre.batches 0)).bind fun first =>
  (seq ((List.finRange n).map (switch v d rho start))).bind fun switches =>
  (commit 5 last.logHeight).bind fun _ =>
  (commit (5 * (sources c).length) c.maskLogDomain).bind fun _ =>
  (sendEFs 1 [v.blindClaim]).bind fun _ => ef.bind fun gamma =>
  (sendEFs (2 ^ Base.finalVars c + last.randomness) v.message).bind fun _ =>
  (seq (List.ofFn fun m : Mask c =>
    sendEFs (((sources c).get m).length + c.maskQueries) (v.reveals m))).bind fun _ =>
  (grind (c.rounds.getD n default).queryPowBits).bind fun _ =>
  (indices last.logHeight last.randomness).bind fun positions =>
  (reveal [2 * n, 2 * n + 2] last.randomness (List.ofFn (d.positions.oracle (Fin.last _)))).bind fun _ =>
  (act .dup).bind fun _ => ef.bind fun combination => (act .dup).bind fun _ =>
  (indices c.maskLogDomain c.maskQueries).bind fun maskPositions =>
  (reveal ((List.range (n + 1)).map (2 * · + 1) ++ [2 * n + 3]) c.maskQueries
    (List.ofFn d.positions.masks)).bind
    fun _ =>
  (rounds 2 0 (List.ofFn fun j => List.ofFn (v.finalRounds j)) (messageClaim v d rho start)).bind
    fun finalPoint =>
  ret ⟨alpha, first, switches, gamma, positions, combination, maskPositions, finalPoint⟩

theorem full_indices (bits n : ℕ) : Full (Seg.indices bits n) :=
  (full_rates _).bind' (fun _ => rfl) fun _ => full_ret _

theorem full_commit (width height : ℕ) : Full (Seg.commit width height) := full_act _

/-- Moves that read no challenge, each on its slot. -/
theorem full_fixed : ∀ (ms : List Move), Full ⟨ms.map (fun x => .act x.cost), fun _ => ms, fun _ => ()⟩
  | [] => full_ret ()
  | x :: ms => ⟨.inr ⟨x, rfl, fun _ => rfl, (full_fixed ms).1⟩,
      fun R => by simpa [acts] using (full_fixed ms).2 R⟩

theorem full_reveal (trees : List ℕ) (n : ℕ) (js : List ℕ) : Full (Seg.reveal trees n js) := by
  have h := full_fixed (trees.flatMap fun t => (List.range n).map fun k => .reveal t (js.getD k 0))
  have e : (trees.flatMap fun t => (List.range n).map fun k => Move.reveal t (js.getD k 0)).map
      (fun x => Slot.act x.cost) = List.replicate (trees.length * n) (.act 0) := by
    rw [List.eq_replicate_iff]
    refine ⟨?_, ?_⟩
    · simp [List.length_flatMap, List.sum_replicate]
    · simp only [List.mem_map, List.mem_flatMap, List.mem_range]
      rintro b ⟨_, ⟨t, -, k, -, rfl⟩, rfl⟩; rfl
  rw [e] at h
  exact h

theorem full_opening {n : ℕ} (bits : ℕ) (target : EF) (m : Batch.View n (zkWhirEll - 1)) :
    Full (Seg.opening bits target m) :=
  (full_sendEFs _ _).bind' (fun _ => rfl) fun _ =>
    full_ef.bind' (fun _ => by simp only [Seg.bind, rounds_pat _ _ _ _ 0]; rfl) fun _ =>
      (full_rounds _ _ _ _).bind' (fun _ => rfl) fun _ => full_ret _

theorem full_switch (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation)
    (i : Switch c) : Full (Seg.switch v d rho start i) := by
  unfold Seg.switch
  refine (full_commit _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_commit _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_efs _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_sendEFs _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_grind _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_indices _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_reveal _ _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_act _).bind' (fun _ => rfl) fun _ => ?_
  refine full_ef.bind' (fun _ => rfl) fun _ => ?_
  exact (full_opening _ _ _).bind' (fun _ => rfl) fun _ => full_ret _

theorem full_whir (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation) :
    Full (Seg.whir v d rho start) := by
  unfold Seg.whir
  refine (full_act _).bind' (fun _ => rfl) fun _ => ?_
  refine full_ef.bind' (fun _ => rfl) fun _ => ?_
  refine (full_commit _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_opening _ _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_seq _ ?_).bind' (fun _ => rfl) fun _ => ?_
  · simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact full_switch _ _ _ _ _
  refine (full_commit _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_commit _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_sendEFs _ _).bind' (fun _ => rfl) fun _ => ?_
  refine full_ef.bind' (fun _ => rfl) fun _ => ?_
  refine (full_sendEFs _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_seq _ ?_).bind' (fun _ => rfl) fun _ => ?_
  · simp only [List.mem_ofFn]; rintro _ ⟨m, rfl⟩; exact full_sendEFs _ _
  refine (full_grind _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_indices _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_reveal _ _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_act _).bind' (fun _ => rfl) fun _ => ?_
  refine full_ef.bind' (fun _ => rfl) fun _ => ?_
  refine (full_act _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_indices _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_reveal _ _ _).bind' (fun _ => rfl) fun _ => ?_
  exact (full_rounds _ _ _ _).bind' (fun _ => rfl) fun _ => full_ret _

theorem same_reveal (trees : List ℕ) (n : ℕ) (js js' : List ℕ) :
    Same (Seg.reveal trees n js) (Seg.reveal trees n js') := ⟨rfl, rfl⟩

theorem same_opening {n : ℕ} (bits : ℕ) (target target' : EF) (m m' : Batch.View n (zkWhirEll - 1)) :
    Same (Seg.opening bits target m) (Seg.opening bits target' m') :=
  (same_send _ _ _).bind fun _ => (Same.refl _).bind fun _ =>
    (same_rounds _ _ _ _ _ _ (by simp)).bind fun _ => Same.refl _

theorem same_switch (v v' : Disclosure c) (d d' : Draws c) (rho rho' : OOD c)
    (start start' : Relation) (i : Switch c) :
    Same (Seg.switch v d rho start i) (Seg.switch v' d' rho' start' i) := by
  unfold Seg.switch
  exact (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (same_send _ _ _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (same_reveal _ _ _ _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (same_opening _ _ _ _ _).bind fun _ => Same.refl _

theorem same_whir (v v' : Disclosure c) (d d' : Draws c) (rho rho' : OOD c)
    (start start' : Relation) : Same (Seg.whir v d rho start) (Seg.whir v' d' rho' start') := by
  unfold Seg.whir
  refine (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (same_opening _ _ _ _ _).bind fun _ => (same_seq _ _ ?_).bind fun _ => ?_
  · simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun i _ => same_switch _ _ _ _ _ _ _ _ _
  refine (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (same_send _ _ _).bind fun _ =>
    (Same.refl _).bind fun _ => (same_send _ _ _).bind fun _ => (same_seq _ _ ?_).bind fun _ => ?_
  · rw [List.forall₂_iff_get]
    exact ⟨by simp, fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_ofFn]; exact same_send _ _ _⟩
  exact (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (same_reveal _ _ _ _).bind fun _ =>
    (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (Same.refl _).bind fun _ => (same_reveal _ _ _ _).bind fun _ =>
    (same_rounds _ _ _ _ _ _ (by simp)).bind fun _ => Same.refl _

end LeanVM.Hiding
