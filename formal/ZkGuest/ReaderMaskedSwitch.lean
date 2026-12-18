module

public import ZkGuest.ReaderMaskedSwitchValues
public import ZkGuest.ReaderMaskedRead
public import ZkGuest.ReaderGrinding

@[expose] public section

/-! A switch consumes 32 scalar cells and its authenticated paths. The continuation receives the new relation and both commitments. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fs mid dst : F} {b c d : Bool} {k : ℕ} {α β : Type}

theorem WithPaths.start {p : VerifierM Id α} {f : α → VerifierM Id β} {x : α} {y : β}
    (h : WithPaths m fs mid b c 0 p x) (g : WithPaths m mid dst c d k (f x) y) :
    WithPaths m fs dst b d k (p >>= f) y := by
  simpa only [Nat.zero_add] using h.bind g

namespace Masked

open Whir SaltedSwitch

variable {i : ℕ} {fp : F} {s : ZSt}

theorem switch_bounds (hi : i < stepConfig.nRounds) :
    (stepConfig.rounds.getD i default).oodSamples = 1 ∧
    workCells (bits i) = 8 ∧ height i ≤ 24 ∧ 0 < SaltedSwitch.count i ∧ SaltedSwitch.count i < P ∧ 0 < chunks i ∧
    8 * chunks i = leafWidth
      (if i == 0 then 2 ^ (stepConfig.oracle i).fold else 5 * 2 ^ (stepConfig.oracle i).fold) := by
  change i < 4 at hi
  interval_cases i <;> decide +kernel

def afterSwitch (prev : Relation) (target : EF) (terms : List Term) (mask : List EF) : Relation :=
  { prev with target, terms := prev.terms ++ terms, masks := prev.masks ++ [mask] }

theorem switch_run (zeros : cells m 8 8 = List.replicate 8 0) (hi : i < stepConfig.nRounds)
    (post : SaltedSwitch.Post Poseidon.permute m i fp)
    (claim : s.2.1.target = ef m (cell m (fp + 3)))
    (root : s.2.2 = cells m (cell m (fp + 4)) 8)
    (point : lastN s.2.1.challenges (stepConfig.oracle i).fold =
      efs m (cell m (fp + 5)) (stepConfig.oracle i).fold) :
    let a := fun j => cell m (fp + j)
    ∃ terms mask, Switched m (SaltedSwitch.count i) (stepConfig.oracle (i + 1)).vars s.2.1.challenges.length
        (a 10) (a 11) (a 12) terms mask ∧
      ∀ {α : Type} {k : ℕ} {next : List F → List F → Relation → VerifierM Id α}
        {dst : F} {b : Bool} {out : α}, WithPaths m (a 6) dst false b k (next (cells m (a 8) 8)
          (cells m (a 9) 8) (afterSwitch s.2.1 (ef m (a 7)) terms mask)) out →
        WithPaths m (a 2) dst false b (32 + k) (switchThen stepConfig i s next) out := by
  let a := fun j => cell m (fp + j)
  obtain ⟨ood, cost, bound, positive, small, nonempty, width⟩ := switch_bounds hi
  obtain ⟨both, rho, read, z5, z6, z7, ground, sample, pos, cursor, second, w, vals, p, gen,
    batch, fold, pw, offset, eq⟩ := post
  have paths := paths_of small gen batch
  have result := effects (d := (stepConfig.oracle (i + 1)).vars)
    (skip := s.2.1.challenges.length) (rho := a 10) (answer := a 19) (folds := vals)
    paths pw offset s.2.1.target
  let sw := aggregate (stepConfig.oracle (i + 1)).vars (SaltedSwitch.count i) s.2.1.challenges.length
    s.2.1.target (ef m (a 6 + 8)) (responses m (SaltedSwitch.count i) (height i) (a 10) (a 19) (a 51) vals)
  have newClaim : sw.2.2.1 = ef m (a 7) := result.1.trans (by rw [claim]; exact eq.symm)
  refine ⟨sw.2.1, sw.1, result.2, ?_⟩
  intro α k next dst b out more
  have answer := receive (b := false) (n := 1) (k := 0) rfl read.1
    (by intro j lo hg; interval_cases j; exacts [z5, z6, z7])
  have work := work_span zeros ground
  rw [cost] at work
  unfold height at bound
  have ok : (require (decide ((stepConfig.oracle i).logHeight ≤ 24)) : VerifierM Id Unit) =
      pure () := by rw [decide_eq_true bound]; rfl
  rw [switchThen, ood, root, point, show 32 + k = 16 + (8 + (8 + k)) by omega]
  refine roots both.1 ?_
  refine (squeezeMany (n := 1) (k := 0) zeros rfl rho).withPaths.start ?_
  refine answer.withPaths.bind (work.withPaths.bind ?_)
  simp only [ok, pure_bind]
  refine (indices_span zeros positive sample (height i)).withPaths.start ?_
  refine (folded_paths stepConfig i paths nonempty rfl rfl rfl width fold).withPaths.start ?_
  refine (advanceSpan zeros (pos_duplex _ _ pos) cursor).withPaths.start (squeeze.withPaths.start ?_)
  rw [efs_cons, efs_cons, List.forIn_pure_yield_eq_foldl, pure_bind]
  change WithPaths m (a 6) dst false b k
    (next (cells m (a 8) 8) (cells m (a 8 + 8) 8) (swRel s.2.1 sw)) out
  change a 9 = a 8 + 8 at second
  rw [← second, swRel, newClaim]
  exact more

end Masked

end ZkGuest.Reader
