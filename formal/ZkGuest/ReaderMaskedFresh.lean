module

public import ZkGuest.ReaderMaskedFinalCheck
public import ZkGuest.RevealFresh

@[expose] public section

/-! Both sets of codeword rows are read at identical positions. Replaying the consistency loop consumes no extra transcript cells or openings. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir SaltedBatches

variable {m : Memory} {fp : F} {r : Relation} {α β γ : Type}

theorem zipped_checks (a : ℕ → α) (b : ℕ → β) (c : ℕ → γ) (test : α × β × γ → Bool)
    (xs : List ℕ) (ok : ∀ j ∈ xs, test (a j, b j, c j)) :
    (forIn ((xs.map a).zip ((xs.map b).zip (xs.map c))) PUnit.unit fun x _ => (do
      require (test x)
      pure (ForInStep.yield PUnit.unit) : VerifierM Id (ForInStep PUnit))) =
        (pure PUnit.unit : VerifierM Id PUnit) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.forIn_cons, ok x List.mem_cons_self,
      require, ↓reduceIte, pure_bind]
    exact ih fun j hj => ok j (List.mem_cons_of_mem _ hj)

theorem Paths.at_point {h k n : ℕ} {root leaves sampled pts : F}
    (paths : Paths m h k n root sampled leaves pts) (j : ℕ) (hj : j < n) :
    (twoAdicGenerator h).pow ((cell m (sampled + natToF j)).val % 2 ^ h) =
      cell m (pts + natToF j) := by
  obtain ⟨_, _, _, _, val⟩ := paths j hj
  exact ((F_pow_eq _ _).trans val.symm)

def afterFresh (p : Saved m fp) (r : Relation) :=
  maskChecks stepConfig (p.finalState r) (cells m (slot m fp 326 + 8) 8)
    (blindClaim m fp) (blindScalar m fp) (message m fp) (members m fp Reveals.plan)

theorem fresh_read {p : Saved m fp} {dst : F} {out : List EF}
    (zero : cells m 8 8 = List.replicate 8 0) (h : RevealFresh.Post Poseidon.permute m fp)
    (tail : WithPaths m (slot m fp 1349) dst false false 48 (afterFresh p r) out) :
    WithPaths m (slot m fp 447) dst true false 56 (checksAfterReveals p r) out := by
  obtain ⟨work, sample, old, new, fold, checks⟩ := h
  have paths := paths_of (nq := 13) (by decide) (by decide +kernel) old
  have fresh := paths_of (nq := 13) (by decide) (by decide +kernel) new
  have folded := folded_paths stepConfig 4 paths (by decide) rfl rfl rfl (by decide) fold
  have reads := fresh.read (be := false) (width := 1) (by decide) (by decide)
  have root : (p.finalState r).2.2 = cells m (slot m fp 139) 8 := rfl
  have point : lastN (p.finalState r).2.1.challenges (stepConfig.oracle 4).fold =
      efs m (slot m fp 155) 4 := last_gammas m fp 4 (p.beforeLast r)
  rw [checksAfterReveals, baseChecks, root, show stepConfig.nRounds = 4 from rfl, point]
  refine (work_span zero work).withPaths.bind (k := 48) ?_
  rw [show (require (decide ((stepConfig.oracle 4).logHeight ≤ 24)) : VerifierM Id Unit) =
    pure () from rfl, pure_bind]
  refine (indices_span (n := 13) zero (by decide) sample 17).withPaths.start ?_
  refine folded.withPaths.start (reads.withPaths.start ?_)
  rw [indices, efs, leafRows, zipped_checks, pure_bind]
  · exact tail
  intro j hj
  have lt := List.mem_range.mp hj
  rw [show (stepConfig.oracle 4).logHeight = 17 from rfl, paths.at_point _ lt, natToF_mul,
    show natToF 5 = 5 from rfl]
  have head (a : F) : (leafRow m false 1 a).headD 0 = ef m a := by
    rw [leafRow, ite_eq_right (by decide : ¬false = true), efs_cons]
    rfl
  dsimp only
  rw [head]
  exact beq_iff_eq.mpr (checks j lt)

end ZkGuest.Reader.Masked
