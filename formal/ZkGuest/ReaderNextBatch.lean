module

public import ZkGuest.ReaderWhirLoop
public import ZkGuest.Open

@[expose] public section

/-! After each fold the new commitment answer comes first. The previous target carries coefficient one. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {pt ev qs folds root gamma pw : F} {n vars : ℕ}

def parsedAt (m : Memory) (vars : ℕ) (root pt ev : F) : WhirCommitment :=
  ⟨vars, cells m root 8, efs m pt 1, efs m ev 1⟩

def nextBatch (m : Memory) (vars n : ℕ) (root pt ev qs folds : F) :=
  (parsedAt m vars root pt ev).oodsConstraints ++ answers m qs folds vars n

theorem flat_singletons {α β : Type} (xs : List α) (f : α → β) :
    (xs.flatMap fun x => [f x]) = xs.map f := by
  induction xs <;> simp_all

theorem answer_values :
    flatten (answers m qs folds vars n) = efs m folds n := by
  simp only [flatten, answers, List.flatMap_map, queryStatement, values, List.map_singleton]
  rw [flat_singletons]
  rfl

theorem next_values :
    flatten (nextBatch m vars n root pt ev qs folds) = efs m ev 1 ++ efs m folds n := by
  rw [nextBatch, flatten_append, answer_values, parsedAt, WhirCommitment.oodsConstraints]
  rw [first_ef _ _ 0, first_ef _ _ 0]
  rfl

theorem powers_efs (h : Powers m n gamma pw) : efs m pw n = powers (ef m gamma) n := by
  refine List.map_congr_left fun i hi => ?_
  exact (h i (List.mem_range.mp hi)).trans (EF_pow_eq _ _).symm

theorem next_combination (sum : EF) (h : Powers m (n + 1 + 1) gamma pw) :
    combineWhirConstraints sum (nextBatch m vars n root pt ev qs folds) (ef m gamma) true =
      (sum + (dotSum m false ev (pw + 5) 1 +
        dotSum m false folds (pw + 5 + 5 * natToF 1) n), efs m (pw + 5) (n + 1)) := by
  have vals := next_values (m := m) (vars := vars) (n := n) (root := root)
    (pt := pt) (ev := ev) (qs := qs) (folds := folds)
  have len (p : F) (k : ℕ) : (efs m p k).length = k := by simp [efs]
  unfold flatten values at vals
  unfold combineWhirConstraints
  simp only [vals, List.length_append, len, Nat.add_comm 1 n, ↓reduceIte,
    ← powers_efs h, first_ef m pw (n + 1), List.drop_succ_cons, List.drop_zero]
  rw [Air.dotProduct_append, len, dot_ext, dot_ext, Nat.add_comm n 1, efs_add m (pw + 5) 1 n,
    List.take_left' (len _ 1), List.drop_left' (len _ 1), natToF_mul, show natToF 5 = 5 from rfl]

end ZkGuest.Reader
