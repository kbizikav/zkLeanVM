module

public import ZkGuest.ReaderMaskedRoots
public import ZkGuest.ReaderMaskedSwitchEffect
public import ZkGuest.Replay

@[expose] public section

/-! The switch starts its powers at ν. The single out-of-domain answer reaches one more coefficient than an authenticated row. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir Air

variable {m : Memory} {rho points pw p sample answer folds leaves : F}
  {n h k d skip : ℕ} {nu : EF}

def mix (m : Memory) (n : ℕ) (rho points pw : F) (value : EF → ℕ → EF) :=
  ef m pw * value (ef m rho) (n + 1) +
    Verifier.dotProduct (efs m (pw + 5) n) ((cells m points n).map fun a => value (EF.ofBase a) n)

structure Switched (m : Memory) (n d skip : ℕ) (rho points pw : F) (terms : List Term)
    (mask : List EF) : Prop where
  size : mask.length = n + 1
  weight : ∀ ch, tW terms ch = mix m n rho points pw fun pt _ =>
    eqPoly (expandFromUnivariate pt d) (ch.drop skip)
  dot : ∀ r, Verifier.dotProduct r mask = mix m n rho points pw (maskValue d r)

private theorem sequence_eq (z : EF) (start : EF) (k : ℕ) :
    geometric start z k = (List.range k).map fun i => start * z ^ i := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    rw [geometric, List.range_succ_eq_map, List.map_cons, pow_zero, mul_one, ih, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => by rw [Function.comp_apply, pow_succ', mul_assoc]

theorem stored {a : F} (powers : Powers m (n + 1) a p) (addr : pw = p + 5) :
    geometric (ef m a) (ef m a) n = efs m pw n := by
  rw [sequence_eq, addr]
  refine List.map_congr_left fun i hi => ?_
  have term := powers (i + 1) (Nat.succ_lt_succ (List.mem_range.mp hi))
  rw [Nat.mul_succ, Nat.add_comm _ 5, natToF_add, ← add_assoc, pow_succ'] at term
  exact term.symm

def responses (m : Memory) (n h : ℕ) (rho answer sample folds : F) :=
  swAnswers h (n + 1) n [ef m rho] [ef m answer] (indices m sample h n) (efs m folds n)

theorem responses_values :
    (responses m n h rho answer sample folds).map (·.2.1) = ef m answer :: efs m folds n := by
  have len : (efs m folds n).length = (indices m sample h n).length := by simp [efs, indices]
  simp only [responses, swAnswers, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
    List.map_nil, List.singleton_append, List.map_map]
  exact congrArg _ (List.map_snd_zip len.le)

theorem responses_points {root : F} (paths : Paths m h k n root sample leaves points)
    (value : EF → ℕ → EF) :
    (responses m n h rho answer sample folds).map (fun x => value x.1 x.2.2) =
      value (ef m rho) (n + 1) :: (cells m points n).map fun a => value (EF.ofBase a) n := by
  have len : (indices m sample h n).length = (efs m folds n).length := by simp [efs, indices]
  simp only [responses, swAnswers, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
    List.map_nil, List.singleton_append, List.map_map]
  conv => rhs; rw [← paths.points_eq, ← List.map_fst_zip len.le, List.map_map, List.map_map]
  rfl

def aggregate (d n skip : ℕ) (target nu : EF) (xs : List Answer) : Acc :=
  xs.foldl (swStep d (n + 1) skip nu) (List.replicate (n + 1) 0, [], target, nu)

theorem effects {root a : F} (paths : Paths m h k n root sample leaves points)
    (powers : Powers m (n + 2) a p) (addr : pw = p + 5) (target : EF) :
    let xs := responses m n h rho answer sample folds
    let sw := aggregate d n skip target (ef m a) xs
    sw.2.2.1 = target + (ef m answer * ef m pw + dotSum m false folds (pw + 5) n) ∧
      Switched m n d skip rho points pw sw.2.1 sw.1 := by
  let xs := responses m n h rho answer sample folds
  let init : Acc := (List.replicate (n + 1) 0, [], target, ef m a)
  have slots : ∀ x ∈ xs, x.2.2 ≤ n + 1 := slots_swAnswers (Nat.le_succ _)
  have size : init.1.length = n + 1 := List.length_replicate
  have len : xs.length = n + 1 := by
    rw [← List.length_map (f := fun x : Answer => x.2.1), responses_values]
    simp [efs]
  have weights : geometric init.2.2.2 (ef m a) xs.length = ef m pw :: efs m (pw + 5) n := by
    rw [len, stored powers addr, efs_cons]
  have act := contribution (d := d) (skip := skip) (nu := ef m a) (n := n + 1)
  refine ⟨?_, switch_size xs init size slots, fun ch => ?_, fun r => ?_⟩
  · have val := act (·.2.2.1) (·.2.1) (fun _ _ _ _ => rfl) xs init size slots
    rw [weights, responses_values, dotProduct_cons, mul_comm (ef m pw), ← dot_ext] at val
    exact val
  · let value := fun pt (_ : ℕ) => eqPoly (expandFromUnivariate pt d) (ch.drop skip)
    have val := act (fun s => tW s.2.1 ch) (fun x => value x.1 x.2.2)
      (fun s x _ _ => weight_step ch s x) xs init size slots
    rw [weights, responses_points paths value, dotProduct_cons, show tW init.2.1 ch = 0 from rfl,
      zero_add] at val
    exact val
  · have val := act (fun s => Verifier.dotProduct r s.1) (fun x => maskValue d r x.1 x.2.2)
      (mask_step r) xs init size slots
    rw [weights, responses_points paths (maskValue d r), dotProduct_cons,
      show Verifier.dotProduct r init.1 = 0 from zero_dot r _, zero_add] at val
    exact val

end ZkGuest.Reader.Masked
