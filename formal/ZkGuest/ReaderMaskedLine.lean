module

public import ZkGuest.ReaderMaskedForms
public import ZkGuest.ReaderBytecode
public import ZkLeanVM.Whir.Sums
public import ZkGuest.MaskedTop

@[expose] public section

/-! The line image has a positive linear term. The guest stores its negative, using the same ordered powers as the verifier. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open MaskedLayer (atPad)

variable {m : Memory} {p t a v c : F} {d : ℕ}

theorem pad_at (m : Memory) (a : F) (i j : ℕ) :
    pad m a (i + j) = ef m (atPad a i + natToF (5 * j)) := by
  rw [pad, atPad, Nat.mul_add, natToF_add, add_assoc]

theorem image (pows : Powers m (d + 1) t p) (c a v : F)
    (i j n : ℕ) (f : List EF → EF) :
    Form (pad m a) (lineForms i j d f (efs m c d) (ef m t) (efs m v n)).2
      (f (efs m v n) - dotSum m false c (p + 5) d)
      (0 - dotSum m false (atPad a j) (p + 5) d) := by
  have h : (powers (ef m t) (d + 1)).drop 1 = efs m (p + 5) d := by
    rw [← powers_efs pows, efs_cons]
    rfl
  have hw : ((efs m (p + 5) d).zipIdx.map (fun x => x.1 * pad m a (j + x.2))).sum =
      Verifier.dotProduct (efs m (p + 5) d) (efs m (atPad a j) d) := by
    rw [Verifier.dotProduct, sum_eq, efs, efs, zipIdx_map_range, List.zipWith_map, List.zipWith_self]
    exact congrArg List.sum (List.map_congr_left fun k _ => by simp only [pad_at])
  rw [dot_ext, dot_ext, Whir.dotProduct_comm _ (efs m c d)]
  constructor
  · simp only [lineForms, h]
  · simp only [padEval, lineForms, h, List.map_map, Function.comp_def, hw]
    ring

def lineRead (n d : ℕ) : VerifierM Id (List EF × EF × List EF) := do
  let sent ← nextEFs Poseidon.permute d
  let r ← sampleEF Poseidon.permute
  let values ← nextEFs Poseidon.permute n
  pure (sent, r, values)

theorem line_run (n d : ℕ) (f : List EF → EF) (l : Ledger) :
    (line (m := Id) Poseidon.permute n d f).run l =
      (lineRead n d >>= fun h => pure
        (lineForms l.next (l.next + n) d f h.1 h.2.1 h.2.2, { l with next := l.next + n + d })) := by
  simp only [line, alloc, StateT.run_bind, StateT.run_modifyGet, StateT.run_monadLift,
    StateT.run_pure, bind_assoc, pure_bind]
  rfl

def value (i : ℕ) (r v : EF) : Affine := ⟨v, [(i, 0 - r)]⟩

theorem value_form (a : F) (i : ℕ) (r x : EF) :
    Form (pad m a) (value i r x) x (r * pad m a i) := by
  refine ⟨rfl, ?_⟩
  simp only [padEval, value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

def values (i : ℕ) (r : EF) (v : List EF) : List Affine :=
  v.zipIdx.map fun x => value (i + x.2) r x.1

theorem values_append (i : ℕ) (r : EF) (xs ys : List EF) :
    values i r (xs ++ ys) = values i r xs ++ values (i + xs.length) r ys := by
  simp only [values, List.zipIdx_append, List.map_append, Nat.zero_add]
  congr 1
  apply List.ext_getElem <;> simp [add_assoc]

theorem constant_combine (l : List (EF × Affine)) :
    (Affine.combine l).constant = (l.map fun x => x.1 * x.2.constant).sum := by
  have h (x : Affine) : padEval (fun _ => 0) x = x.constant := by
    simp [padEval]
  rw [← h, padEval_combine]
  simp only [h]

private theorem dot_sub (r : EF) (xs ys zs : List EF) (len : ys.length = zs.length) :
    Verifier.dotProduct xs (List.zipWith (fun y z => y - r * z) ys zs) =
      Verifier.dotProduct xs ys - r * Verifier.dotProduct xs zs := by
  induction xs generalizing ys zs with
  | nil => simp [Air.dotProduct_nil_left]
  | cons x xs ih =>
    cases ys <;> cases zs <;> simp only [List.length_nil, List.length_cons] at len
    · simp [Air.dotProduct_nil_right]
    · omega
    · omega
    · rw [List.zipWith_cons_cons, Air.dotProduct_cons, Air.dotProduct_cons,
        Air.dotProduct_cons, ih _ _ (by omega)]
      ring

theorem values_form (a v w : F) (i n : ℕ) (r : EF) :
    Form (pad m a) (Affine.combine ((efs m w n).zip (values i r (efs m v n))))
      (dotSum m false v w n) (r * dotSum m false (atPad a i) w n) := by
  rw [dot_ext, dot_ext]
  constructor
  · rw [constant_combine, sum_zip_left Affine.constant]
    simp only [values, efs, zipIdx_map_range, List.map_map, Function.comp_def, value]
  · have h : (values i r (efs m v n)).map (padEval (pad m a)) =
        List.zipWith (fun x y => x - r * y) (efs m v n) (efs m (atPad a i) n) := by
      rw [values, efs, zipIdx_map_range, List.map_map, efs, List.zipWith_map, List.zipWith_self]
      refine List.map_congr_left fun k _ => ?_
      rw [Function.comp_apply, (value_form _ _ _ _).2, pad_at]
    rw [padEval_combine, sum_zip_left (padEval (pad m a)), h, dot_sub _ _ _ _ (by simp [efs])]

end ZkGuest.Reader.Masked
