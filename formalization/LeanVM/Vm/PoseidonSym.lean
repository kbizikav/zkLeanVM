module

public import LeanVM.Vm.PoseidonRounds

@[expose] public section

/-!
# The partial rounds on the sparse factors are the partial rounds

The Poseidon table runs the twenty partial rounds on sparse factors of the MDS matrix, with
constants carried through them. That this is the twenty rounds of the permutation is an identity
between two affine maps of the state before the rounds and the twenty cubes, once each cube is a
variable. Both are run on forms in these 36 variables and a constant (`PSym`), the kernel checks
that the two runs end at the same forms and that before each round the element cubed is the
same (`PSym.check_init`), and a form's value is what the table, and the permutation, compute
(`PSym.rep_run`).

So the sparse state before a round has the dense state's first element, with the round's
constant (`Pos.sp_head`), and after the last round it is the dense state (`Pos.sp_last`).
-/

namespace LeanVM.Vm

open LeanVMStatement LeanVMStatement.Verifier LeanVMStatement.Verifier.PoseidonAir LeanVM.Logup Finset

theorem getD_map_range' {α : Type} (G : ℕ → α) (d : α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map G).getD k d = G k := by
  simp [List.getD, hk]

theorem getD_map_of_lt {α β : Type} (g : α → β) (l : List α) (d : β) (d' : α) {i : ℕ}
    (hi : i < l.length) : (l.map g).getD i d = g (l.getD i d') := by
  simp [List.getD, hi]

theorem zipWith_getD {α : Type} (g : α → α → α) (d : α) {a b : List α} {k : ℕ}
    (ha : k < a.length) (hb : k < b.length) :
    (List.zipWith g a b).getD k d = g (a.getD k d) (b.getD k d) := by
  simp [List.getD, ha, hb]

theorem getD_drop_one {α : Type} (l : List α) (k : ℕ) (d : α) :
    (l.drop 1).getD k d = l.getD (k + 1) d := by
  cases l <;> rfl

theorem nat_sum_map_range (g : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem cast_mod (n : ℕ) : ((n % P : ℕ) : EF) = (n : EF) := by
  conv_rhs => rw [← Nat.mod_add_div n P]
  push_cast
  rw [CharP.cast_eq_zero EF P]
  ring

theorem row_getD (c : List ℕ) (j : ℕ) : (row c).getD j 0 = (c.getD j 0 : EF) := by
  rw [← const_eq]
  exact List.getD_map (l := c) (d := 0) (n := j) const

theorem row_length (c : List ℕ) : (row c).length = c.length := by simp [row]

/-! ## Forms in 36 variables and a constant -/

namespace PSym

/-- The variable `v`; variable 36 stands for 1. -/
def var (v : ℕ) : List ℕ := (List.range 37).map fun u => if u = v then 1 else 0

/-- `a x + y`. -/
def axpy (a : ℕ) (x y : List ℕ) : List ℕ :=
  (List.range 37).map fun v => (a * x.getD v 0 + y.getD v 0) % P

/-- The combination of 16 forms with the coefficients `c`. -/
def lc (c : List ℕ) (fs : List (List ℕ)) : List ℕ :=
  (List.range 37).map fun v =>
    ((List.range 16).map fun j => c.getD j 0 * (fs.getD j []).getD v 0).sum % P

/-- A form's value. -/
def eval (env : ℕ → EF) (a : List ℕ) : EF := ∑ v ∈ range 37, (a.getD v 0 : EF) * env v

theorem eval_var (env : ℕ → EF) {v : ℕ} (hv : v < 37) : eval env (var v) = env v := by
  unfold eval var
  rw [sum_congr rfl fun u hu => by rw [getD_map_range' _ _ (mem_range.mp hu)]]
  simp [hv]

theorem eval_axpy (env : ℕ → EF) (a : ℕ) (x y : List ℕ) :
    eval env (axpy a x y) = (a : EF) * eval env x + eval env y := by
  unfold eval axpy
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [getD_map_range' _ _ (mem_range.mp hv), cast_mod]
  push_cast
  ring

theorem eval_lc (env : ℕ → EF) (c : List ℕ) (fs : List (List ℕ)) :
    eval env (lc c fs) = ∑ j ∈ range 16, (c.getD j 0 : EF) * eval env (fs.getD j []) := by
  have key : ∀ v ∈ range 37, ((lc c fs).getD v 0 : EF)
      = ∑ j ∈ range 16, (c.getD j 0 : EF) * ((fs.getD j []).getD v 0 : EF) := fun v hv => by
    rw [lc, getD_map_range' _ _ (mem_range.mp hv), cast_mod, nat_sum_map_range, Nat.cast_sum]
    push_cast
    rfl
  unfold eval
  rw [sum_congr rfl fun v hv => by rw [key v hv, sum_mul], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-! ## The two runs -/

/-- Row `i` of the MDS matrix. -/
def mrow (i : ℕ) : List ℕ :=
  (List.range 16).map fun j => Poseidon.mdsColumn[(i + 16 - j) % 16]!

/-- A partial round of the permutation, its cube the variable `16 + r`. -/
def denseStep (r : ℕ) (D : List (List ℕ)) : List (List ℕ) :=
  (List.range 16).map fun i => lc (mrow i)
    (var (16 + r) :: (List.range 15).map fun k =>
      axpy (Poseidon.roundConstants[16 * (r + 4) + (k + 1)]!) (var 36) (D.getD (k + 1) []))

/-- The cube of round `r`, with the round's constant. -/
def fr (r : ℕ) : List ℕ :=
  if r < 19 then axpy (sparseScalarRoundConstants.getD r 0) (var 36) (var (16 + r))
  else var (16 + r)

/-- A partial round on the sparse factors. -/
def sparseStep (r : ℕ) (T : List (List ℕ)) : List (List ℕ) :=
  lc (sparseFirstRow.getD r []) (fr r :: (List.range 15).map fun k => T.getD (k + 1) []) ::
    (List.range 15).map fun k => axpy ((sparseV.getD r []).getD k 0) (fr r) (T.getD (k + 1) [])

/-- The round, and the two runs' states. -/
abbrev State : Type := ℕ × List (List ℕ) × List (List ℕ)

def step (p : State) : State := (p.1 + 1, denseStep p.1 p.2.1, sparseStep p.1 p.2.2)

def init : State :=
  (0, (List.range 16).map var,
    (List.range 16).map fun i => lc (sparseMI.getD i [])
      ((List.range 16).map fun j => axpy (sparseFirstRoundConstants.getD j 0) (var 36) (var j)))

/-- Before a round, the element the sparse run cubes is the dense run's, with its constant. -/
def headOk (p : State) : Bool :=
  p.2.2.getD 0 [] == axpy (Poseidon.roundConstants[16 * (p.1 + 4)]!) (var 36) (p.2.1.getD 0 [])

/-- `headOk` before each of `n` rounds, and the same states after them. -/
def check : ℕ → State → Bool
  | 0, p => p.2.2 == p.2.1
  | n + 1, p => headOk p && check n (step p)

theorem check_spec : ∀ (n : ℕ) (p : State), check n p = true →
    (∀ k < n, headOk (step^[k] p) = true) ∧ (step^[n] p).2.2 = (step^[n] p).2.1
  | 0, p, h => ⟨nofun, by simpa [check] using h⟩
  | n + 1, p, h => by
    rw [check, Bool.and_eq_true] at h
    obtain ⟨a, b⟩ := check_spec n (step p) h.2
    refine ⟨fun k hk => ?_, by rw [Function.iterate_succ_apply]; exact b⟩
    rcases k with _ | k
    · exact h.1
    · rw [Function.iterate_succ_apply]
      exact a k (by omega)

/-- **The two runs agree**, by the kernel's computation. -/
theorem check_init : check 20 init = true := by decide +kernel

end PSym

/-! ## What the forms stand for -/

namespace Pos

open PSym

/-- The variables' values on a row: the state before the partial rounds, each round's cube
column, and 1. -/
def env (f : List EF) (v : ℕ) : EF :=
  if v < 16 then (blk f 2).getD v 0 else if v < 36 then f.getD (58 + (v - 16)) 0 else 1

theorem env_lt {f : List EF} {v : ℕ} (hv : v < 16) : env f v = (blk f 2).getD v 0 := by
  simp [env, hv]

theorem env_cube {f : List EF} {r : ℕ} (hr : r < 20) : env f (16 + r) = f.getD (58 + r) 0 := by
  have h1 : ¬ 16 + r < 16 := by omega
  have h2 : 16 + r < 36 := by omega
  simp [env, h1, h2]

theorem env_one (f : List EF) : env f 36 = 1 := by simp [env]

/-- A partial round of the permutation, its cube given. -/
def prE (s : List EF) (round : ℕ) (y : EF) : List EF :=
  mds (y :: (List.range 15).map fun k =>
    s.getD (k + 1) 0 + const (Poseidon.roundConstants[16 * round + (k + 1)]!))

/-- The permutation's state before partial round `r`, each cube the row's column. -/
def dn (f : List EF) : ℕ → List EF :=
  iter (fun r s => prE s (r + 4) (f.getD (58 + r) 0)) (blk f 2)

theorem mds_getD (s : List EF) {i : ℕ} (hi : i < 16) :
    (mds s).getD i 0 = ∑ j ∈ range 16, ((mrow i).getD j 0 : EF) * s.getD j 0 := by
  rw [mds, getD_map_range' _ _ hi, sum_eq, sum_map_range]
  refine sum_congr rfl fun j hj => ?_
  rw [mrow, getD_map_range' _ _ (mem_range.mp hj), const_eq]

/-- The 16 forms `S` have the values `s`. -/
def Rep (env : ℕ → EF) (S : List (List ℕ)) (s : List EF) : Prop :=
  ∀ i < 16, s.getD i 0 = eval env (S.getD i [])

theorem rep_dense {f : List EF} {r : ℕ} (hr : r < 20) {D : List (List ℕ)} {s : List EF}
    (h : Rep (env f) D s) :
    Rep (env f) (denseStep r D) (prE s (r + 4) (f.getD (58 + r) 0)) := by
  intro i hi
  rw [prE, mds_getD _ hi, denseStep, getD_map_range' _ _ hi, eval_lc]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rcases j with _ | k
  · rw [List.getD_cons_zero, List.getD_cons_zero, eval_var _ (by omega), env_cube hr]
  · have hk : k < 15 := by omega
    rw [List.getD_cons_succ, List.getD_cons_succ, getD_map_range' _ _ hk,
      getD_map_range' _ _ hk, eval_axpy, eval_var _ (by norm_num), env_one,
      ← h (k + 1) (by omega), const_eq]
    ring

theorem eval_fr {f : List EF} {r : ℕ} (hr : r < 20) : eval (env f) (fr r) = first f r := by
  unfold fr first
  split_ifs
  · rw [eval_axpy, eval_var _ (by norm_num), env_one, eval_var _ (by omega), env_cube hr,
      mul_one, const_eq, add_comm]
  · rw [eval_var _ (by omega), env_cube hr]

theorem sparse_lengths : ∀ r < 20, (sparseFirstRow.getD r []).length = 16
    ∧ (sparseV.getD r []).length = 16 := by decide

theorem rep_sparse {f : List EF} {r : ℕ} (hr : r < 20) {T : List (List ℕ)} {t : List EF}
    (hl : t.length = 16) (h : Rep (env f) T t) :
    Rep (env f) (sparseStep r T) (spStep f r t) ∧ (spStep f r t).length = 16 := by
  obtain ⟨l1, l2⟩ := sparse_lengths r hr
  refine ⟨fun i hi => ?_, by
    rw [spStep, List.length_cons, List.length_zipWith, List.length_drop, hl, row_length, l2]
    decide⟩
  rcases i with _ | k
  · rw [spStep, List.getD_cons_zero, sparseStep, List.getD_cons_zero,
      Air.dotProduct_eq_sum_range _ _ 16 (by rw [row_length, l1]), sum_map_range, eval_lc]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [row_getD, mul_comm]
    rcases j with _ | k
    · rw [List.getD_cons_zero, List.getD_cons_zero, eval_fr hr]
    · have hk : k < 15 := by omega
      rw [List.getD_cons_succ, List.getD_cons_succ, getD_map_range' _ _ hk, getD_drop_one,
        h (k + 1) (by omega)]
  · have hk : k < 15 := by omega
    rw [spStep, List.getD_cons_succ, sparseStep, List.getD_cons_succ,
      zipWith_getD _ _ (by rw [List.length_drop]; omega) (by rw [row_length]; omega),
      getD_map_range' _ _ hk, eval_axpy, eval_fr hr, getD_drop_one, row_getD,
      h (k + 1) (by omega)]
    ring

theorem sparseMI_lengths : sparseMI.length = 16 ∧ sparseFirstRoundConstants.length = 16
    ∧ ∀ i < 16, (sparseMI.getD i []).length = 16 := by decide

theorem blk_two_length (f : List EF) : (blk f 2).length = 16 := by
  show (slice f 42 16).length = 16
  simp [slice]

/-- **What the two runs' forms stand for**: after `k` rounds, the permutation's state and the
sparse one. -/
theorem rep_run (f : List EF) : ∀ k ≤ 20, (step^[k] init).1 = k
    ∧ Rep (env f) (step^[k] init).2.1 (dn f k) ∧ Rep (env f) (step^[k] init).2.2 (sp f k)
    ∧ (sp f k).length = 16
  | 0, _ => by
    obtain ⟨m1, m2, m3⟩ := sparseMI_lengths
    refine ⟨rfl, fun i hi => ?_, fun i hi => ?_, by simp [sp, iter, spInit, m1]⟩
    · show (blk f 2).getD i 0 = eval (env f) (((List.range 16).map var).getD i [])
      rw [getD_map_range' _ _ hi, eval_var _ (by omega), env_lt hi]
    · show (spInit (blk f 2)).getD i 0 = eval (env f) (((List.range 16).map fun i =>
        lc (sparseMI.getD i []) ((List.range 16).map fun j =>
          axpy (sparseFirstRoundConstants.getD j 0) (var 36) (var j))).getD i [])
      rw [getD_map_range' _ _ hi, eval_lc, spInit,
        getD_map_of_lt _ _ _ [] (by rw [m1]; exact hi),
        Air.dotProduct_eq_sum_range _ _ 16 (by rw [row_length, m3 i hi]), sum_map_range]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [row_getD, mul_comm, zipWith_getD _ _ (by rw [blk_two_length]; exact hj')
        (by rw [row_length, m2]; exact hj'), row_getD, getD_map_range' _ _ hj', eval_axpy,
        eval_var _ (by norm_num), env_one, eval_var _ (by omega), env_lt hj']
      ring
  | k + 1, hk => by
    obtain ⟨e, hD, hT, hl⟩ := rep_run f k (by omega)
    rw [Function.iterate_succ_apply']
    have hs := rep_sparse (f := f) (r := k) (by omega) hl hT
    refine ⟨by show (step^[k] init).1 + 1 = k + 1; rw [e], ?_, ?_, hs.2⟩
    · show Rep (env f) (denseStep (step^[k] init).1 (step^[k] init).2.1) _
      rw [e]
      exact rep_dense (by omega) hD
    · show Rep (env f) (sparseStep (step^[k] init).1 (step^[k] init).2.2) _
      rw [e]
      exact hs.1

/-- **Before a partial round, the element the table cubes is the permutation's.** -/
theorem sp_head (f : List EF) {r : ℕ} (hr : r < 20) :
    (sp f r).getD 0 0 = (dn f r).getD 0 0 + const (Poseidon.roundConstants[16 * (r + 4)]!) := by
  obtain ⟨e, hD, hT, -⟩ := rep_run f r (by omega)
  have h := (check_spec 20 init check_init).1 r hr
  rw [headOk, beq_iff_eq, e] at h
  rw [hT 0 (by norm_num), h, eval_axpy, eval_var _ (by norm_num), env_one,
    ← hD 0 (by norm_num), mul_one, const_eq, add_comm]

theorem list_ext_getD {a b : List EF} {n : ℕ} (ha : a.length = n) (hb : b.length = n)
    (h : ∀ i < n, a.getD i 0 = b.getD i 0) : a = b := by
  refine List.ext_getElem (ha.trans hb.symm) fun i h1 h2 => ?_
  have := h i (ha ▸ h1)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- **After the partial rounds, the table's state is the permutation's.** -/
theorem sp_last (f : List EF) : sp f 20 = dn f 20 := by
  obtain ⟨-, hD, hT, hl⟩ := rep_run f 20 le_rfl
  have h := (check_spec 20 init check_init).2
  have hd : (dn f 20).length = 16 := by
    show (prE (dn f 19) (19 + 4) (f.getD (58 + 19) 0)).length = 16
    simp [prE, mds]
  refine list_ext_getD hl hd fun i hi => ?_
  rw [hT i hi, h, ← hD i hi]

end Pos

end LeanVM.Vm
