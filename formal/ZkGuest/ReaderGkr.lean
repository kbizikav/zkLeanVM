module

public import ZkGuest.ReaderGkrStep

@[expose] public section

/-! Replay the unmasked fraction sum from its first 32 pairs through every GKR layer. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

def layerCells (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => i * 24 + 24 + layerCells (i + 1) k

def quotientCells : ℕ := 2 * 32 * 5 + layerCells 5 18

private def stateAt (m : Memory) (states : F) (j : ℕ) :=
  cell m (states + natToF j)

private def dataAt (m : Memory) (points nums dens : F) (j : ℕ) : LayerData :=
  (efs m (cell m (points + natToF (4 + j))) (5 + j),
    ef m (cell m (nums + natToF (4 + j))), ef m (cell m (dens + natToF (4 + j))))

variable {m : Memory} {states points nums dens : F} {j k : ℕ}
  (zero : cells m 8 8 = List.replicate 8 0)

include zero in
private theorem layerAt (size : 5 + j < 32)
    (h : GkrLayers.Layer Poseidon.permute m 5 dens nums states points (5 + natToF j)) :
    Span m (stateAt m states j) (stateAt m states (j + 1)) false false ((5 + j) * 24 + 24)
      (gkrLayer (5 + j) (dataAt m points nums dens j)) (.yield (dataAt m points nums dens (j + 1))) := by
  obtain ⟨fp, step, st, hk, pt, num, den, st', pt', num', den'⟩ := h
  have count : natToF (5 + j) = 5 + natToF j := natToF_add 5 j
  have prev : 5 + natToF j - 1 = natToF (4 + j) := by
    rw [natToF_add, show natToF 4 = 4 from rfl, add_comm (5 : F), add_sub_assoc,
      show (5 : F) - 1 = 4 from rfl, add_comm]
  have result := layer_span zero step size (hk.trans count.symm)
  rw [st, pt, num, den, prev, ← st', ← pt', ← num', ← den',
    show 5 + natToF j - 5 = natToF j by ring] at result
  rw [stateAt, stateAt, dataAt, dataAt, natToF_add j 1, show natToF 1 = 1 from rfl,
    ← add_assoc states, show 4 + (j + 1) = 5 + j by omega, count]
  exact result

include zero in
private theorem layers (bound : 5 + (j + k) ≤ 32)
    (h : ∀ i < k, GkrLayers.Layer Poseidon.permute m 5 dens nums states points
      (5 + natToF (j + i))) :
    Span m (stateAt m states j) (stateAt m states (j + k)) false false (layerCells (5 + j) k)
      (forIn (List.range' (5 + j) k) (dataAt m points nums dens j) gkrLayer)
      (dataAt m points nums dens (j + k)) := by
  induction k generalizing j with
  | zero =>
    rw [List.range'_zero, List.forIn_nil, layerCells]
    exact Span.result _
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons, layerCells, show j + (k + 1) = j + 1 + k by omega]
    refine (layerAt zero (j := j) (by omega) (h 0 (by omega))).bind ?_
    exact ih (by omega) (fun i hi => by
      rw [show j + 1 + i = j + (i + 1) by omega]
      exact h _ (by omega))

private theorem formulas {quot : F}
    (h : ∀ j < 32, Gkr.Quot m (nums + natToF (5 * j)) (dens + natToF (5 * j))
      (quot + natToF (5 * j))) :
    (efs m dens 32).all (· != 0) = true ∧
    sum (List.zipWith (fun n d => n * d.inv) (efs m nums 32) (efs m dens 32)) =
      (efs m quot 32).sum := by
  constructor
  · rw [List.all_eq_true]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    obtain ⟨_, ok, _⟩ := h i (List.mem_range.mp hi)
    simp only [bne_iff_ne]
    exact left_ne_zero_of_mul_eq_one ok
  · rw [sum_eq, efs, efs, efs, List.zipWith_map, List.zipWith_self]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    obtain ⟨x, inv, div⟩ := h i (List.mem_range.mp hi)
    rw [div, EF_inv_eq, inv_eq_of_mul_eq_one_right inv]

private theorem gkr_unroll (n : ℕ) : verifyGkrQuotient (m := Id) Poseidon.permute n =
    (require (n > 5) >>= fun _ => nextEFs Poseidon.permute 32 >>= fun ns =>
      nextEFs Poseidon.permute 32 >>= fun ds => require (ds.all (· != 0)) >>= fun _ =>
      sampleEFs Poseidon.permute 5 >>= fun p =>
      forIn (List.range' 5 (n - 5))
        (p, evalMultilinearByEvals ns p, evalMultilinearByEvals ds p) gkrLayer >>= fun s =>
      pure (sum (List.zipWith (fun x y => x * y.inv) ns ds), s)) := by
  unfold verifyGkrQuotient
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

private theorem topRow {fs new a : F} {b : Bool} (h : Received Poseidon.permute m 20 fs new a) :
    Span m fs new b true 160 (nextEFs Poseidon.permute 32) (efs m a 32) :=
  receive (k := 19) rfl h (by intro i lo hi; omega)

include zero in
/-- An unmasked proof has 23 variables in its fraction table. Five are
sent whole and 18 layers are checked by degree-three sumchecks. -/
theorem quotient_span {fp : F} (spec : Gkr.Spec Poseidon.permute m fp)
    (arg : cell m (fp + 3) = 23) :
    Span m (cell m (fp + 2)) (cell m (fp + 4)) false false quotientCells
      (verifyGkrQuotient Poseidon.permute 23)
      (ef m (cell m (fp + 5)), efs m (cell m (fp + 6)) 23,
        ef m (cell m (fp + 7)), ef m (cell m (fp + 8))) := by
  obtain ⟨n, s1, s2, s3, ns, ds, qs, pt, tbl, st, ps, cn, cd, g, _, hi, size, read, read',
    quot, sumQ, ptRead, table, start, num, den, init, ⟨lo, gd, gn, gs, high, gp, iterate⟩,
    last, p, u, v⟩ := spec
  have same : n = 23 :=
    natToF_inj (by unfold P; omega) (by decide) (size.symm.trans arg)
  subst n
  obtain ⟨count, stop, steps⟩ := iterate
  rw [high, lo] at stop
  rw [lo, gd, gn, gs, gp] at steps
  have many : 18 ≤ count := by
    by_contra! few
    have eq : 23 = 5 + count := natToF_inj (by decide) (by unfold P; omega)
      (by rw [natToF_add]; exact stop)
    omega
  have run := layers (m := m) (points := ps) (states := st) (nums := cn) (dens := cd)
    (j := 0) (k := 18) zero (by decide) (fun i hi => by rw [Nat.zero_add]; exact steps i (by omega))
  have ⟨ok, value⟩ := formulas quot
  have initial : dataAt m ps cn cd 0 =
      (efs m pt 5, evalMultilinearByEvals (efs m ns 32) (efs m pt 5),
        evalMultilinearByEvals (efs m ds 32) (efs m pt 5)) := by
    rw [dataAt, Nat.add_zero, show natToF 4 = 4 from rfl, start, num, den]
    exact Prod.ext rfl (Prod.ext (dot_eval table _) (dot_eval table _))
  have beginAt : stateAt m st 0 = s3 := by rw [stateAt, natToF_zero, add_zero, init]
  rw [initial, beginAt] at run
  rw [gkr_unroll, show decide (23 > 5) = true from rfl,
    show (require true : VerifierM Id Unit) = pure () from rfl, pure_bind]
  refine (topRow read).bind (k := 6424) ?_
  refine (topRow read').bind (k := 6264) ?_
  rw [ok, show (require true : VerifierM Id Unit) = pure () from rfl, pure_bind]
  refine (squeezeMany (n := 5) (k := 3) zero rfl ptRead).start ?_
  rw [last, p, u, v, value, sumQ]
  refine run.bind (k := 0) ?_
  exact Span.result _

def busClaims (m : Memory) (fp : F) : EF × LayerData :=
  (0, efs m (cell m (fp + 73)) 23, ef m (cell m (fp + 74)), ef m (cell m (fp + 75)))

include zero in
theorem plain_quotient {fp : F} (h8 : ef m 8 = 0) (h32 : ef m 32 = 1)
    (post : Rec1.Post Poseidon.permute m fp) :
    Span m (betaState m false fp) (cell m (fp + 70)) false false quotientCells
      (verifyGkrQuotient Poseidon.permute 23) (busClaims m fp) ∧
    InN m (cell m (cell m (fp + 70) + 16)) 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _,
    arg, size, gkr, state, total, pt, num, den, ptr, bal, _, _, _, _, _, fs, receipt, _⟩ := post
  have run := quotient_span zero gkr size
  rw [← ptr, h8, h32, mul_one] at bal
  rw [arg, state, total, pt, num, den, ← bal] at run
  rw [fs] at receipt
  exact ⟨run, receipt.1.1 ▸ receipt.2⟩

end ZkGuest.Reader
