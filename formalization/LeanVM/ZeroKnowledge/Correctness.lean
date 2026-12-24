module

public import LeanVM.ZeroKnowledge.Switch

@[expose] public section

/-!
# From ordinary correctness to the two base-case identities

Track the verifier's linear relation and the list of committed masks it still
has to consume. The latter ties all local identities to one vector of reveals.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir Polynomial

variable {c : WhirConfig}

def current (d : Draws c) (rho : OOD c) (start : Relation) (pre : Prefix c) (n : ℕ) : Relation :=
  ((List.finRange c.nRounds).take n).foldl (replaySwitch d rho pre) (replayBatch d pre start 0)

def afterSwitch (d : Draws c) (rho : OOD c) (start : Relation) (pre : Prefix c)
    (i : Switch c) : Relation :=
  switchRel d rho pre (current d rho start pre i.val) i

theorem current_succ (d : Draws c) (rho : OOD c) (start : Relation) (pre : Prefix c)
    (i : Switch c) :
    current d rho start pre (i.val + 1) = replayBatch d pre (afterSwitch d rho start pre i) i.succ := by
  have hi : i.val < (List.finRange c.nRounds).length := by simp
  unfold current
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getElem_finRange]
  rfl

/-- Only the input relation and the ordinary (unmasked) encoding and folding identities.
The table and the weights are allowed to depend on the public statement. -/
structure Ordinary (d : Draws c) (rho : OOD c) (start : Relation) (v : Input c) : Prop where
  empty : start.masks = []
  encoding : Encoding d v
  first : ∃ T, RelAt (c.oracle 0).vars start T [] ∧
    ∀ b e o, Batch.Ordinary (c.oracle 0).vars (c.oracle 0).fold start T (List.ofFn (v.tables 0))
      (v.plain b e o 0) (d.gammas 0)
  step : ∀ b e o r (i : Switch c),
    Batch.Ordinary (c.oracle (i.val + 1)).vars (c.oracle (i.val + 1)).fold
      (afterSwitch d rho start (beforeBase d rho v b e o r) i)
      (List.ofFn (v.tables i.castSucc)) (List.ofFn (v.tables i.succ))
      (v.plain b e o i.succ) (d.gammas i.succ)

private def remaining (d : Draws c) (b : Initial c) (e : Later c) (o : OOD c)
    (r : BatchCoins c) (n : ℕ) : List (List EF) :=
  ((List.finRange c.nRounds).drop n).flatMap fun i =>
    switchLow d b e o i :: Batch.lows (r i.succ)

private theorem remaining_step (d : Draws c) (b : Initial c) (e : Later c) (o : OOD c)
    (r : BatchCoins c) (i : Switch c) :
    remaining d b e o r i.val =
      switchLow d b e o i :: (Batch.lows (r i.succ) ++ remaining d b e o r (i.val + 1)) := by
  have hi : i.val < (List.finRange c.nRounds).length := by simp
  unfold remaining
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.getElem_finRange]
  rfl

private theorem scheduled (d : Draws c) (v : Input c) (b : Initial c) (e : Later c)
    (o : OOD c) (r : BatchCoins c) (m : MaskRows c) {start : Relation} (h : start.masks = []) :
    Batch.Pending (Base.polynomials (secret d v b e o r m)) start
      (Batch.lows (r 0) ++ remaining d b e o r 0) := by
  let low := fun k => List.ofFn (maskMessage d b e o r k)
  have he : Batch.lows (r 0) ++ remaining d b e o r 0 = (sources c).map low := by
    have hs (i : Switch c) : low (.switch i) = switchLow d b e o i :=
      List.ofFn_fin_append (folded i.castSucc (d.gammas i.castSucc) b e) (o i)
    have hb (i : Round c) (j) : low (.batch i j) = (r i).2 j :: List.ofFn ((r i).1 j) :=
      List.ofFn_cons ((r i).2 j) ((r i).1 j)
    simp only [sources, List.map_append, List.map_flatMap, List.map_cons, List.map_ofFn,
      Function.comp_def, remaining, List.drop_zero, Batch.lows, hs, hb]
    rfl
  rw [he, Batch.Pending, h, List.length_nil, List.drop_zero]
  refine ⟨Nat.zero_le _, List.forall₂_iff_get.mpr ⟨by simp [Base.polynomials], ?_⟩⟩
  intro i hi hi'
  refine ⟨List.ofFn (m ⟨i, by simpa using hi⟩), ?_⟩
  simp only [List.get_eq_getElem, Base.polynomials, Base.reveal, List.getElem_ofFn, List.getElem_map, secret,
    List.ofFn_fin_append, low]

/-- The final relation and the last row equation follow for *all* masking coins. -/
theorem Ordinary.correct {d : Draws c} {rho : OOD c} {start : Relation} {v : Input c}
    (h : Ordinary d rho start v) : Correct d rho start v := by
  intro b e o r m
  refine ⟨?_, h.encoding.last b e o r m⟩
  let pre := beforeBase d rho v b e o r
  let ξ := Base.polynomials (secret d v b e o r m)
  have inv (i : Round c) :
      RelAt ((c.oracle i.val).vars - (c.oracle i.val).fold)
        (current d rho start pre i.val) (List.ofFn (v.tables i)) ξ ∧
      Batch.Pending ξ (current d rho start pre i.val) (remaining d b e o r i.val) := by
    induction i using Fin.induction with
    | zero =>
      obtain ⟨T, hr, hp⟩ := h.first
      have he : RelAt (c.oracle 0).vars start T ξ := by
        simpa only [RelAt, h.empty, mdot_nil_right] using hr
      exact Batch.advance (r 0) (d.eps 0) (d.gammas 0)
        (scheduled d v b e o r m h.empty) he (hp b e o)
    | succ i ih =>
      obtain ⟨hr, hp⟩ := ih
      rw [Fin.val_castSucc, remaining_step d b e o r i] at hp
      have hr' : RelAt (c.oracle (i.val + 1)).vars (current d rho start pre i.val)
          (List.ofFn (v.tables i.castSucc)) ξ := by rw [next_vars]; exact hr
      obtain ⟨hs, hs'⟩ := switch_advance h.encoding rho b e o r i hp hr'
      rw [show current d rho start pre i.succ.val = _ from current_succ d rho start pre i]
      exact Batch.advance (r i.succ) (d.eps i.succ) (d.gammas i.succ) hs' hs (h.step b e o r i)
  have hl := (inv (Fin.last _)).1
  have he : current d rho start pre (Fin.last c.nRounds).val = relation d rho start pre := by
    rw [current, Fin.val_last, List.take_of_length_le (by simp)]; rfl
  rw [he] at hl
  exact hl

end LeanVM.ZeroKnowledge.Opening
