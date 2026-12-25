module

public import LeanVM.Hiding.StepWire

@[expose] public section

/-!
# What the opening's values read of its challenges

The opening reads its challenges in stages: the batch of round `j` at stage `2 j + 1`, the code
switch after it at stage `2 j + 2`. Each value the honest prover sends reads only the stages
before it (`Upto`), which is what lets it be computed as the proof runs.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Verifier LeanVM.ZeroKnowledge LeanVM.ZeroKnowledge.Opening

variable {c : WhirConfig}

/-- Two choices of the opening's challenges agree on its first `k` stages. -/
def Upto (k : ℕ) (d d' : Draws c) (rho rho' : OOD c) : Prop :=
  (∀ j : Round c, 2 * j.val < k → d.eps j = d'.eps j ∧ d.gammas j = d'.gammas j) ∧
  ∀ j : Switch c, 2 * j.val + 1 < k →
    d.nu j = d'.nu j ∧ d.positions.oracle j.castSucc = d'.positions.oracle j.castSucc ∧ rho j = rho' j

theorem Upto.mono {k k' : ℕ} {d d' : Draws c} {rho rho' : OOD c} (h : Upto k d d' rho rho')
    (hk : k' ≤ k) : Upto k' d d' rho rho' :=
  ⟨fun j hj => h.1 j (by omega), fun j hj => h.2 j (by omega)⟩

/-- Two prefixes agree on what the relation reads of its first `k` stages. -/
def PreAgree (k : ℕ) (v v' : Prefix c) : Prop :=
  (∀ j : Round c, 2 * j.val < k → v.batches j = v'.batches j) ∧
  ∀ j : Switch c, 2 * j.val + 1 < k → v.answers j = v'.answers j ∧
    row v.first v.next j.castSucc = row v'.first v'.next j.castSucc

theorem PreAgree.mono {k k' : ℕ} {v v' : Prefix c} (h : PreAgree k v v') (hk : k' ≤ k) :
    PreAgree k' v v' :=
  ⟨fun j hj => h.1 j (by omega), fun j hj => h.2 j (by omega)⟩

theorem table_agree {d d' : Draws c} (t : List F) {n : ℕ}
    (h : ∀ j : Round c, j.val < n → d.gammas j = d'.gammas j) : table d t n = table d' t n := by
  unfold table
  refine List.foldl_ext _ _ _ fun u i hi => ?_
  rw [h i (by have := List.mem_take_iff_getElem.mp hi; obtain ⟨k, hk, rfl⟩ := this; simp at hk ⊢; omega)]

theorem replayBatch_agree {d d' : Draws c} {v v' : Prefix c} (rel : Relation) (i : Round c)
    (he : d.eps i = d'.eps i) (hg : d.gammas i = d'.gammas i) (hb : v.batches i = v'.batches i) :
    Opening.replayBatch d v rel i = Opening.replayBatch d' v' rel i := by
  simp only [Opening.replayBatch, he, hg, hb]

theorem folded_row {i : Round c} (g : Vec (c.oracle i.val).fold EF) {b b' : Initial c} {e e' : Later c}
    (h : row b e i = row b' e' i) : folded i g b e = folded i g b' e' := by
  funext j; simp only [folded, h]

theorem switchRel_agree {d d' : Draws c} {rho rho' : OOD c} {v v' : Prefix c} (rel : Relation)
    (i : Switch c) (hg : d.gammas i.castSucc = d'.gammas i.castSucc) (hn : d.nu i = d'.nu i)
    (hp : d.positions.oracle i.castSucc = d'.positions.oracle i.castSucc) (hr : rho i = rho' i)
    (ha : v.answers i = v'.answers i) (hw : row v.first v.next i.castSucc = row v'.first v'.next i.castSucc) :
    Opening.switchRel d rho v rel i = Opening.switchRel d' rho' v' rel i := by
  simp only [Opening.switchRel, Opening.answers, hg, hn, hp, hr, ha, folded_row _ hw]

/-- **The relation after round `i` reads only its first `2 i + 1` stages.** -/
theorem current_agree {d d' : Draws c} {rho rho' : OOD c} {v v' : Prefix c} (start : Relation) :
    ∀ i : ℕ, i ≤ c.nRounds → Upto (2 * i + 1) d d' rho rho' → PreAgree (2 * i + 1) v v' →
      current d rho start v i = current d' rho' start v' i
  | 0, _, h, hv => by
    simp only [current, List.take_zero, List.foldl_nil]
    exact replayBatch_agree _ _ (h.1 0 (by simp)).1 (h.1 0 (by simp)).2 (hv.1 0 (by simp))
  | i + 1, hi, h, hv => by
    have hs := current_succ d rho start v ⟨i, by omega⟩
    have hs' := current_succ d' rho' start v' ⟨i, by omega⟩
    simp only at hs hs'
    rw [hs, hs']
    have ih := current_agree start i (by omega) (h.mono (by omega)) (hv.mono (by omega))
    have hsw := h.2 ⟨i, by omega⟩ (by simp)
    have hpv := hv.2 ⟨i, by omega⟩ (by simp)
    have hb := h.1 (Fin.castSucc ⟨i, by omega⟩) (by simp)
    have hb' := h.1 (Fin.succ ⟨i, by omega⟩) (by simp)
    refine replayBatch_agree _ _ hb'.1 hb'.2 (hv.1 _ (by simp)) |>.trans ?_
    unfold afterSwitch
    rw [ih, switchRel_agree _ _ hb.2 hsw.1 hsw.2.1 hsw.2.2 hpv.1 hpv.2]

theorem upto_gammas {k : ℕ} {d d' : Draws c} {rho rho' : OOD c} (h : Upto k d d' rho rho') {n : ℕ}
    (hn : 2 * n ≤ k) : ∀ j : Round c, j.val < n → d.gammas j = d'.gammas j :=
  fun j hj => (h.1 j (by omega)).2

theorem weights_agree {d d' : Draws c} {rho rho' : OOD c} (start : Relation) (j : Round c)
    (h : Upto (2 * j.val) d d' rho rho') : weights d rho start j = weights d' rho' start j := by
  refine Fin.cases (fun _ => by simp only [weights, Fin.cases_zero]) (fun i h => ?_) j h
  simp only [weights, Fin.cases_succ, afterSwitch]
  have hsw := h.2 i (by simp only [Fin.val_succ]; omega)
  have hb := h.1 i.castSucc (by simp)
  have hcur := current_agree (v := dummy c) (v' := dummy c) start i.val (by omega) (h.mono (by simp))
    ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  rw [hcur]
  exact switchRel_agree _ _ hb.2 hsw.1 hsw.2.1 hsw.2.2 rfl rfl

theorem ordinaryTails_agree {d d' : Draws c} {rho rho' : OOD c} (start : Relation) (t : List F)
    (j : Round c) (h : Upto (2 * j.val + 1) d d' rho rho') :
    ordinaryTails d rho start t j = ordinaryTails d' rho' start t j := by
  simp only [ordinaryTails, weights_agree start j (h.mono (by omega)), table_agree t (n := j.val) (upto_gammas h (by omega)),
    (h.1 j (by omega)).2]

/-- The honest prefix (`Opening.beforeBase` on `Opening.honest`). -/
abbrev preH (d : Draws c) (rho : OOD c) (start : Relation) (t : List F) (b : Initial c) (e : Later c)
    (o : OOD c) (r : BatchCoins c) : Prefix c :=
  beforeBase d rho (honest d rho start t) b e o r

theorem column_agree {d d' : Draws c} (t : List F) (i : Round c) (h : table d t i.val = table d' t i.val) :
    column d t i = column d' t i := by
  funext k x; simp only [column, h]

theorem oodPolynomial_agree {d d' : Draws c} {v v' : Opening.Input c} (b : Initial c) (e : Later c)
    (j : Switch c) (ht : v.tables j.castSucc = v'.tables j.castSucc)
    (hg : d.gammas j.castSucc = d'.gammas j.castSucc) :
    Opening.oodPolynomial d v b e j = Opening.oodPolynomial d' v' b e j := by
  funext x; simp only [Opening.oodPolynomial, ht, hg]

theorem row_agree {d d' : Draws c} {rho rho' : OOD c} (start : Relation) (t : List F) (b : Initial c)
    (e : Later c) (o : OOD c) (r : BatchCoins c) (i : Round c)
    (hp : d.positions.oracle i = d'.positions.oracle i) (ht : table d t i.val = table d' t i.val) :
    row (preH d rho start t b e o r).first (preH d rho start t b e o r).next i =
      row (preH d' rho' start t b e o r).first (preH d' rho' start t b e o r).next i := by
  revert hp ht
  refine Fin.cases (fun hp ht => ?_) (fun i hp ht => ?_) i
  · funext j k
    simp only [row, Fin.cases_zero, beforeBase, Code.rows, Pi.map, initial, hp, honest, fromTable,
      column_agree t 0 ht]
  · funext j k
    simp only [row, Fin.cases_succ, beforeBase, Code.rows, Pi.map, later, hp, honest, fromTable,
      column_agree t _ ht]

/-- **The honest prefix reads only the stages before what the relation reads of it.** -/
theorem preH_agree {k : ℕ} {d d' : Draws c} {rho rho' : OOD c} (start : Relation) (t : List F)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (h : Upto k d d' rho rho') :
    PreAgree k (preH d rho start t b e o r) (preH d' rho' start t b e o r) := by
  refine ⟨fun j hj => ?_, fun j hj => ⟨?_, ?_⟩⟩
  · simp only [preH, beforeBase, batchMessages, Pi.map, honest, fromTable, (h.1 j hj).1,
      ordinaryTails_agree start t j (h.mono (by omega))]
  · have hg := (h.1 j.castSucc (by simp; omega)).2
    have ht := table_agree t (n := j.val + 1) (upto_gammas h (by omega))
    have htab : (honest d rho start t).tables j.castSucc = (honest d' rho' start t).tables j.castSucc := by
      funext x; simp only [honest, fromTable, foldedTable, Fin.val_castSucc, ht]
    simp only [preH, beforeBase, Code.rows, Pi.map, ood, (h.2 j hj).2.2, oodPolynomial_agree b e j htab hg]
  · exact row_agree start t b e o r _ (h.2 j hj).2.1
      (table_agree t (upto_gammas h (by simp; omega)))

theorem afterSwitchH_agree {d d' : Draws c} {rho rho' : OOD c} (start : Relation) (t : List F)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (i : Switch c)
    (h : Upto (2 * i.val + 2) d d' rho rho') :
    afterSwitch d rho start (preH d rho start t b e o r) i =
      afterSwitch d' rho' start (preH d' rho' start t b e o r) i := by
  have hp := preH_agree start t b e o r h
  have hsw := h.2 i (by omega)
  unfold afterSwitch
  rw [current_agree start i.val (by omega) (h.mono (by omega)) (hp.mono (by omega)),
    switchRel_agree _ _ (h.1 i.castSucc (by simp)).2 hsw.1 hsw.2.1 hsw.2.2 (hp.2 i (by omega)).1
      (hp.2 i (by omega)).2]

theorem relation_eq_current (d : Draws c) (rho : OOD c) (start : Relation) (v : Prefix c) :
    relation d rho start v = current d rho start v c.nRounds := by
  unfold relation current; rw [List.take_of_length_le (by simp)]

theorem relationH_agree {d d' : Draws c} {rho rho' : OOD c} (start : Relation) (t : List F)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c)
    (h : Upto (2 * c.nRounds + 1) d d' rho rho') :
    relation d rho start (preH d rho start t b e o r) = relation d' rho' start (preH d' rho' start t b e o r) := by
  rw [relation_eq_current, relation_eq_current,
    current_agree start _ le_rfl h (preH_agree start t b e o r h)]

theorem secretH_agree {d d' : Draws c} {rho rho' : OOD c} (start : Relation) (t : List F)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (m : MaskRows c)
    (h : Upto (2 * c.nRounds + 1) d d' rho rho') :
    secret d (honest d rho start t) b e o r m = secret d' (honest d' rho' start t) b e o r m := by
  have hg : ∀ j : Round c, d.gammas j = d'.gammas j := fun j => (h.1 j (by omega)).2
  have ht := table_agree t (n := c.nRounds + 1) fun j _ => hg j
  have hm : maskMessage d b e o r = maskMessage d' b e o r := by
    funext src; cases src <;> simp only [maskMessage, hg] <;> rfl
  simp only [secret, honest, fromTable, lastFold, hg, hm]
  congr 1
  funext x; simp only [foldedTable, Fin.val_last, ht]

end LeanVM.Hiding
