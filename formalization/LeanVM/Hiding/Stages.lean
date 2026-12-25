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

/-- The honest OOD answers of switch `j` read the stages before it and its own points. -/
theorem answersH_agree {d d' : Draws c} {rho rho' : OOD c} (start : Relation) (t : List F)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (j : Switch c)
    (h : Upto (2 * j.val + 1) d d' rho rho') (hr : rho j = rho' j) :
    (preH d rho start t b e o r).answers j = (preH d' rho' start t b e o r).answers j := by
  have hg := (h.1 j.castSucc (by simp)).2
  have ht := table_agree t (n := j.val + 1) fun j' hj' => (h.1 j' (by omega)).2
  have htab : (honest d rho start t).tables j.castSucc = (honest d' rho' start t).tables j.castSucc := by
    funext x; simp only [honest, fromTable, foldedTable, Fin.val_castSucc, ht]
  simp only [preH, beforeBase, Code.rows, Pi.map, ood, hr, oodPolynomial_agree b e j htab hg]

/-- **The honest prefix reads only the stages before what the relation reads of it.** -/
theorem preH_agree {k : ℕ} {d d' : Draws c} {rho rho' : OOD c} (start : Relation) (t : List F)
    (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c) (h : Upto k d d' rho rho') :
    PreAgree k (preH d rho start t b e o r) (preH d' rho' start t b e o r) := by
  refine ⟨fun j hj => ?_, fun j hj => ⟨?_, ?_⟩⟩
  · simp only [preH, beforeBase, batchMessages, Pi.map, honest, fromTable, (h.1 j hj).1,
      ordinaryTails_agree start t j (h.mono (by omega))]
  · exact answersH_agree start t b e o r j (h.mono (by omega)) (h.2 j hj).2.2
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

/-- **Two choices of what the opening reads agree on its first `k` stages** when they agree on
the batches and the switches those stages read. -/
theorem upto_drawsOf {w w' : WhirDraws} {k : ℕ} (hf : w.first = w'.first)
    (hb : ∀ j, 2 * (j + 1) < k →
      (w.switches.getD j ([], [], 0, 0, [])).2.2.2 = (w'.switches.getD j ([], [], 0, 0, [])).2.2.2)
    (hs : ∀ j, 2 * j + 1 < k →
      (w.switches.getD j ([], [], 0, 0, [])).1 = (w'.switches.getD j ([], [], 0, 0, [])).1 ∧
      (w.switches.getD j ([], [], 0, 0, [])).2.1 = (w'.switches.getD j ([], [], 0, 0, [])).2.1 ∧
      (w.switches.getD j ([], [], 0, 0, [])).2.2.1 = (w'.switches.getD j ([], [], 0, 0, [])).2.2.1) :
    Upto k (drawsOf (c := c) w) (drawsOf w') (rhoOf w) (rhoOf w') := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · by_cases h0 : j.val = 0
    · simp only [drawsOf, h0, ite_true, hf, and_self]
    · have := hb (j.val - 1) (by omega)
      simp only [drawsOf, h0, ite_false] at this ⊢
      exact ⟨congrArg (·.1) this, by rw [congrArg (·.2) this]⟩
  · obtain ⟨h1, h2, h3⟩ := hs j.val hj
    refine ⟨by simp only [drawsOf, h3], by simp only [drawsOf, Fin.val_castSucc, j.isLt, ite_true, h2], ?_⟩
    funext x; simp only [rhoOf, h1]

/-! ## Which masks each mask tree holds -/

theorem flatten_getElem {α : Type} : ∀ (L : List (List α)) (k l : ℕ) (hk : k < L.length)
    (hl : l < (L[k]'hk).length),
    ∃ h : ((L.take k).map List.length).sum + l < L.flatten.length,
      L.flatten[((L.take k).map List.length).sum + l]'h = (L[k]'hk)[l]'hl
  | [], _, _, hk, _ => absurd hk (by simp)
  | x :: L, 0, l, _, hl => ⟨by simp at hl ⊢; omega, by
      simp only [List.getElem_cons_zero, List.flatten_cons, List.take_zero, List.map_nil, List.sum_nil,
        Nat.zero_add]
      exact List.getElem_append_left _⟩
  | x :: L, k + 1, l, hk, hl => by
    obtain ⟨h, e⟩ := flatten_getElem L k l (by simpa using hk) (by simpa using hl)
    refine ⟨by simp at h ⊢; omega, ?_⟩
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons]
    rw [List.getElem_append_right (by omega)]
    simpa [Nat.add_assoc] using e

/-- The masks by group: the first batch's, then each switch's and its next batch's. -/
def maskGroups (c : WhirConfig) : List (List (Source c)) :=
  List.ofFn (Source.batch 0) :: (List.finRange c.nRounds).map fun i =>
    Source.switch i :: List.ofFn (Source.batch i.succ)

theorem sources_eq (c : WhirConfig) : sources c = (maskGroups c).flatten := by
  simp [sources, maskGroups, List.flatMap]

theorem groupStart_eq (c : WhirConfig) : ∀ g, g ≤ c.nRounds + 1 →
    groupStart c g = (((maskGroups c).take g).map List.length).sum
  | 0, _ => by simp [groupStart]
  | g + 1, hg => by
    have ih := groupStart_eq c g (by omega)
    have hlen : g < (maskGroups c).length := by simp [maskGroups]; omega
    rw [List.take_add_one, List.map_append, List.sum_append, ← ih, List.getElem?_eq_getElem hlen]
    simp only [groupStart, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Option.toList_some]
    congr 1
    rcases g with _ | g
    · simp only [groupSize, maskGroups, ite_true, List.getElem_cons_zero, List.length_ofFn]; rfl
    · simp [groupSize, maskGroups, Nat.add_comm]

/-- **A mask tree holds no mask of a later switch**: the masks of group `g` read the folds of the
rounds before `g` only. -/
theorem maskMessage_group {d d' : Draws c} (b : Initial c) (e : Later c) (o : OOD c) (r : BatchCoins c)
    {g l : ℕ} (hg : g ≤ c.nRounds) (hl : l < groupSize c g)
    (h : ∀ j : Round c, j.val < g → d.gammas j = d'.gammas j) :
    ∃ hm : groupStart c g + l < (sources c).length,
      maskMessage d b e o r ((sources c).get ⟨_, hm⟩) = maskMessage d' b e o r ((sources c).get ⟨_, hm⟩) := by
  have hk : g < (maskGroups c).length := by simp [maskGroups]; omega
  have hl' : l < ((maskGroups c)[g]'hk).length := by
    rcases g with _ | g
    · simp only [maskGroups, List.getElem_cons_zero, List.length_ofFn]; exact hl
    · simp [maskGroups, groupSize] at hl ⊢; omega
  obtain ⟨hlt, he⟩ := flatten_getElem _ g l hk hl'
  rw [← groupStart_eq c g (by omega), ← sources_eq] at hlt
  refine ⟨hlt, ?_⟩
  have he' : (sources c).get ⟨groupStart c g + l, hlt⟩ = ((maskGroups c)[g]'hk)[l]'hl' := by
    simp only [List.get_eq_getElem]
    rw [← he]; simp only [sources_eq, groupStart_eq c g (by omega)]
  rw [he']
  rcases g with _ | g
  · rw [show ((maskGroups c)[0]'hk)[l]'hl' = Source.batch 0 ⟨l, by simpa [groupSize] using hl⟩ by
      simp only [maskGroups, List.getElem_cons_zero, List.getElem_ofFn]]
    rfl
  · rcases l with _ | l
    · rw [show ((maskGroups c)[g + 1]'hk)[0]'hl' = Source.switch ⟨g, by omega⟩ by
        simp only [maskGroups, List.getElem_cons_succ, List.getElem_map, List.getElem_cons_zero]
        congr 1; simp]
      simp only [maskMessage]
      rw [h _ (by simp)]
    · rw [show ((maskGroups c)[g + 1]'hk)[l + 1]'hl' =
          Source.batch (Fin.succ ⟨g, by omega⟩) ⟨l, by
            simp only [groupSize, Nat.add_one_ne_zero, ite_false] at hl; simp only [Fin.val_succ]; omega⟩ by
        simp only [maskGroups, List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn]
        congr 1; simp]
      rfl

end LeanVM.Hiding
