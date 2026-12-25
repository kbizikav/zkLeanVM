module

public import LeanVM.Hiding.HonestRows

@[expose] public section

/-!
# The honest opening, as it runs

Each message and tree of the opening is computed from the challenges read before it: the
challenges so far stand in for all of them (`partialW`), which the stages each value reads
(`Upto`) allow.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Fs LeanVM.Whir LeanVM.ZeroKnowledge
  LeanVM.ZeroKnowledge.Opening

variable {c : WhirConfig}

/-- A tree of `2 ^ height` rows of `width` elements, its rows `rows` put in (`withRows`). -/
def Seg.commitH (rows : ℕ → List F) (width height : ℕ) : Seg Unit :=
  act (.commit (fitRows (8 * (leafWidth width / 8 - 1 + 1) - (leafWidth width - width)) height rows)
    (leafWidth width - width) (leafWidth width / 8 - 1) height)

theorem same_commitH (rows : ℕ → List F) (width height : ℕ) :
    Same (Seg.commitH rows width height) (Seg.commit width height) := ⟨rfl, rfl⟩

theorem commitH_eq {rows A : ℕ → ℕ → List F} {k : ℕ} (width height : ℕ) (h : rows k = A k) (R : List Half) :
    (Seg.commitH (rows k) width height).mv R = withRows A k ((Seg.commit width height).mv R) := by
  simp only [Seg.commitH, Seg.commit, Seg.act, withRows, h]

/-- What the opening has read so far: its multiplier, its first batch's and the switches'. -/
def partialW (alpha : EF) (first : EF × List EF) (sws : List SwitchDraws) : WhirDraws :=
  ⟨alpha, first, sws, 0, [], 0, [], []⟩

/-- **The challenges read so far agree with all of them** on the stages they hold: those before
switch `i`, and its own reads when they are there. -/
theorem upto_partial {W : WhirDraws} {sws : List SwitchDraws} {k i : ℕ} (hk : k ≤ 2 * i + 2)
    (hpre : ∀ j < i, sws.getD j ([], [], 0, 0, []) = W.switches.getD j ([], [], 0, 0, []))
    (hcur : 2 * i + 1 < k → (sws.getD i ([], [], 0, 0, [])).1 = (W.switches.getD i ([], [], 0, 0, [])).1 ∧
      (sws.getD i ([], [], 0, 0, [])).2.1 = (W.switches.getD i ([], [], 0, 0, [])).2.1 ∧
      (sws.getD i ([], [], 0, 0, [])).2.2.1 = (W.switches.getD i ([], [], 0, 0, [])).2.2.1) :
    Upto k (drawsOf (c := c) (partialW W.alpha W.first sws)) (drawsOf W) (rhoOf (partialW W.alpha W.first sws))
      (rhoOf W) := by
  refine upto_drawsOf rfl (fun j hj => ?_) fun j hj => ?_
  · simp only [partialW, hpre j (by omega)]
  · by_cases hji : j < i
    · simp only [partialW, hpre j hji, and_self]
    · obtain rfl : j = i := by omega
      exact hcur hj

theorem rhoOf_partial {W : WhirDraws} {sws : List SwitchDraws} (i : Switch c)
    (h : (sws.getD i.val ([], [], 0, 0, [])).1 = (W.switches.getD i.val ([], [], 0, 0, [])).1) :
    rhoOf (c := c) (partialW W.alpha W.first sws) i = rhoOf W i := by
  funext x; simp only [rhoOf, partialW, h]

theorem getD_take_append {α : Type} (l : List α) (a d₀ : α) {i j : ℕ} (hi : i ≤ l.length) (hj : j < i) :
    (l.take i ++ [a]).getD j d₀ = l.getD j d₀ := by
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
    ← List.getD_eq_getElem?_getD]

section
variable (T : List F) (startF : EF → Relation) (b : Initial c) (e : Later c) (o : OOD c)
  (r : BatchCoins c) (m : MaskRows c) (blind : Base.Secret c)

/-- **The honest switch `i`**, after the multiplier `alpha`, the first batch's reads `first` and
the switches' `prev`. -/
def Seg.switchH (alpha : EF) (first : EF × List EF) (prev : List SwitchDraws) (i : Switch c) :
    Seg SwitchDraws :=
  let old := c.oracle i.val
  let new := c.oracle (i.val + 1)
  let params := c.rounds.getD i.val default
  let start := startF alpha
  let rows := honestRows (drawsOf (c := c) (partialW alpha first prev)) T b e o r m blind
  (commitH (rows (2 * i.val + 2)) (5 * 2 ^ new.fold) new.logHeight).bind fun _ =>
  (commitH (rows (2 * i.val + 3)) (5 * groupSize c (i.val + 1)) c.maskLogDomain).bind fun _ =>
  (efs params.oodSamples).bind fun rhos =>
  let w₁ := partialW alpha first (prev ++ [(rhos, [], 0, 0, [])])
  (sendEFs params.oodSamples (List.ofFn
    ((preH (drawsOf (c := c) w₁) (rhoOf w₁) start T b e o r).answers i))).bind fun _ =>
  (grind params.queryPowBits).bind fun _ =>
  (indices old.logHeight old.randomness).bind fun idx =>
  (reveal [2 * i.val] old.randomness idx).bind fun _ =>
  (act .dup).bind fun _ => ef.bind fun nu =>
  let w₂ := partialW alpha first (prev ++ [(rhos, idx, nu, 0, [])])
  let d₂ := drawsOf (c := c) w₂
  let rho₂ := rhoOf w₂
  (openingH (c.rounds.getD (i.val + 1) default).foldingPowBits
    (afterSwitch d₂ rho₂ start (preH d₂ rho₂ start T b e o r) i).target new.vars
    (weights d₂ rho₂ start i.succ) (table d₂ T (i.val + 1)) (r i.succ)).bind
    fun b' => ret (rhos, idx, nu, b'.1, b'.2)

theorem same_openingH {n : ℕ} (bits : ℕ) (target target' : EF) (m' : ℕ) (rel : Relation) (T' : List EF)
    (r' : Batch.Coins n (zkWhirEll - 1) EF) (m₀ : Batch.View n (zkWhirEll - 1)) :
    Same (Seg.openingH bits target m' rel T' r') (Seg.opening bits target' m₀) := by
  unfold Seg.openingH Seg.opening
  have hs := fun x t' => same_roundsH (zkWhirEll - 1) bits (openingTail m' rel T' x r')
    (List.ofFn fun j => List.ofFn (m₀.1 j)) [] (x * target + Batch.total r') t'
  simp only [List.length_ofFn] at hs
  exact (same_send _ _ _).bind fun _ => (Same.refl _).bind fun x => (hs x _).bind fun _ => Same.refl _

theorem same_switchH (alpha : EF) (first : EF × List EF) (prev : List SwitchDraws) (i : Switch c)
    (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation) :
    Same (Seg.switchH T startF b e o r m blind alpha first prev i) (Seg.switch v d rho start i) := by
  unfold Seg.switchH Seg.switch
  exact (same_commitH _ _ _).bind fun _ => (same_commitH _ _ _).bind fun _ => (Same.refl _).bind fun _ =>
    (same_send _ _ _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (same_openingH _ _ _ _ _ _ _ _).bind fun _ => Same.refl _

/-- The real disclosure on the challenges `W` and the last point `point`. -/
def realD (W : WhirDraws) (point : Vec (Base.finalVars c) EF) : Disclosure c :=
  let d := drawsOf (c := c) W
  let rho := rhoOf W
  disclose d rho (startF W.alpha) point
    (Opening.real d rho (startF W.alpha) (honest d rho (startF W.alpha) T) b e o r m blind)

/-- **The honest switch moves as the switch on the real disclosure**, with the rows of its trees
put in, wherever it reads what the whole opening `W` read there. -/
theorem switchH_eq (W : WhirDraws) (point : Vec (Base.finalVars c) EF) (i : Switch c) (R : List Half)
    (hlen : i.val < W.switches.length)
    (hcur : W.switches.getD i.val ([], [], 0, 0, []) =
      (Seg.switch (realD T startF b e o r m blind W point) (drawsOf W) (rhoOf W) (startF W.alpha) i).val R) :
    (Seg.switchH T startF b e o r m blind W.alpha W.first (W.switches.take i.val) i).mv R =
      withRows (honestRows (drawsOf W) T b e o r m blind) (2 * i.val + 2)
        ((Seg.switch (realD T startF b e o r m blind W point) (drawsOf W) (rhoOf W) (startF W.alpha) i).mv R) := by
  have hpre : ∀ j < i.val, (W.switches.take i.val).getD j ([], [], 0, 0, []) = W.switches.getD j ([], [], 0, 0, []) :=
    fun j hj => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]
  have U0 := upto_partial (W := W) (c := c) (k := 2 * i.val + 1) (by omega) hpre (by omega)
  unfold Seg.switch at hcur
  unfold Seg.switchH Seg.switch
  refine Seg.mv_bind_rows (same_commitH _ _ _) (hasTrees_commit _ _) (commitH_eq _ _ ?_ _) ?_
  · exact honestRows_agree _ _ _ _ _ _ _ (by omega) fun j hj => (U0.1 j (by omega)).2
  simp only [List.length_singleton]
  refine Seg.mv_bind_rows (same_commitH _ _ _) (hasTrees_commit _ _) (commitH_eq _ _ ?_ _) ?_
  · exact honestRows_agree _ _ _ _ _ _ _ (by omega) fun j hj => (U0.1 j (by omega)).2
  simp only [List.length_singleton]
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_efs _) rfl ?_
  rw [Seg.val_bind, Seg.val_bind, Seg.val_bind] at hcur
  generalize (Seg.efs _).val _ = rhos at hcur ⊢
  generalize List.drop _ (List.drop _ (List.drop _ R)) = R at hcur ⊢
  have htake : (W.switches.take i.val).length = i.val := by simp; omega
  have hr : (W.switches.getD i.val ([], [], 0, 0, [])).1 = rhos := by rw [hcur]; rfl
  have hpre' : ∀ (x : SwitchDraws), ∀ j < i.val,
      (W.switches.take i.val ++ [x]).getD j ([], [], 0, 0, []) = W.switches.getD j ([], [], 0, 0, []) :=
    fun x j hj => getD_take_append _ _ _ (by omega) hj
  have hlast : ∀ x : SwitchDraws, (W.switches.take i.val ++ [x]).getD i.val ([], [], 0, 0, []) = x := by
    intro x; rw [List.getD_append_right _ _ _ _ (by omega)]; simp [htake]
  -- the OOD answers
  have U1 := upto_partial (W := W) (c := c) (k := 2 * i.val + 1) (by omega) (hpre' (rhos, [], 0, 0, [])) (by omega)
  have ha := answersH_agree (startF W.alpha) T b e o r i U1
    (rhoOf_partial i (by rw [hlast, hr]))
  refine Seg.mv_bind_rows_skip (same_send _ _ _) (hasTrees_send _ _) (by rw [ha]; rfl) ?_
  rw [Seg.val_bind] at hcur
  simp only [Seg.sendEFs] at hcur ⊢
  generalize List.drop _ R = R at hcur ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_grind _) rfl ?_
  rw [Seg.val_bind] at hcur
  generalize List.drop _ R = R at hcur ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_indices _ _) rfl ?_
  rw [Seg.val_bind] at hcur
  generalize (Seg.indices _ _).val _ = idx at hcur ⊢
  generalize List.drop _ R = R at hcur ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_reveal _ _ _) rfl ?_
  rw [Seg.val_bind] at hcur
  generalize List.drop _ R = R at hcur ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_act (x := .dup) id) rfl ?_
  rw [Seg.val_bind] at hcur
  generalize List.drop _ R = R at hcur ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) hasTrees_ef rfl ?_
  rw [Seg.val_bind] at hcur
  generalize Seg.ef.val _ = nu at hcur ⊢
  generalize List.drop _ R = R at hcur ⊢
  have hidx : (W.switches.getD i.val ([], [], 0, 0, [])).2.1 = idx := by rw [hcur]; rfl
  have hnu : (W.switches.getD i.val ([], [], 0, 0, [])).2.2.1 = nu := by rw [hcur]; rfl
  have U2 := upto_partial (W := W) (c := c) (k := 2 * i.val + 2) le_rfl (hpre' (rhos, idx, nu, 0, []))
    fun _ => by rw [hlast]; exact ⟨hr.symm, hidx.symm, hnu.symm⟩
  refine Seg.mv_bind_rows_ret (same_openingH _ _ _ _ _ _ _ _) ?_
  rw [withRows_of_trees _ _ _ (hasTrees_opening _ _ _ _)]
  have hw := weights_agree (startF W.alpha) i.succ (U2.mono (by simp; omega))
  have ht := table_agree T (n := i.val + 1) (upto_gammas U2 (by omega))
  rw [afterSwitchH_agree (startF W.alpha) T b e o r i U2, hw, ht]
  refine openingH_eq _ _ _ _ _ _ ((realD T startF b e o r m blind W point).pre.batches i.succ)
    (E := (drawsOf (c := c) W).eps i.succ)
    (P := ordinaryTails (drawsOf W) (rhoOf W) (startF W.alpha) T i.succ) ?_ fun j k => ?_
  · simp only [drawsOf, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [hcur]; rfl
  · simp only [ordinaryTails, Fin.val_succ]
    congr 1
    funext l
    simp only [drawsOf, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, vecOf]
    rw [hcur]; rfl

section
variable {W W' : WhirDraws} (p p' : Vec (Base.finalVars c) EF)
  (h : Upto (2 * c.nRounds + 1) (drawsOf (c := c) W') (drawsOf W) (rhoOf W') (rhoOf W))
  (hα : W'.alpha = W.alpha)
include h hα

theorem realD_relation :
    relation (drawsOf (c := c) W') (rhoOf W') (startF W'.alpha) (realD T startF b e o r m blind W' p').pre =
      relation (drawsOf W) (rhoOf W) (startF W.alpha) (realD T startF b e o r m blind W p).pre := by
  simp only [realD, real_pre, hα]
  exact relationH_agree _ T b e o r h

theorem realD_blindClaim :
    (realD T startF b e o r m blind W' p').blindClaim = (realD T startF b e o r m blind W p).blindClaim := by
  have := realD_relation T startF b e o r m blind p p' h hα
  simp only [realD, disclose, Opening.real, Base.real] at this ⊢
  rw [this]

theorem realD_secret :
    secret (drawsOf (c := c) W') (honest (drawsOf W') (rhoOf W') (startF W'.alpha) T) b e o r m =
      secret (drawsOf W) (honest (drawsOf W) (rhoOf W) (startF W.alpha) T) b e o r m := by
  rw [hα]; exact secretH_agree _ T b e o r m h

variable (hg : W'.gamma = W.gamma)
include hg

theorem realD_message :
    (realD T startF b e o r m blind W' p').message = (realD T startF b e o r m blind W p).message ∧
      (realD T startF b e o r m blind W' p').reveals = (realD T startF b e o r m blind W p).reveals := by
  have := realD_secret T startF b e o r m h hα
  have hg' : (drawsOf (c := c) W').gamma = (drawsOf (c := c) W).gamma := hg
  simp only [realD, disclose, Opening.real, Base.real] at this ⊢
  rw [this, hg']
  exact ⟨rfl, rfl⟩

theorem realD_messageClaim :
    messageClaim (realD T startF b e o r m blind W' p') (drawsOf (c := c) W') (rhoOf W') (startF W'.alpha) =
      messageClaim (realD T startF b e o r m blind W p) (drawsOf W) (rhoOf W) (startF W.alpha) := by
  have hg' : (drawsOf (c := c) W').gamma = (drawsOf (c := c) W).gamma := hg
  unfold messageClaim
  rw [realD_relation T startF b e o r m blind p p' h hα, realD_blindClaim T startF b e o r m blind p p' h hα,
    (realD_message T startF b e o r m blind p p' h hα hg).2, hg']

end

/-- The honest tail of round `xs.length` of the last sumcheck, on the relation `rel` and the
revealed table `T`. -/
def finalTail (rel : Relation) (T' : List EF) (xs : List EF) : List EF :=
  if h : xs.length < Base.finalVars c then
    List.ofFn (Batch.product (Base.finalVars c) rel T' (fun i : Fin (Base.finalVars c) => xs.getD i.val 0)
      ⟨xs.length, h⟩)
  else []

/-- **The honest opening** after the table's tree, the point of the real disclosure `point`
read from nothing: the last sumcheck reads it as it runs. -/
def Seg.whirH : Seg WhirDraws :=
  let n := c.nRounds
  let last := c.oracle n
  (act .dup).bind fun _ => ef.bind fun alpha =>
  let d₀ := drawsOf (c := c) (partialW alpha (0, []) [])
  (commitH (honestRows d₀ T b e o r m blind 1) (5 * groupSize c 0) c.maskLogDomain).bind fun _ =>
  (openingH (c.rounds.getD 0 default).foldingPowBits (startF alpha).target (c.oracle 0).vars (startF alpha)
    (table d₀ T 0) (r 0)).bind fun first =>
  (seqH (switchH T startF b e o r m blind alpha first) (List.finRange n) []).bind fun switches =>
  let W₁ := partialW alpha first switches
  let rows₁ := honestRows (drawsOf (c := c) W₁) T b e o r m blind
  (commitH (rows₁ (2 * n + 2)) 5 last.logHeight).bind fun _ =>
  (commitH (rows₁ (2 * n + 3)) (5 * (sources c).length) c.maskLogDomain).bind fun _ =>
  (sendEFs 1 [(realD T startF b e o r m blind W₁ 0).blindClaim]).bind fun _ => ef.bind fun gamma =>
  let W₂ : WhirDraws := ⟨alpha, first, switches, gamma, [], 0, [], []⟩
  let V₂ := realD T startF b e o r m blind W₂ 0
  (sendEFs (2 ^ Base.finalVars c + last.randomness) V₂.message).bind fun _ =>
  (seq (List.ofFn fun mk : Mask c =>
    sendEFs (((sources c).get mk).length + c.maskQueries) (V₂.reveals mk))).bind fun _ =>
  (grind (c.rounds.getD n default).queryPowBits).bind fun _ =>
  (indices last.logHeight last.randomness).bind fun positions =>
  (reveal [2 * n, 2 * n + 2] last.randomness positions).bind fun _ =>
  (act .dup).bind fun _ => ef.bind fun combination => (act .dup).bind fun _ =>
  (indices c.maskLogDomain c.maskQueries).bind fun maskPositions =>
  (reveal ((List.range (n + 1)).map (2 * · + 1) ++ [2 * n + 3]) c.maskQueries maskPositions).bind
    fun _ =>
  let s' := blind + (drawsOf (c := c) W₂).gamma • secret (drawsOf W₂) (honest (drawsOf W₂) (rhoOf W₂) (startF alpha) T) b e o r m
  (roundsH 2 0 (finalTail (c := c) (relation (drawsOf W₂) (rhoOf W₂) (startF alpha) V₂.pre) (List.ofFn s'.1))
    (Base.finalVars c) [] (messageClaim V₂ (drawsOf W₂) (rhoOf W₂) (startF alpha))).bind fun finalPoint =>
  ret ⟨alpha, first, switches, gamma, positions, combination, maskPositions, finalPoint⟩

theorem same_whirH (v : Disclosure c) (d : Draws c) (rho : OOD c) (start : Relation) :
    Same (Seg.whirH T startF b e o r m blind) (Seg.whir v d rho start) := by
  unfold Seg.whirH Seg.whir
  dsimp only
  refine (Same.refl _).bind fun _ => (Same.refl _).bind fun alpha => (same_commitH _ _ _).bind fun _ =>
    (same_openingH _ _ _ _ _ _ _ _).bind fun first => ?_
  refine (same_seqH (g := Seg.switch v d rho start)
    (fun acc i => same_switchH T startF b e o r m blind alpha first acc i v d rho start)
    (List.finRange c.nRounds) []).bind fun _ => ?_
  refine (same_commitH _ _ _).bind fun _ => (same_commitH _ _ _).bind fun _ =>
      (same_send _ _ _).bind fun _ => (Same.refl _).bind fun _ => (same_send _ _ _).bind fun _ => ?_
  refine (same_seq _ _ ?_).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ =>
    (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => ?_
  · rw [List.forall₂_iff_get]
    exact ⟨by simp, fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_ofFn]; exact same_send _ _ _⟩
  have hs := fun tail target => same_roundsH 2 0 tail (List.ofFn fun j => List.ofFn (v.finalRounds j)) [] target
    (messageClaim v d rho start)
  simp only [List.length_ofFn] at hs
  exact (hs _ _).bind fun _ => Same.refl _

theorem seq_val_length {α : Type} : ∀ (ss : List (Seg α)) (R : List Half), ((Seg.seq ss).val R).length = ss.length
  | [], _ => rfl
  | _ :: ss, R => by
    simp only [Seg.seq, Seg.val_bind, Seg.ret, List.length_cons, seq_val_length ss]

theorem hasTrees_seq_nil {α : Type} : ∀ (ss : List (Seg α)), (∀ s ∈ ss, HasTrees s []) → HasTrees (Seg.seq ss) []
  | [], _ => hasTrees_ret _
  | s :: ss, h => (h s (by simp)).skip fun _ =>
      (hasTrees_seq_nil ss fun s hs => h s (by simp [hs])).skip fun _ => hasTrees_ret _

/-- The real opening on the challenges `W`, its point read from them. -/
abbrev whirOf (W : WhirDraws) : Seg WhirDraws :=
  Seg.whir (realD T startF b e o r m blind W (vecOf W.finalPoint _)) (drawsOf (c := c) W) (rhoOf W)
    (startF W.alpha)

/-- **The honest opening moves as the opening on the real disclosure**, with the rows of its
trees put in, wherever it reads what the whole opening `W` read. -/
theorem whirH_eq (W : WhirDraws) (R : List Half) (hW : W = (whirOf T startF b e o r m blind W).val R) :
    (Seg.whirH T startF b e o r m blind).mv R =
      withRows (honestRows (drawsOf W) T b e o r m blind) 1 ((whirOf T startF b e o r m blind W).mv R) := by
  unfold whirOf Seg.whir at hW
  unfold whirOf Seg.whirH Seg.whir
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_act (x := .dup) id) rfl ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) hasTrees_ef rfl ?_
  rw [Seg.val_bind] at hW
  generalize Seg.ef.val _ = alpha at hW ⊢
  generalize List.drop _ R = R at hW ⊢
  have hα : W.alpha = alpha := by conv_lhs => rw [hW]
                                  rfl
  subst hα
  refine Seg.mv_bind_rows (same_commitH _ _ _) (hasTrees_commit _ _)
    (commitH_eq _ _ (honestRows_agree _ _ _ _ _ _ _ (by omega) fun j hj => absurd hj (by omega)) _) ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  simp only [List.length_singleton]
  -- the first batch
  refine Seg.mv_bind_rows (same_openingH _ _ _ _ _ _ _ _) (hasTrees_opening _ _ _) ?_ ?_
  · rw [withRows_of_trees _ _ _ (hasTrees_opening _ _ _ _)]
    have hw : weights (drawsOf (c := c) W) (rhoOf W) (startF W.alpha) 0 = startF W.alpha := by
      simp only [weights, Fin.cases_zero]
    have ht := table_agree T (d := drawsOf (c := c) (partialW W.alpha (0, []) [])) (d' := drawsOf (c := c) W)
      (n := 0) fun j hj => absurd hj (by omega)
    refine openingH_eq _ _ _ _ _ _ ((realD T startF b e o r m blind W (vecOf W.finalPoint _)).pre.batches 0)
      (E := (drawsOf (c := c) W).eps 0) (P := ordinaryTails (drawsOf W) (rhoOf W) (startF W.alpha) T 0)
      ?_ fun j k => ?_
    · simp only [drawsOf, Fin.val_zero, ite_true]
      conv_lhs => rw [hW]
      rfl
    · simp only [ordinaryTails, Fin.val_zero, hw, ht]
      congr 1
      funext l
      simp only [drawsOf, Fin.val_zero, ite_true, vecOf]
      conv_lhs => rw [hW]
      rfl
  rw [Seg.val_bind] at hW
  generalize (Seg.opening _ _ _).val _ = first at hW ⊢
  generalize List.drop _ R = R at hW ⊢
  have hf : W.first = first := by conv_lhs => rw [hW]
                                  rfl
  subst hf
  -- the code switches
  set V := realD T startF b e o r m blind W (vecOf W.finalPoint (Base.finalVars c)) with hV
  set G := Seg.seq ((List.finRange c.nRounds).map (Seg.switch V (drawsOf (c := c) W) (rhoOf W) (startF W.alpha)))
    with hG
  have hS : W.switches = G.val (R.take (draws G.pat)) := by
    conv_lhs => rw [hW]
    rfl
  have hlen : W.switches.length = c.nRounds := by rw [hS, hG, seq_val_length]; simp
  have hs := hasTrees_seq ((List.finRange c.nRounds).map (Seg.switch V (drawsOf (c := c) W) (rhoOf W) (startF W.alpha)))
    ((List.finRange c.nRounds).map fun i => switchTrees c i.val) (by
      simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun i _ => hasTrees_switch _ _ _ _ i)
  refine Seg.mv_bind_rows (same_seqH (g := Seg.switch V (drawsOf (c := c) W) (rhoOf W) (startF W.alpha))
    (fun acc i => same_switchH T startF b e o r m blind W.alpha W.first acc i _ _ _ _) _ _) hs ?_ ?_
  · have := seqH_eq (fun acc i => same_switchH T startF b e o r m blind W.alpha W.first acc i V
      (drawsOf (c := c) W) (rhoOf W) (startF W.alpha)) (A := honestRows (drawsOf W) T b e o r m blind)
      (k₀ := 2) (m := 2) ([], [], 0, 0, [])
      (fun acc i sw => acc = W.switches.take i.val ∧ W.switches.getD i.val ([], [], 0, 0, []) = sw)
      (fun i => ⟨_, hasTrees_switch _ _ _ _ i, rfl⟩) (fun acc i R' ⟨hacc, hsw⟩ => by
        subst hacc
        rw [List.length_take, min_eq_left (by omega), show 2 + 2 * i.val = 2 * i.val + 2 by ring]
        exact switchH_eq T startF b e o r m blind W _ i R' (by omega) hsw) (List.finRange c.nRounds) []
      (R.take (draws G.pat)) fun k hk => ?_
    · simpa using this
    · rw [← hG, ← hS]
      simp at hk ⊢
  rw [Seg.val_bind] at hW
  rw [← hS] at hW ⊢
  generalize List.drop _ R = R at hW ⊢
  have hoff : 1 + 1 + ([] : List Shape).length +
      ((List.finRange c.nRounds).map fun i => switchTrees c i.val).flatten.length = 2 * c.nRounds + 2 := by
    simp [switchTrees, List.length_flatten, Function.comp_def]; ring
  rw [hoff]
  -- the base case: the challenges so far hold every stage
  have U1 : Upto (2 * c.nRounds + 1) (drawsOf (c := c) (partialW W.alpha W.first W.switches)) (drawsOf W)
      (rhoOf (partialW W.alpha W.first W.switches)) (rhoOf W) :=
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun j _ => ⟨rfl, by simp [drawsOf, partialW], rfl⟩⟩
  refine Seg.mv_bind_rows (same_commitH _ _ _) (hasTrees_commit _ _)
    (commitH_eq _ _ (honestRows_agree _ _ _ _ _ _ _ (by omega) fun j _ => rfl) _) ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  simp only [List.length_singleton]
  refine Seg.mv_bind_rows (same_commitH _ _ _) (hasTrees_commit _ _)
    (commitH_eq _ _ (honestRows_agree _ _ _ _ _ _ _ (by omega) fun j _ => rfl) _) ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  simp only [List.length_singleton]
  rw [realD_blindClaim T startF b e o r m blind (vecOf W.finalPoint _) 0 U1 rfl]
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_send _ _) rfl ?_
  rw [Seg.val_bind] at hW
  simp only [Seg.sendEFs] at hW ⊢
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) hasTrees_ef rfl ?_
  rw [Seg.val_bind] at hW
  generalize Seg.ef.val _ = gamma at hW ⊢
  generalize List.drop _ R = R at hW ⊢
  have hg : W.gamma = gamma := by conv_lhs => rw [hW]
                                  rfl
  subst hg
  have hm := realD_message T startF b e o r m blind (vecOf W.finalPoint _) 0 (W' := ⟨W.alpha, W.first, W.switches,
    W.gamma, [], 0, [], []⟩) U1 rfl rfl
  rw [hm.1, hm.2]
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_send _ _) rfl ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_seq_nil _ fun s hs => ?_) rfl ?_
  · simp only [List.mem_ofFn] at hs
    obtain ⟨_, rfl⟩ := hs
    exact hasTrees_send _ _
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_grind _) rfl ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_indices _ _) rfl ?_
  rw [Seg.val_bind] at hW
  generalize (Seg.indices _ _).val _ = positions at hW ⊢
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_reveal _ _ _) rfl ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_act (x := .dup) id) rfl ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) hasTrees_ef rfl ?_
  rw [Seg.val_bind] at hW
  generalize Seg.ef.val _ = combination at hW ⊢
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_act (x := .dup) id) rfl ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_indices _ _) rfl ?_
  rw [Seg.val_bind] at hW
  generalize (Seg.indices _ _).val _ = maskPositions at hW ⊢
  generalize List.drop _ R = R at hW ⊢
  refine Seg.mv_bind_rows_skip (Same.refl _) (hasTrees_reveal _ _ _) rfl ?_
  rw [Seg.val_bind] at hW
  generalize List.drop _ R = R at hW ⊢
  -- the last sumcheck
  set W₂ : WhirDraws := ⟨W.alpha, W.first, W.switches, W.gamma, [], 0, [], []⟩ with hW₂
  have hmc := realD_messageClaim T startF b e o r m blind (vecOf W.finalPoint _) 0 (W' := W₂) U1 rfl rfl
  have hrel := realD_relation T startF b e o r m blind (vecOf W.finalPoint _) 0 (W' := W₂) U1 rfl
  have hsec := realD_secret T startF b e o r m (W' := W₂) U1 rfl
  have hgam : (drawsOf (c := c) W₂).gamma = (drawsOf (c := c) W).gamma := rfl
  rw [hmc, hrel, hsec, hgam]
  have hs := fun tail target => same_roundsH 2 0 tail (List.ofFn fun j => List.ofFn (V.finalRounds j)) [] target
    (messageClaim V (drawsOf (c := c) W) (rhoOf W) (startF W.alpha))
  simp only [List.length_ofFn] at hs
  refine Seg.mv_bind_rows_ret (hs _ _) ?_
  rw [withRows_of_trees _ _ _ (hasTrees_rounds _ _ _ _ _)]
  have hr := roundsH_eq 2 0 (finalTail (c := c) (relation (drawsOf W) (rhoOf W) (startF W.alpha) V.pre)
    (List.ofFn (blind + (drawsOf (c := c) W).gamma •
      secret (drawsOf W) (honest (drawsOf W) (rhoOf W) (startF W.alpha) T) b e o r m).1))
    (List.ofFn fun j => List.ofFn (V.finalRounds j)) [] (messageClaim V (drawsOf (c := c) W) (rhoOf W) (startF W.alpha))
  simp only [List.length_ofFn] at hr
  refine hr _ fun j hj => ?_
  have hfp : W.finalPoint = (Seg.rounds 2 0 (List.ofFn fun j => List.ofFn (V.finalRounds j))
      (messageClaim V (drawsOf (c := c) W) (rhoOf W) (startF W.alpha))).val
      (R.take (draws (Seg.rounds 2 0 (List.ofFn fun j => List.ofFn (V.finalRounds j))
        (messageClaim V (drawsOf (c := c) W) (rhoOf W) (startF W.alpha))).pat)) := by
    conv_lhs => rw [hW]
    rfl
  rw [← hfp]
  have hlen : W.finalPoint.length = Base.finalVars c := by rw [hfp, rounds_val_length, List.length_ofFn]
  have hj' : (W.finalPoint.take j).length = j := by simp; omega
  simp only [List.nil_append, finalTail, hj', hj, dite_true, List.getElem_ofFn, product_take]
  rfl

/-! ## The honest opening's moves are fixed by the challenges before them -/

theorem full_commitH (rows : ℕ → List F) (width height : ℕ) : Full (Seg.commitH rows width height) :=
  full_act _

theorem openingH_pat {n : ℕ} (bits : ℕ) (target : EF) (m' : ℕ) (rel : Relation) (T' : List EF)
    (r' : Batch.Coins n (zkWhirEll - 1) EF) :
    (Seg.openingH bits target m' rel T' r').pat = (Seg.opening bits 0 (0 : Batch.View n (zkWhirEll - 1))).pat :=
  (same_openingH _ _ _ _ _ _ _ _).1

theorem reveal_pat (trees : List ℕ) (n : ℕ) (js : List ℕ) :
    (Seg.reveal trees n js).pat = (Seg.reveal trees n []).pat := rfl

theorem full_switchH (alpha : EF) (first : EF × List EF) (prev : List SwitchDraws) (i : Switch c) :
    Full (Seg.switchH T startF b e o r m blind alpha first prev i) := by
  unfold Seg.switchH
  refine (full_commitH _ _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_commitH _ _ _).bind' (fun _ => rfl) fun _ => ?_
  refine (full_efs _).bind' (fun _ => by simp only [Seg.bind, Seg.ret, openingH_pat, sendEFs_pat, reveal_pat])
    fun _ => ?_
  refine (full_sendEFs _ _).bind' (fun _ => by simp only [Seg.bind, Seg.ret, openingH_pat, reveal_pat])
    fun _ => ?_
  refine (full_grind _).bind' (fun _ => by simp only [Seg.bind, Seg.ret, openingH_pat, reveal_pat])
    fun _ => ?_
  refine (full_indices _ _).bind' (fun _ => by simp only [Seg.bind, Seg.ret, openingH_pat, reveal_pat])
    fun _ => ?_
  refine (full_reveal _ _ _).bind' (fun _ => by simp only [Seg.bind, Seg.ret, openingH_pat])
    fun _ => ?_
  refine (full_act _).bind' (fun _ => by simp only [Seg.bind, Seg.ret, openingH_pat])
    fun _ => ?_
  refine full_ef.bind' (fun _ => by simp only [Seg.bind, Seg.ret, openingH_pat]) fun _ => ?_
  exact (full_openingH _ _ _ _ _ _).bind' (fun _ => rfl) fun _ => full_ret _

theorem full_seqH {α ι : Type} {f : List α → ι → Seg α} {g : ι → Seg α} (hs : ∀ acc i, Same (f acc i) (g i))
    (hf : ∀ acc i, Full (f acc i)) : ∀ (is : List ι) (acc : List α), Full (Seg.seqH f is acc)
  | [], _ => full_ret _
  | i :: is, acc => (hf acc i).bind' (fun a => by
        simp only [Seg.bind, Seg.ret, (same_seqH hs is (acc ++ [a])).1, (same_seqH hs is (acc ++ [_])).1])
      fun a => (full_seqH hs hf is _).bind' (fun _ => rfl) fun _ => full_ret _

/-- `s` makes moves fixed by the challenges before them, on the schedule and reads of `t`. -/
def FullLike {α : Type} (s t : Seg α) : Prop := Full s ∧ Same s t

theorem FullLike.bind {α β : Type} {s t : Seg α} {f g : α → Seg β} (hs : FullLike s t)
    (hf : ∀ a, FullLike (f a) (g a))
    (hg : ∀ a, (g a).pat = (g (t.val (List.replicate (draws t.pat) default))).pat) :
    FullLike (s.bind f) (t.bind g) := by
  obtain ⟨hfs, hp, hv⟩ := hs
  refine ⟨hfs.bind' (fun a => ?_) fun a => (hf a).1, Same.bind (s := s) ⟨hp, hv⟩ fun a => (hf a).2⟩
  rw [(hf a).2.1, hg a, hp, hv, ← (hf _).2.1]

theorem causal_bind_like {α β : Type} {s t : Seg α} {f g : α → Seg β} (hs : FullLike s t)
    (hf : ∀ a, Causal (f a).pat (f a).mv ∧ Same (f a) (g a))
    (hg : ∀ a, (g a).pat = (g (t.val (List.replicate (draws t.pat) default))).pat) :
    Causal (s.bind f).pat (s.bind f).mv ∧ Same (s.bind f) (t.bind g) := by
  obtain ⟨hfs, hp, hv⟩ := hs
  refine ⟨causal_bind hfs (fun a => ?_) fun a => (hf a).1, Same.bind (s := s) ⟨hp, hv⟩ fun a => (hf a).2⟩
  rw [(hf a).2.1, hg a, hp, hv, ← (hf _).2.1]

theorem fullLike_ret {α : Type} (a : α) : FullLike (Seg.ret a) (Seg.ret a) := ⟨full_ret _, Same.refl _⟩

theorem fullLike_seqH {α ι : Type} {f : List α → ι → Seg α} {g : ι → Seg α} (hs : ∀ acc i, Same (f acc i) (g i))
    (hf : ∀ acc i, Full (f acc i)) (is : List ι) (acc : List α) :
    FullLike (Seg.seqH f is acc) (Seg.seq (is.map g)) :=
  ⟨full_seqH hs hf is acc, same_seqH hs is acc⟩

theorem full_whirH : Full (Seg.whirH T startF b e o r m blind) := by
  refine (?_ : FullLike _ (Seg.whir (silent (c := c)) (drawsOf (c := c) (partialW 0 (0, []) [])) 0
    ⟨0, [], [], []⟩)).1
  unfold Seg.whirH Seg.whir
  refine FullLike.bind ⟨full_act _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_ef, Same.refl _⟩ (fun alpha => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_commitH _ _ _, same_commitH _ _ _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_openingH _ _ _ _ _ _, same_openingH _ _ _ _ _ _ _ _⟩ (fun first => ?_) fun _ => rfl
  refine FullLike.bind (fullLike_seqH (fun acc i => same_switchH T startF b e o r m blind alpha first acc i _ _ _ _)
    (fun acc i => full_switchH T startF b e o r m blind alpha first acc i) _ _) (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_commitH _ _ _, same_commitH _ _ _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_commitH _ _ _, same_commitH _ _ _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_sendEFs _ _, same_send _ _ _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_ef, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_sendEFs _ _, same_send _ _ _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_seq _ ?_, same_seq _ _ ?_⟩ (fun _ => ?_) fun _ => rfl
  · simp only [List.mem_ofFn]; rintro _ ⟨_, rfl⟩; exact full_sendEFs _ _
  · rw [List.forall₂_iff_get]
    exact ⟨by simp, fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_ofFn]; exact same_send _ _ _⟩
  refine FullLike.bind ⟨full_grind _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_indices _ _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_reveal _ _ _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_act _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_ef, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_act _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_indices _ _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  refine FullLike.bind ⟨full_reveal _ _ _, Same.refl _⟩ (fun _ => ?_) fun _ => rfl
  have hs := fun tail target => same_roundsH 2 0 tail
    (List.ofFn fun j => List.ofFn ((silent (c := c)).finalRounds j)) [] target
    (messageClaim (silent (c := c)) (drawsOf (c := c) (partialW 0 (0, []) [])) 0 ⟨0, [], [], []⟩)
  simp only [List.length_ofFn] at hs
  exact FullLike.bind ⟨full_roundsH _ _ _ _ _ _, hs _ _⟩ (fun _ => fullLike_ret _) fun _ => rfl

end

end LeanVM.Hiding
