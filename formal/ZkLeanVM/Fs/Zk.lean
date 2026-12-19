module

public import ZkLeanVM.Fs.KeptZk
public import ZkLeanVM.Fs.RoundsZk
public import ZkLeanVM.Fs.VerifyZk
public import ZkLeanVM.Fs.Plain

@[expose] public section

/-!
# The verifier of a masked proof, round by round

After the commitment the verifier draws the point the pads are read at, then `gamma` and `beta`,
runs the masked LogUp, the AIR's masked sumcheck and its line, draws the public input's point,
batches the checks on the pads (`finish`) and opens the commitment on the statements and the
pads' claim (`zkTailP`). A polynomial of the committed word holds the pads: pad `j` is the weight
the opening gives it, summed against the polynomial (`padAt`). What the hiding opening is to
establish is `ZkHoldsW`; it gives the statements on the values the forms stand for, and every
check of the ledger (`holds_of_zkHoldsW`, `finish_sound_local`).
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup ZkLeanVM.Air ZkLeanVM.Vm

variable {α β : Type} {ε : ℚ}

/-! ## The checks, on pads that are not cut off -/

/-- **If the claim `finish` leaves is true, every check holds**, on any pads: the checks read
the pads the ledger counts. -/
theorem finish_sound_local (pad : ℕ → EF) (l : Ledger)
    (hloc : ∀ r ∈ l.relations, Local l.next r) (eta : EF)
    (hclaim : padDot pad (finishOut l eta).1 = (finishOut l eta).2)
    (heta : eta ∉ coeffsBad (l.relations.map (padEval pad))
      (List.replicate l.relations.length 0)) :
    ∀ r ∈ l.relations, padEval pad r = 0 := by
  have hagree : ∀ r ∈ l.relations,
      padEval (fun i => if i < l.next then pad i else 0) r = padEval pad r := fun r hr =>
    hloc r hr _ pad fun i hi => by simp [hi]
  have hcut : ∀ i, l.next ≤ i → (fun i => if i < l.next then pad i else 0) i = 0 :=
    fun i hi => by simp; omega
  have hsize : (finishOut l eta).1.size = l.next := by
    have := (finish_fold (fun i => if i < l.next then pad i else 0)
      (List.zip l.relations (powers eta l.relations.length)) (Array.replicate l.next 0) 0
      (by simpa using hcut)).1
    simpa [finishOut] using this
  have hdot : padDot (fun i => if i < l.next then pad i else 0) (finishOut l eta).1
      = padDot pad (finishOut l eta).1 :=
    Finset.sum_congr rfl fun j hj => by
      rw [hsize, Finset.mem_range] at hj
      simp [hj]
  intro r hr
  rw [← hagree r hr]
  refine finish_sound _ l hcut eta (hdot.trans hclaim) ?_ r hr
  rwa [List.map_congr_left hagree]

/-! ## The statements' forms -/

section Forms
variable {V : Type} [LinearValue V] {Q : V → Prop}

omit [LinearValue V] in
theorem valuesAt_all {known : List (ℕ × V)} (h : ∀ p ∈ known, Q p.2) (cb : ℕ) :
    ∀ v ∈ valuesAt known cb, Q v.2 := by
  intro v hv
  simp only [valuesAt, List.mem_map] at hv
  obtain ⟨p, hp, rfl⟩ := hv
  exact h p (List.mem_mergeSort.mp hp)

omit [LinearValue V] in
theorem indexed_all {evals : List V} (h : ∀ a ∈ evals, Q a) : ∀ p ∈ indexed evals, Q p.2 := by
  intro p hp
  simp only [indexed, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have := List.mem_zipIdx hq
  exact h q.1 (by rw [this.2.2]; exact List.getElem_mem _)

theorem tableStatements_all (hc : ∀ c, Q (LinearValue.const c)) (n lb : ℕ) (z sc : List EF)
    (off : ℕ) (x : Table × ℕ) {known : List (ℕ × V)} {evals : List V}
    (hk : ∀ p ∈ known, Q p.2) (he : ∀ a ∈ evals, Q a) :
    ∀ st ∈ tableStatements n lb z sc off x known evals, ∀ v ∈ st.values, Q v.2 := by
  intro st hst v hv
  have hd : ∀ p ∈ indexed (evals.drop x.1.nColumns), Q p.2 :=
    indexed_all fun a ha => he a (List.mem_of_mem_drop ha)
  have ht : ∀ p ∈ indexed (evals.take x.1.nColumns), Q p.2 :=
    indexed_all fun a ha => he a (List.mem_of_mem_take ha)
  simp only [tableStatements, List.mem_append, List.mem_singleton] at hst
  rcases hst with ((hst | rfl) | hst) | rfl
  · split at hst
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;>
        · rw [List.mem_singleton.mp hv]
          exact hc _
    · exact absurd hst List.not_mem_nil
  · exact valuesAt_all hk _ v hv
  · split at hst
    · exact absurd hst List.not_mem_nil
    · rw [List.mem_singleton.mp hst] at hv
      exact valuesAt_all hd _ v hv
  · exact valuesAt_all ht _ v hv

/-- **Every value of the statements is a claim of LogUp, an evaluation of a column, or public.** -/
theorem globalStatements_all (hc : ∀ c, Q (LinearValue.const c)) (n logMemory lb : ℕ)
    (wh : List (Table × ℕ)) {claims : LogupClaims V} (sc : List EF) {colEvals : List V}
    (pm : List EF) (pmEval : EF) (hclaims : AllClaims Q claims) (hcol : ∀ a ∈ colEvals, Q a) :
    ∀ st ∈ globalStatements n logMemory lb wh claims sc colEvals pm pmEval,
      ∀ v ∈ st.values, Q v.2 := by
  obtain ⟨h1, h2, h3, -, -, h6⟩ := hclaims
  have hfold : ∀ (l : List (Table × ℕ)) (s : List (Statement V) × ℕ × ℕ),
      (∀ st ∈ s.1, ∀ v ∈ st.values, Q v.2) →
      ∀ st ∈ (l.foldl (stackStep n logMemory lb wh claims sc colEvals) s).1,
        ∀ v ∈ st.values, Q v.2 := by
    intro l
    induction l with
    | nil => exact fun s hs => hs
    | cons x l ih =>
      intro s hs
      rw [List.foldl_cons]
      refine ih _ fun st hst => ?_
      rcases List.mem_append.mp hst with hst | hst
      · exact hs st hst
      · refine tableStatements_all hc _ _ _ _ _ _ (fun p hp => ?_)
          (fun a ha => hcol a (List.mem_of_mem_drop (List.mem_of_mem_take ha))) st hst
        rw [List.getD_eq_getElem?_getD] at hp
        cases hk : claims.columnEvals[s.2.1]? with
        | none => rw [hk] at hp; exact absurd hp List.not_mem_nil
        | some known => rw [hk] at hp; exact h6 known (List.mem_of_getElem? hk) p hp
  rw [globalStatements_eq]
  refine hfold wh _ fun st hst v hv => ?_
  simp only [firstStatements, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  · rcases hv with rfl | rfl
    · exact h1
    · exact h2
  · rw [hv]
    exact hc _
  · rw [hv]
    exact h3

end Forms

theorem found_map {V W : Type} {x : Table × ℕ} {known : List (ℕ × V)} (f : V → W)
    (h : Found x known) : Found x (known.map fun e => (e.1, f e.2)) := by
  refine ⟨fun y hy c hc => ?_, fun p hp => ?_, by simpa using h.2.2⟩
  · have := h.1 y hy c hc
    rw [List.find?_map]
    simpa [Function.comp_def] using this
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact h.2.1 q hq

/-- **The statements of a masked proof have at most `maxValues` values.** -/
theorem globalStatements_valueCount_zk {n logMemory lb he hx hp : ℕ} {claims : LogupClaims Affine}
    {sc pm : List EF} {colForms : List Affine} {pmEval : EF}
    (hfound : List.Forall₂ Found (wh3 he hx hp) claims.columnEvals) :
    valueCount ((globalStatements n logMemory lb (wh3 he hx hp) claims sc colForms pm
      pmEval).map (·.constants)) ≤ maxValues := by
  have e : ∀ l : List (Statement Affine), valueCount (l.map (·.constants))
      = valueCount (l.map (stmtSem (LinearSem.pads fun _ => 0))) := fun l => by
    simp [valueCount, Statement.constants, stmtSem, Function.comp_def]
  rw [e, globalStatements_sem]
  refine globalStatements_valueCount ?_
  simp only [claimsSem]
  exact List.forall₂_map_right_iff.mpr (hfound.imp fun _ _ h => found_map _ h)

/-- **The statements of a masked proof select blocks within the polynomial**, read on any pads. -/
theorem globalStatements_inRange_zk {n logMemory lb he hx hp : ℕ} {claims : LogupClaims Affine}
    {sc pm : List EF} {colForms : List Affine} {pmEval : EF}
    (hfound : List.Forall₂ Found (wh3 he hx hp) claims.columnEvals)
    (hn : stackedSize logMemory lb (wh3 he hx hp) ≤ 2 ^ n) (hpm : pm.length ≤ logMemory)
    (pad : ℕ → EF) :
    ∀ st ∈ globalStatements n logMemory lb (wh3 he hx hp) claims sc colForms pm pmEval,
      InRange n (stmtSem (LinearSem.pads pad) st) := by
  intro st hst
  refine globalStatements_inRange (claims := claimsSem (LinearSem.pads pad) claims) ?_ hn hpm _
    (by rw [← globalStatements_sem]; exact List.mem_map_of_mem hst)
  simp only [claimsSem]
  exact List.forall₂_map_right_iff.mpr (hfound.imp fun _ _ h => found_map _ h)

/-! ## What the hiding opening establishes -/

/-- **Pad `j` in a polynomial**: the weight the opening gives the pad, summed over the cube
against the polynomial. -/
def padAt (firstCell : ℕ) (zeta : List EF) (n : ℕ) (P : List EF) (j : ℕ) : EF :=
  cubeSum n fun y =>
    ((⟨firstCell, zeta, [], 0, []⟩ : PadClaim).term j 1 n).evaluate y * evalMultilinearByEvals P y

/-- **What a masked statement and the pads' claim say of a polynomial, in the verifier's
weights**: each value is the weighted sum of the polynomial plus its correction, a multiple of
a pad; and the pads against the covector give the target. -/
def ZkHoldsW (P : List EF) (n : ℕ) (statement : List SparseStatement) (pads : PadClaim) : Prop :=
  (∀ x ∈ List.zip (statement.flatMap fun s => s.values.map fun v => (s, v)) pads.corrections,
    x.1.2.2 = (cubeSum x.1.1.totalNumVariables fun y =>
        weightAt x.1.1 x.1.2.1 y * evalMultilinearByEvals P y)
      + match x.2 with
        | some (pad, scale) => scale * padAt pads.firstCell pads.zeta n P pad
        | none => 0)
    ∧ padDot (padAt pads.firstCell pads.zeta n P) pads.covector.toArray = pads.target

/-- The correction of a form. -/
def correctionOf (form : Affine) : Option (ℕ × EF) :=
  match form.pads with
  | [(pad, coeff)] => some (pad, 0 - coeff)
  | _ => none

theorem zip_corrections (sts : List (Statement Affine)) :
    List.zip ((sts.map (·.constants)).flatMap fun s => s.values.map fun v => (s, v))
        (statementCorrections sts)
      = sts.flatMap fun st => st.values.map fun v =>
          ((st.constants, (v.1, v.2.constant)), correctionOf v.2) := by
  induction sts with
  | nil => rfl
  | cons st sts ih =>
    have ih' : List.zip ((sts.map (·.constants)).flatMap fun s => s.values.map fun v => (s, v))
        (sts.flatMap fun s => s.values.map fun (x : ℕ × Affine) => correctionOf x.2) = _ := ih
    simp only [statementCorrections, List.map_cons, List.flatMap_cons]
    rw [List.zip_append (by simp [Statement.constants])]
    congr 1
    simp only [Statement.constants, List.map_map]
    rw [List.zip_map']
    rfl

/-- **What the hiding opening establishes gives the statements and the pads' claim**: the
statements on the values the forms stand for, on the pads the polynomial holds. -/
theorem holds_of_zkHoldsW {P : List EF} {n : ℕ} (hP : P.length = 2 ^ n)
    {sts : List (Statement Affine)} {firstCell : ℕ} {zeta : List EF} {covector : Array EF}
    {target : EF} (hone : ∀ st ∈ sts, ∀ v ∈ st.values, v.2.pads.length ≤ 1)
    (hrange : ∀ st ∈ sts, InRange n (stmtSem (LinearSem.pads (padAt firstCell zeta n P)) st))
    (h : ZkHoldsW P n (sts.map (·.constants))
      ⟨firstCell, zeta, covector.toList, target, statementCorrections sts⟩) :
    (∀ st ∈ sts, (stmtSem (LinearSem.pads (padAt firstCell zeta n P)) st).Holds P)
      ∧ padDot (padAt firstCell zeta n P) covector = target := by
  obtain ⟨hv, hd⟩ := h
  refine ⟨fun st hst => ?_, by simpa using hd⟩
  rw [← holdsW_iff_of_inRange hP (hrange st hst)]
  intro v hv'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv'
  have key := hv ((st.constants, (e.1, e.2.constant)), correctionOf e.2) (by
    rw [zip_corrections]
    exact List.mem_flatMap.mpr ⟨st, hst, List.mem_map_of_mem he⟩)
  have hlen := hone st hst e he
  show padEval _ e.2 = cubeSum st.constants.totalNumVariables fun y =>
    weightAt st.constants e.1 y * evalMultilinearByEvals P y
  dsimp only at key
  unfold correctionOf at key
  unfold padEval
  match hp : e.2.pads with
  | [] =>
    rw [hp] at key
    simpa using key
  | [(p, c)] =>
    rw [hp] at key
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linear_combination key
  | _ :: _ :: _ =>
    rw [hp] at hlen
    simp at hlen

/-! ## The forms of the AIR's sum read the pads spent -/

theorem claimed_congr {V : Type} [LinearValue V] (S S' : LinearSem V) (gamma : EF)
    {pns pds : List V} (hn : ∀ v ∈ pns, S.sem v = S'.sem v)
    (hd : ∀ v ∈ pds, S.sem v = S'.sem v) :
    ∀ (ts : List Table) (idx : ℕ),
      claimed S gamma pns pds ts idx = claimed S' gamma pns pds ts idx
  | [], _ => rfl
  | t :: ts, idx => by
    have h1 : pns[idx]?.map S.sem = pns[idx]?.map S'.sem := by
      cases h : pns[idx]? with
      | none => rfl
      | some v => simp [hn v (List.mem_of_getElem? h)]
    have h2 : pds[idx]?.map S.sem = pds[idx]?.map S'.sem := by
      cases h : pds[idx]? with
      | none => rfl
      | some v => simp [hd v (List.mem_of_getElem? h)]
    simp only [claimed, h1, h2, claimed_congr S S' gamma hn hd ts (idx + 1)]

theorem local_airInitialSum {N : ℕ} {claims : LogupClaims Affine}
    (h : AllClaims (fun a => Local N a) claims) (gamma : EF) (A : List EF) :
    Local N (airInitialSum claims gamma A) := by
  intro pad pad' hp
  have h2 : ∀ t ∈ tables, 2 ≤ t.nConstraints := fun t ht => (tables_shape t ht).2.1
  show (LinearSem.pads pad).sem _ = (LinearSem.pads pad').sem _
  rw [sem_airInitialSum _ _ _ _ h2, sem_airInitialSum _ _ _ _ h2,
    claimed_congr _ (LinearSem.pads pad') gamma (fun v hv => h.2.2.2.1 v hv pad pad' hp)
      (fun v hv => h.2.2.2.2.1 v hv pad pad' hp)]

/-! ## The checks batched, for each candidate -/

/-- **`finish`, for the candidates**: the challenge that batches the checks is bad for few
values, the ledger holding at most `R + 1` checks. -/
theorem E_finishP_cs (l : Ledger) {L R : ℕ} (cs : List (List EF)) (hcs : cs.length ≤ L)
    (padOf : List EF → ℕ → EF) (hl : l.relations.length ≤ R + 1) {κ : ℚ} (hκ : 0 ≤ κ)
    {K : (List EF × EF) × Ledger → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (h : List Ev) (v : View)
    (hK : ∀ eta h' v', h <+: h' →
      (∀ Pol ∈ cs, eta ∉ coeffsBad (l.relations.map (padEval (padOf Pol)))
        (List.replicate l.relations.length 0)) →
      K (((finishOut l eta).1.toList, (finishOut l eta).2), l) h' v' ≤ κ) :
    E ε (finishP.run l) K h v ≤ κ + ((L * R : ℕ) : ℚ) / (Fintype.card EF : ℚ) := by
  obtain ⟨S, hS, hSA⟩ := exists_bad_all_le cs hcs R
    (fun Pol eta => eta ∉ coeffsBad (l.relations.map (padEval (padOf Pol)))
      (List.replicate l.relations.length 0)) fun Pol _ =>
      ⟨_, card_coeffsBad_le (by simpa using hl) (by simpa using hl), fun _ h => h⟩
  exact (E_finishP l S hκ hK1 h v fun eta h' v' hp hη => hK eta h' v' hp (hSA eta hη)).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hS) (Nat.cast_nonneg _)))

/-! ## The verifier after the pads' point -/

/-- The verifier of a masked proof, after the point the pads are read at is drawn. -/
def zkTailP (bytecode publicInput : List F) (logMemory he hx hp stackedNVars firstCell : ℕ)
    (cfg : WhirConfig) (root : List F) (padZeta : List EF) : VP Unit := do
  let gamma ← sampleEFP
  duplexP
  let beta ← sampleEFsP 4
  let ((statements, covector, target), _) ←
    (zkArgumentP publicInput gamma beta logMemory bytecode (wh3 he hx hp)
      (((wh3 he hx hp).map (·.2)).foldl max 0) stackedNVars).run {}
  let pads : PadClaim :=
    { firstCell, zeta := padZeta, covector, target,
      corrections := statementCorrections statements }
  let _ ← verifyZkWhirP cfg root (statements.map (·.constants)) (some pads)
  fullyConsumedP

set_option maxHeartbeats 3200000 in
/-- **The verifier of a masked proof after the pads' point, round by round.** `cs` are
polynomials fixed at the commitment, at most `L`, each with its pads (`padOf`); `Nc` bounds the
bus's cells and `R` the checks of the ledger. Each group of challenges is bad for one of them
with probability at most `ε`. At the opening, if no polynomial of `cs` satisfies the statements
and the pads' claim on its pads, at most `κ` escapes (`hopen`); and if one does, on which every
check holds and of which no challenge was bad, nothing escapes after (`hwin`). -/
theorem E_zkTail (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L Nc R : ℕ}
    {bytecode publicInput : List F} (hpub : publicInput.length = publicInputLen)
    (hbc : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    {logMemory he hx hp : ℕ} (hlog : 16 ≤ logMemory)
    (hpad : max (((wh3 he hx hp).map (·.2)).foldl max 0) (Nat.log2 bytecode.length - 4)
      ≤ logMemory)
    (cs : List (List EF)) (hcs : cs.length ≤ L) (padOf : List EF → ℕ → EF)
    (hNc : 2 ^ candN bytecode logMemory he hx hp ≤ Nc) (hNc2 : Nc ^ 2 < Fintype.card EF)
    (hR : 2 * (candN bytecode logMemory he hx hp - 5) + 4 ≤ R)
    (hε₁ : (5 * (L * Nc : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (32 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + ((L * (3 + R) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (nv firstCell : ℕ)
    (hnv : stackedSize logMemory (Nat.log2 bytecode.length - 4) (wh3 he hx hp) ≤ 2 ^ nv)
    (cfg : WhirConfig) (root : List F) (padZeta : List EF)
    {K : Unit → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1) (h : List Ev)
    (hopen : ∀ (statements : List (Statement Affine)) (l : Ledger) (eta : EF) h' v', h <+: h' →
      (∀ st ∈ statements, ∀ v ∈ st.values, v.2.pads.length ≤ 1) →
      (∀ pad, ∀ st ∈ statements, InRange nv (stmtSem (LinearSem.pads pad) st)) →
      valueCount (statements.map (·.constants)) ≤ maxValues →
      (∀ Pol ∈ cs, ¬ ((∀ st ∈ statements, (stmtSem (LinearSem.pads (padOf Pol)) st).Holds Pol)
        ∧ padDot (padOf Pol) (finishOut l eta).1 = (finishOut l eta).2)) →
      E ε (verifyZkWhirP cfg root (statements.map (·.constants))
        (some ⟨firstCell, padZeta, (finishOut l eta).1.toList, (finishOut l eta).2,
          statementCorrections statements⟩)) (fun _ h v => K () h v) h' v' ≤ κ)
    (hwin : ∀ Pol ∈ cs, ∀ (τ : ZkGkrTranscript) (rels : List Affine) (gamma alpha : EF)
      (beta : List EF) (claims : LogupClaims Affine) (rounds : List (List EF × EF))
      (first direction : ℕ) (eps value last t : EF) (sent w pm : List EF),
      LogupOkZk gamma beta (evalEq beta) logMemory bytecode (wh3 he hx hp) claims τ rels →
      beta.length = 4 → (∀ r ∈ rels, padEval (padOf Pol) r = 0) → eps ≠ 0 →
      eps * padEval (padOf Pol) (airInitialSum claims gamma
          (powers alpha (tables.map (·.nConstraints)).sum))
        + cubeSum (((wh3 he hx hp).map (·.2)).foldl max 0)
          (maskFn (padOf Pol) first ((tables.map (·.airDegree + 1)).foldl max 0)) - value = 0 →
      sumcheckClaim value rounds = some last →
      rounds.length = ((wh3 he hx hp).map (·.2)).foldl max 0 →
      eps⁻¹ * (last - maskFn (padOf Pol) first ((tables.map (·.airDegree + 1)).foldl max 0)
          (rounds.map (·.2)))
        - (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
            (powers alpha (tables.map (·.nConstraints)).sum) w
          - Verifier.dotProduct (lineHidden (padOf Pol) (direction + w.length) sent)
            ((powers t (sent.length + 1)).drop 1)) = 0 →
      w.length = ((wh3 he hx hp).map width).sum → pm.length = 3 →
      (∀ st ∈ globalStatements nv logMemory (Nat.log2 bytecode.length - 4) (wh3 he hx hp) claims
          (rounds.map (·.2))
          (lineForms direction (direction + w.length) sent.length
            (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
              (powers alpha (tables.map (·.nConstraints)).sum)) sent t w).1 pm
          (evalMultilinearByEvals (publicInput.map EF.ofBase) pm),
        (stmtSem (LinearSem.pads (padOf Pol)) st).Holds Pol) →
      GoodZk (padOf Pol) τ gamma alpha beta logMemory bytecode (wh3 he hx hp) claims rounds
        ((tables.map (·.airDegree + 1)).foldl max 0) first direction eps last t sent w pm
        publicInput Pol →
      ∀ h' v', h <+: h' → K () h' v' ≤ 0) :
    avg (fun r : Rate => E ε (zkTailP bytecode publicInput logMemory he hx hp nv firstCell cfg
      root padZeta) K h (View.permuted (List.ofFn r))) ≤ ε := by
  classical
  have hq : (0 : ℚ) < (Fintype.card EF : ℚ) := by exact_mod_cast Fintype.card_pos
  have hn5 : 5 < candN bytecode logMemory he hx hp :=
    lt_of_lt_of_le (by omega) (le_logupNVars _ _ _).1
  have hreal := fun Pol => (length_candReal_le bytecode logMemory he hx hp Pol).trans hNc
  have hF := fun Pol gamma beta => length_candFs bytecode logMemory he hx hp Pol gamma beta
  have hT : ∀ Pol gamma beta,
      (candT bytecode logMemory he hx hp Pol gamma beta).1.length
          = 2 ^ (5 + (candN bytecode logMemory he hx hp - 5))
        ∧ (candT bytecode logMemory he hx hp Pol gamma beta).2.length
          = 2 ^ (5 + (candN bytecode logMemory he hx hp - 5)) := by
    intro Pol gamma beta
    rw [show 5 + (candN bytecode logMemory he hx hp - 5) = candN bytecode logMemory he hx hp by
      omega]
    exact length_candT bytecode logMemory he hx hp Pol hpad gamma beta
  have hD : (tables.map (·.airDegree + 1)).foldl max 0 ≤ 11 := by decide
  have hDt : ∀ x ∈ wh3 he hx hp, AirDeg x.1
      ∧ x.1.airDegree ≤ (tables.map (·.airDegree + 1)).foldl max 0 - 1 := fun x hx' =>
    ⟨(tables_airDeg _ (wh3_mem_tables hx')).1,
      (by decide : ∀ t ∈ tables, t.airDegree ≤ (tables.map (·.airDegree + 1)).foldl max 0 - 1)
        _ (wh3_mem_tables hx')⟩
  have hK1' : ∀ {γ : Type} (p : γ → VP Unit) (a : γ) (h : List Ev) (v : View),
      E ε (p a) K h v ≤ 1 := fun p a h v => E_le_one _ hK1 _ _
  -- `gamma`
  obtain ⟨Sγ, hSγ, hSγA⟩ := exists_bad_all_le cs hcs Nc
    (fun Pol gamma => GammaOk (candReal bytecode logMemory he hx hp Pol) gamma) fun Pol _ =>
      bad_mono (hreal Pol) (gammaOk_step (candReal_tuple bytecode logMemory he hx hp Pol hbc)
        (lt_of_le_of_lt (Nat.pow_le_pow_left (hreal Pol) 2) hNc2))
  refine le_trans (avg_le_of_efOf Sγ (κ := (4 * (L * Nc : ℕ) : ℚ) / (Fintype.card EF : ℚ))
    (by positivity) (fun r => E_le_one _ hK1 _ _) fun r hr => ?_) ?_
  swap
  · have : (Sγ.card : ℚ) ≤ ((L * Nc : ℕ) : ℚ) := by exact_mod_cast hSγ
    rw [← add_div]
    exact le_trans (div_le_div_of_nonneg_right (by linarith) hq.le) hε₁
  unfold zkTailP
  rw [show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl, E_seq, E_sampleEFP,
    E_seq, E_duplexP, avg_seq]
  have hp₁ := prefix_look h ⟨List.ofFn r, false, true⟩
  generalize efOf r = gamma at hr ⊢
  generalize look h ⟨List.ofFn r, false, true⟩ = h₁ at hp₁ ⊢
  -- `beta`
  refine le_trans (Eavg_sampleEFsP_seq (by norm_num)
    (fun pre => ∀ Pol ∈ cs, BetaKept (candReal bytecode logMemory he hx hp Pol) gamma pre)
    (L * Nc) le_rfl _
    (fun pre hpre hA => exists_bad_all_le cs hcs Nc _ fun Pol hP =>
      bad_mono (hreal Pol) (betaKept_step hpre (hA Pol hP)))
    (fun Pol hP => betaKept_nil (hSγA gamma hr Pol hP)) (fun a h v => E_le_one _ hK1 _ _) ?_)
    (by rw [zero_add]; push_cast; exact le_rfl)
  intro beta h₂ v₂ hp₂ hbl hβ
  dsimp only
  rw [E_seq]
  unfold zkArgumentP
  simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_pure, bind_assoc, pure_bind,
    monadLift_self]
  -- the tables' sizes, named
  have hNs : (tables.map (·.nConstraints)).foldl (· + ·) 0 = (tables.map (·.nConstraints)).sum := by
    rfl
  have hCw : (tables.map fun t => t.nColumns + t.nShift).foldl (· + ·) 0
      = ((wh3 he hx hp).map width).sum := by rfl
  have hC0 : 0 < (tables.map fun t => t.nColumns + t.nShift).foldl (· + ·) 0 := by decide
  have hD1 : 1 < (tables.map (·.airDegree + 1)).foldl max 0 := by decide
  rw [hNs]
  generalize (tables.map fun t => t.nColumns + t.nShift).foldl (· + ·) 0 = C at hCw hC0 ⊢
  generalize (tables.map (·.airDegree + 1)).foldl max 0 = D at hD hDt hD1 hwin ⊢
  rw [E_seq]
  -- the masked LogUp
  refine E_verifyLogupZkP
    (fun τ => ∀ Pol ∈ cs, GkrKeptZ (padOf Pol) (candT bytecode logMemory he hx hp Pol gamma beta)
      (candFs bytecode logMemory he hx hp Pol gamma beta) (candN bytecode logMemory he hx hp - 5) τ)
    (fun τ alpha eps _ first _ pre => ∀ Pol ∈ cs, LayerKeptZ (padOf Pol)
      (candT bytecode logMemory he hx hp Pol gamma beta)
      (candFs bytecode logMemory he hx hp Pol gamma beta) (candN bytecode logMemory he hx hp - 5)
      τ alpha eps first pre)
    (fun τ alpha eps value first direction rounds sent t => ∀ Pol ∈ cs, LineKeptZ (padOf Pol)
      (candT bytecode logMemory he hx hp Pol gamma beta)
      (candFs bytecode logMemory he hx hp Pol gamma beta) (candN bytecode logMemory he hx hp - 5)
      τ alpha eps value first direction rounds sent t)
    (fun sent t => ∀ Pol ∈ cs, t ∉ lineBad (lineImage (padOf Pol) 0 (0 + 64) topNumerator sent
      ((up^[candN bytecode logMemory he hx hp - 5]
          (candT bytecode logMemory he hx hp Pol gamma beta)).1
        ++ (up^[candN bytecode logMemory he hx hp - 5]
          (candT bytecode logMemory he hx hp Pol gamma beta)).2)) 0)
    (fun sent t w pre => ∀ Pol ∈ cs,
      t ∉ lineBad (lineImage (padOf Pol) 0 (0 + 64) topNumerator sent
        ((up^[candN bytecode logMemory he hx hp - 5]
            (candT bytecode logMemory he hx hp Pol gamma beta)).1
          ++ (up^[candN bytecode logMemory he hx hp - 5]
            (candT bytecode logMemory he hx hp Pol gamma beta)).2)) 0
      ∧ TopKept (candT bytecode logMemory he hx hp Pol gamma beta)
        (candN bytecode logMemory he hx hp - 5)
        ((w.zipIdx.map fun x => x.1 - t * padOf Pol (0 + x.2)).take 32)
        ((w.zipIdx.map fun x => x.1 - t * padOf Pol (0 + x.2)).drop 32) pre)
    (L * (32 + (tables.map (·.nConstraints)).sum)) hε₂ {}
    (fun sent hs => bad_mono (Nat.mul_le_mul_left L (by omega))
      (exists_bad_all_le cs hcs 32 _ fun Pol hP =>
        topLine_step 0 hs (hT Pol gamma beta).1 (hT Pol gamma beta).2))
    (fun sent t w hA hw Pol hP => ⟨hA Pol hP, topKept_nil (by simp [hw]) (by simp [hw])⟩)
    (fun sent t w pre hpre hA => bad_mono (Nat.mul_le_mul_left L (by omega))
      (exists_bad_all_le cs hcs 1 _ fun Pol hP =>
        (topKept_step (hT Pol gamma beta).1 (hT Pol gamma beta).2 hpre (hA Pol hP).2).imp
          fun S hS => ⟨hS.1, fun c hc => ⟨(hA Pol hP).1, hS.2 c hc⟩⟩))
    (fun sent t w point hl hA Pol hP =>
      gkrKeptZ_start (by omega) hl (hA Pol hP).1 (hA Pol hP).2)
    (fun τ hA => by
      obtain ⟨S, hS, hSA⟩ := exists_bad_all_le cs hcs 1
        (fun Pol alpha => ∀ eps first, LayerKeptZ (padOf Pol)
          (candT bytecode logMemory he hx hp Pol gamma beta)
          (candFs bytecode logMemory he hx hp Pol gamma beta)
          (candN bytecode logMemory he hx hp - 5) τ alpha eps first [])
        fun Pol hP => layerKeptZ_start (hA Pol hP)
      exact ⟨S, hS.trans (Nat.mul_le_mul_left L (by omega)),
        fun alpha ha eps _ first _ Pol hP => hSA alpha ha Pol hP eps first⟩)
    (fun τ alpha eps value first direction pre coeffs hA hc =>
      exists_bad_all_le cs hcs _ _ fun Pol hP =>
        bad_mono (by have := hF Pol gamma beta; omega)
          (layerKeptZ_round (candFs_affine bytecode logMemory he hx hp Pol gamma beta)
            (hA Pol hP) hc))
    (fun τ alpha eps value first direction rounds sent hA hr hs =>
      bad_mono (Nat.mul_le_mul_left L (by omega))
        (exists_bad_all_le cs hcs 2 _ fun Pol hP =>
          lineKeptZ_start (hA Pol hP) hr value direction hs))
    (fun τ alpha eps value first direction rounds sent t w hA hw =>
      exists_bad_all_le cs hcs _ _ fun Pol hP =>
        bad_mono (by have := hF Pol gamma beta; omega)
          (gkrKeptZ_layer (candFs_affine bytecode logMemory he hx hp Pol gamma beta) w
            (hA Pol hP)))
    (fun a h v => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _)
    gamma beta (evalEq beta) logMemory bytecode (wh3 he hx hp)
    (fun x hx' => (tables_shape _ (wh3_mem_tables hx')).1) hn5.le h₂ v₂ ?_
  intro τ claims rels l' h₃ hp₃ hgkr hdir hrels hrl hloc hnext hlogup hall
  dsimp only
  -- `alpha`
  obtain ⟨Sα, hSα, hSαA⟩ := exists_bad_all_le cs hcs (tables.map (·.nConstraints)).sum
    (fun Pol alpha => alpha ∉ coeffsBad
      (claimed (LinearSem.pads (padOf Pol)) gamma claims.precompileNums claims.precompileDens
        tables 0)
      (actual (candW bytecode logMemory he hx hp Pol gamma beta).table claims.gkrPoint
        (evalEq beta) (wh3 he hx hp))) fun Pol _ =>
      ⟨_, card_coeffsBad_le
        (by rw [length_claimed _ _ _ _ _ _ fun t ht => (tables_shape t ht).2.1]; omega)
        (by rw [length_actual]; exact Nat.le_succ _), fun _ h => h⟩
  refine le_trans (avg_le_of_efOf Sα (κ := 0) le_rfl
    (fun r => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) fun r' hr' => ?_) (by
      rw [zero_add]
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hSα) hq.le) hε₃)
  rw [show View.permuted (List.ofFn r') = ⟨List.ofFn r', false, true⟩ from rfl, E_seq, E_sampleEFP]
  have hp₄ := hp₃.trans (prefix_look h₃ ⟨List.ofFn r', false, true⟩)
  generalize efOf r' = alpha at hr' ⊢
  generalize look h₃ ⟨List.ofFn r', false, true⟩ = h₄ at hp₄ ⊢
  rw [E_seq]
  -- the AIR's masked sumcheck
  refine E_zkSumcheckP _ l'
    (fun eps _ pre => ∀ Pol ∈ cs, SumcheckKept D
      (fun pt => eps * summand (candW bytecode logMemory he hx hp Pol gamma beta).table
          claims.gkrPoint (evalEq beta) (powers alpha (tables.map (·.nConstraints)).sum)
          (wh3 he hx hp) 0 pt.reverse
        + maskFn (padOf Pol) l'.next D pt.reverse)
      (((wh3 he hx hp).map (·.2)).foldl max 0) pre)
    (L * 11) le_rfl (by rw [zero_add]; exact hε₄)
    (fun eps value pre coeffs hA hc => exists_bad_all_le cs hcs 11 _ fun Pol hP =>
      ⟨_, (card_sumcheckBad_le _ _ _ (by rw [hc])).trans hD,
        fun c hc' => sumcheckKept_snoc (hA Pol hP) hc'⟩)
    (fun eps value Pol _ => sumcheckKept_nil _ _ _)
    (fun a h v => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) _ _ ?_
  intro eps value rounds last h₅ v₅ hp₅ hn0 heps hair hclaim hrlen hcl
  dsimp only
  rw [E_seq]
  -- the AIR's line
  refine le_of_eq (E_lineP hC0 (by omega) _ _
    (fun sent t => ∀ Pol ∈ cs, t ∉ lineBad (lineImage (padOf Pol)
        (l'.next + ((wh3 he hx hp).map (·.2)).foldl max 0
          * (D + 1))
        (l'.next + ((wh3 he hx hp).map (·.2)).foldl max 0
          * (D + 1)
          + C)
        (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
          (powers alpha (tables.map (·.nConstraints)).sum)) sent
        ((wh3 he hx hp).flatMap fun x =>
          flatAt ((candW bytecode logMemory he hx hp Pol gamma beta).table x.1.name) x.1
              (lastN (rounds.map (·.2)) x.2).reverse
            ++ nextAt ((candW bytecode logMemory he hx hp Pol gamma beta).table x.1.name) x.1
              (lastN (rounds.map (·.2)) x.2).reverse))
      (eps⁻¹ * (last - maskFn (padOf Pol) l'.next D
        (rounds.map (·.2)))))
    (L * 11) hε₄
    (fun sent hs => bad_mono (Nat.mul_le_mul_left L (by omega))
      (exists_bad_all_le cs hcs _ _ fun Pol hP =>
        ⟨_, card_airLineBad_le (padOf Pol) _ _ _ _ _ _ _ hDt (length_trueEvals _ _ _) hs.le,
          fun _ h => h⟩))
    (fun a h v => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) _ _ ?_)
  intro sent t w h₆ hp₆ hsl hwl hline
  dsimp only
  simp only [assertZeroP, modify, StateT.run_modifyGet, pure_bind]
  rw [avg_seq]
  -- the public input's point
  refine le_trans (Eavg_sampleEFsP_seq (by norm_num)
    (fun pre => ∀ Pol ∈ cs, PmKept publicInput Pol pre) L
    (κ := κ + ((L * R : ℕ) : ℚ) / (Fintype.card EF : ℚ)) (by positivity) _
    (fun pre hpre hA => bad_mono (by omega) (exists_bad_all_le cs hcs 1 _ fun Pol hP =>
      pmKept_step hpub hpre (hA Pol hP)))
    (fun Pol _ => pmKept_nil publicInput Pol)
    (fun a h v => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) ?_)
    (le_trans (le_of_eq (by push_cast; ring)) hε₅)
  intro pm h₇ v₇ hp₇ hpml hpm
  rw [E_seq]
  -- the checks, batched
  refine E_finishP_cs _ cs hcs padOf (R := R) (by
    have hR' : 2 * (logupNVars logMemory (Nat.log2 bytecode.length - 4) (wh3 he hx hp) - 5) + 4
        ≤ R := hR
    simp only [List.length_append, List.length_cons, List.length_nil, hrels, hrl]
    omega) hκ (fun a h v => E_le_one _ (fun a h v => E_le_one _ hK1 _ _) _ _) _ _ ?_
  intro eta h₈ v₈ hp₈ heta
  simp only [E_pure, E_seq, E_fullyConsumedP]
  have hpre := ((((((hp₁.trans hp₂).trans hp₄).trans hp₅).trans hp₆).trans hp₇).trans hp₈)
  -- the opening
  by_contra hgt
  refine hgt (hopen _ _ _ _ _ hpre
    (globalStatements_all (Q := fun a : Affine => a.pads.length ≤ 1)
      (fun c => by show (Affine.const c).pads.length ≤ 1; simp [Affine.const]) _ _ _ _ _ _ _
      (hall.imp fun _ h => h.2) (fun a ha => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
        simp))
    (fun pad => globalStatements_inRange_zk hlogup.2.2.2.1 hnv (by omega) pad)
    (globalStatements_valueCount_zk hlogup.2.2.2.1)
    fun Pol hP hboth => hgt ?_)
  obtain ⟨hst, hdot⟩ := hboth
  have hsum : τ.point.length + τ.layers.length = candN bytecode logMemory he hx hp :=
    hlogup.2.2.2.2.1
  have hl : τ.layers.length = candN bytecode logMemory he hx hp - 5 := by
    have := (hgkr Pol hP).1
    omega
  -- every check of the ledger holds on the polynomial's pads
  have hzero : ∀ r ∈ _, padEval (padOf Pol) r = 0 :=
    finish_sound_local (padOf Pol) _ (by
      intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr | rfl) | rfl
      · exact (hloc r (by simpa [hrels] using hr)).mono (by dsimp only; omega)
      · refine local_combine fun p hp => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact (local_airInitialSum (hall.imp fun _ h => h.1) gamma _).mono
            (by dsimp only; omega)
        · exact local_maskSum _ _ _ (by dsimp only; omega)
        · exact local_const _ _
      · refine local_combine fun p hp => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact local_unmask _ _ _ _ _ (by
            rw [List.length_map, hrlen]
            dsimp only
            omega)
        · dsimp only
          exact local_lineImage _ _ _ _ _ _ _ (by omega)) eta hdot (heta Pol hP)
  have hz1 : ∀ r ∈ rels, padEval (padOf Pol) r = 0 := fun r hr =>
    hzero r (List.mem_append_left _ (List.mem_append_left _ (by simp [hrels, hr])))
  have hc1 := hzero _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hc2 := hzero _ (List.mem_append_right _ List.mem_cons_self)
  have hli := padEval_lineImage (padOf Pol)
    (l'.next + ((wh3 he hx hp).map (·.2)).foldl max 0
      * (D + 1))
    (l'.next + ((wh3 he hx hp).map (·.2)).foldl max 0
      * (D + 1) + w.length)
    (airFinalValue (wh3 he hx hp) claims.gkrPoint (rounds.map (·.2)) (evalEq beta)
      (powers alpha (tables.map (·.nConstraints)).sum)) sent t w
  rw [padEval_combine] at hc1 hc2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, padEval_const,
    padEval_maskSum _ _ _ hn0, padEval_unmask] at hc1 hc2
  rw [← hsl, ← hwl] at hc2 hst
  rw [hli] at hc2
  have hline' := hline Pol hP
  rw [← hwl] at hline'
  have hgood := good_of_kept_zk bytecode logMemory he hx hp Pol (publicInput := publicInput) hbl
    hlogup.1 hn5.le (hSγA gamma hr Pol hP) (hβ Pol hP) (hgkr Pol hP) hl
    (hlogup.2.2.2.2.2 (padOf Pol) hz1).2 (hSαA alpha hr' Pol hP) (hair Pol hP) hrlen hline'
    (hpm Pol hP) hpml
  have hw := hwin Pol hP τ rels gamma alpha beta claims rounds l'.next _ eps value last t sent w
    pm hlogup hbl hz1 heps (by linear_combination hc1) hclaim hrlen
    (by linear_combination hc2) (hwl.trans hCw) hpml hst hgood
  exact le_trans (E_le_of_out le_rfl hε0 _ _ _ fun a h' v' ho =>
    hw h' v' (hpre.trans ho.prefix)) hκ
/-! ## The whole verifier -/

/-- **H2: the hiding opening is sound round by round**, for the configurations of a table. Each
committed word is close to at most `L` polynomials, over the base field (`near`). If none of them
satisfies the statement and the pads' claim the opening is run on, in the verifier's weights
(`ZkHoldsW`), the statement having at most `maxValues` values, the opening's first group of challenges escapes with at most `κ`, whatever follows
the opening; and the same of a statement alone, opened with no pads (`opening_plain`). The
opening is of a root committed to in the history. -/
structure ZkWhirSound (whirConfigs : WhirConfigs) (ε κ : ℚ) (L : ℕ) where
  near : WhirConfig → Word → List (List EF)
  near_length : ∀ cfg w, (near cfg w).length ≤ L
  near_base : ∀ cfg w, ∀ P ∈ near cfg w, ∀ i, IsBase (P.getD i 0)
  near_size : ∀ cfg w, ∀ P ∈ near cfg w, P.length = 2 ^ cfg.numVariables
  opening : ∀ (a b : ℕ) (cfg : WhirConfig), whirConfigs a b = some cfg →
    ∀ (root : List F) (w : Word) (statement : List SparseStatement) (pads : PadClaim)
    (K : List EF → List Ev → View → ℚ) (h : List Ev) (v : View),
    wordOf h root = some w → (∀ a h v, K a h v ≤ 1) → valueCount statement ≤ maxValues →
    (∀ P ∈ near cfg w, ¬ ZkHoldsW P cfg.numVariables statement pads) →
    E ε (verifyZkWhirP cfg root statement (some pads)) K h v ≤ κ
  opening_plain : ∀ (a b : ℕ) (cfg : WhirConfig), whirConfigs a b = some cfg →
    ∀ (root : List F) (w : Word) (statement : List SparseStatement)
    (K : List EF → List Ev → View → ℚ) (h : List Ev) (v : View),
    wordOf h root = some w → (∀ a h v, K a h v ≤ 1) → valueCount statement ≤ maxValues →
    (∀ P ∈ near cfg w, ¬ ∀ st ∈ statement, st.HoldsW P) →
    E ε (verifyZkWhirP cfg root statement none) K h v ≤ κ

/-- **The hiding opening, on the statements of a masked proof**: if no polynomial the word is
close to satisfies the statements on the values the forms stand for and the pads' claim, on its
pads, the opening escapes with at most `κ`. -/
theorem zk_open {whirConfigs : WhirConfigs} {κ : ℚ} {L : ℕ} (H : ZkWhirSound whirConfigs ε κ L)
    {a b : ℕ} {cfg : WhirConfig} (hcfg : whirConfigs a b = some cfg) (root : List F) (w : Word)
    (fc : ℕ) (zeta : List EF) (statements : List (Statement Affine)) (l : Ledger) (eta : EF)
    (K : List EF → List Ev → View → ℚ) (h : List Ev) (v : View)
    (hw : wordOf h root = some w) (hK1 : ∀ a h v, K a h v ≤ 1)
    (hone : ∀ st ∈ statements, ∀ v ∈ st.values, v.2.pads.length ≤ 1)
    (hrange : ∀ pad, ∀ st ∈ statements,
      InRange cfg.numVariables (stmtSem (LinearSem.pads pad) st))
    (hcount : valueCount (statements.map (·.constants)) ≤ maxValues)
    (hall : ∀ Pol ∈ H.near cfg w,
      ¬ ((∀ st ∈ statements,
          (stmtSem (LinearSem.pads (padAt fc zeta cfg.numVariables Pol)) st).Holds Pol)
        ∧ padDot (padAt fc zeta cfg.numVariables Pol) (finishOut l eta).1
          = (finishOut l eta).2)) :
    E ε (verifyZkWhirP cfg root (statements.map (·.constants))
      (some ⟨fc, zeta, (finishOut l eta).1.toList, (finishOut l eta).2,
        statementCorrections statements⟩)) K h v ≤ κ :=
  H.opening a b cfg hcfg root w _ _ K h v hw hK1 hcount fun P hP hW =>
    hall P hP (holds_of_zkHoldsW (H.near_size cfg w P hP) hone
      (fun st hst => hrange _ st hst) hW)

/-- The five values in the first padded read of a masked proof. -/
structure ZkHeader where
  invRate : F
  memory : F
  execution : F
  extension : F
  poseidon : F

namespace ZkHeader

def cells (d : ZkHeader) : List F :=
  [d.invRate, d.memory, d.execution, d.extension, d.poseidon]

/-- Check the logarithms before forming any powers of two from untrusted input. -/
def bounded (d : ZkHeader) (lb : ℕ) : Bool :=
  decide (lb ≤ 22 ∧ (16 ≤ d.memory.val ∧ d.memory.val ≤ 26) ∧
    (8 ≤ d.execution.val ∧ d.execution.val ≤ 26) ∧
    (8 ≤ d.extension.val ∧ d.extension.val ≤ 22) ∧
    (8 ≤ d.poseidon.val ∧ d.poseidon.val ≤ 22))

/-- The table index from `zkBodyP`, before the opening is read. -/
def nVars (d : ZkHeader) (lb : ℕ) : ℕ :=
  let heights := [d.execution.val, d.extension.val, d.poseidon.val]
  let withHeights := List.zip tables heights
  let entries := 2 * 2 ^ d.memory.val + 2 ^ max lb (heights.foldl max 0)
    + (withHeights.map fun (t, h) => t.nColumns * 2 ^ h).foldl (· + ·) 0
  log2Ceil (entries + zkPadCells d.memory.val lb withHeights)

def recover (d : ZkHeader) (lb : ℕ) (pol : List EF) : Execution :=
  execOf pol d.memory.val lb d.execution.val d.extension.val d.poseidon.val

end ZkHeader

/-- Only the opening at the header's exact row and first commitment is needed. -/
def zkCandidate (cfgs : WhirConfigs) (near : WhirConfig → Word → List (List EF))
    (p : Program) (h : List Ev) (e : Execution) : Prop :=
  let lb := Nat.log2 p.bytecode.length - 4
  ∃ (d : ZkHeader), ∃ r w cfg pol,
    [Ev.read d.cells, Ev.commit r w] <+: h ∧ d.bounded lb = true ∧
    cfgs d.invRate.val (d.nVars lb) = some cfg ∧ pol ∈ near cfg w ∧
    e = d.recover lb pol

def zkMiss (cfgs : WhirConfigs) (near : WhirConfig → Word → List (List EF))
    (s : Session) (h : List Ev) : Prop :=
  ∃ p : Program, p.WellFormed ∧ p.bytecode = s.1 ∧
    ∀ e, zkCandidate cfgs near p h e → ¬ e.Valid Poseidon.permute p s.2

set_option maxHeartbeats 1800000 in
/-- Retain the header and commitment from the same run as the extracted execution. -/
theorem zk_root_with (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L : ℕ}
    (whirConfigs : WhirConfigs) (H : ZkWhirSound whirConfigs ε κ L) (profile : Option Profile)
    (hzk : profile.any (·.zkWhir) = true)
    {bytecode publicInput : List F} (hpub : publicInput.length = publicInputLen)
    (hbc : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hε₁ : (5 * (L * 2 ^ 30 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (32 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + ((L * (3 + 54) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    {B : List Ev → Prop}
    (miss : ∀ h, B h → zkMiss whirConfigs H.near (bytecode, publicInput) h) :
    Doomed ε B []
      (zkProg whirConfigs profile (bytecode, publicInput)) := by
  have hDt : ∀ t ∈ tables,
      t.airDegree + 1 ≤ (tables.map fun t : Table => t.airDegree + 1).foldl max 0 := by decide
  rw [doomed_iff]
  refine avg_le fun r => le_trans ?_ hε0
  unfold zkProg
  rw [E_bind]
  show E ε (zkBodyP whirConfigs profile bytecode publicInput) _ _ _ ≤ 0
  unfold zkBodyP
  dsimp only
  rw [E_seq]
  refine le_of_eq (E_readPaddedP (by decide) fun dims hd => ?_)
  obtain ⟨d0, d1, a, b, c, rfl⟩ : ∃ d0 d1 a b c, dims = [d0, d1, a, b, c] := by
    match dims, hd with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  refine avg_le fun r' => ?_
  refine E_require_le hε0 fun _ => ?_
  refine E_require_le hε0 fun hlm => ?_
  refine E_require_le hε0 fun hbls => ?_
  refine E_require_le hε0 fun hmax => ?_
  refine E_require_le hε0 fun hheights => ?_
  refine E_require_le hε0 fun _ => ?_
  split
  swap
  · exact le_trans (le_of_eq E_failure) hε0
  next cfg hcfg =>
  refine E_require_le hε0 fun hvars => ?_
  have hnv' := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hvars).2
  have hsz : stackedSize d1.val (Nat.log2 bytecode.length - 4) (wh3 a.val b.val c.val)
      ≤ 2 ^ cfg.numVariables := by
    rw [hnv']
    refine le_trans (le_trans (Nat.le_of_eq ?_) (Nat.le_add_right _ _)) (le_two_pow_log2Ceil _)
    simp only [stackedSize, wh3, tables, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, List.sum_cons, List.sum_nil, List.drop_succ_cons, List.drop_zero,
      List.zip_cons_cons, List.zip_nil_right, List.getD_cons_succ, List.getD_cons_zero]
    omega
  rw [hnv'] at hsz
  refine E_require_le hε0 fun _ => ?_
  refine E_require_le hε0 fun _ => ?_
  simp only [hzk, ↓reduceIte]
  -- the sizes
  have e1 : executionTable.maxLogHeight = 26 := rfl
  have e2 : extensionTable.maxLogHeight = 22 := rfl
  have e3 : poseidonTable.maxLogHeight = 22 := rfl
  have hh : ((decide (8 ≤ a.val) && decide (a.val ≤ executionTable.maxLogHeight))
      && ((decide (8 ≤ b.val) && decide (b.val ≤ extensionTable.maxLogHeight))
        && ((decide (8 ≤ c.val) && decide (c.val ≤ poseidonTable.maxLogHeight)) && true)))
      = true := hheights
  simp only [e1, e2, e3, Bool.and_eq_true, decide_eq_true_eq, and_true] at hh
  have hlm' : 16 ≤ d1.val ∧ d1.val ≤ 26 := by
    have : (decide (16 ≤ d1.val) && decide (d1.val ≤ 26)) = true := hlm
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have hpad : max (((wh3 a.val b.val c.val).map (·.2)).foldl max 0)
      (Nat.log2 bytecode.length - 4) ≤ d1.val := of_decide_eq_true hmax
  have hlb : Nat.log2 bytecode.length - 4 ≤ 22 := by
    have : (decide (8 ≤ Nat.log2 bytecode.length - 4)
        && decide (Nat.log2 bytecode.length - 4 ≤ 22)) = true := hbls
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hcn := candN_le bytecode d1.val a.val b.val c.val hlm'.2 hh.1.2 hh.2.1.2 hh.2.2.2 hlb
  -- the commitment, and the point the pads are read at
  rw [E_seq]
  refine le_trans (le_of_eq (E_parseP_zero _ _ _ fun root word _ => ?_)) hε0
  dsimp only
  rw [avg_seq]
  refine le_trans (Eavg_sampleEFsP_le (by decide) (fun _ => ε) _
    fun padZeta h₂ v₂ hp₂ _ => ?_) (le_of_eq (avgList_const _ ε))
  rw [E_seq, E_duplexP]
  generalize (2 ^ _ - zkPadCells _ _ _ : ℕ) = fc
  -- the rest
  refine E_zkTail (logMemory := d1.val) (he := a.val) (hx := b.val) (hp := c.val) hε0 hκ hpub
    hbc hlm'.1 hpad (H.near cfg word) (H.near_length _ _)
    (fun Pol => padAt fc padZeta cfg.numVariables Pol) (Nc := 2 ^ 30) (R := 54)
    (Nat.pow_le_pow_right (by norm_num) hcn) (by rw [card_EF]; decide) (by omega)
    hε₁ hε₂ hε₃ hε₄ hε₅ _ _ hsz cfg _ _
    (fun _ _ _ => E_le_one _ (endK_le_one _) _ _) _
    (fun statements l eta h' v' hp hone hrange hcount hall =>
      zk_open H hcfg root word fc padZeta statements l eta _ h' v'
        (wordOf_of_prefix (hp₂.trans hp) (by simp [wordOf]))
        (fun _ _ _ => E_le_one _ (endK_le_one _) _ _) hone
        (fun pad st hst => hnv' ▸ hrange pad st hst) hcount hall) ?_
  intro Pol hP τ rels gamma alpha beta claims rounds first direction eps value last t sent w pm
    hlogup hbl hz1 heps hrel hclaim hrl hfinal hlen hpml hst hgood h' v' hp
  show E ε (VP.ret true) (endK B) h' v' ≤ 0
  simp only [E, endK, ↓reduceIte]
  split_ifs with hb
  · obtain ⟨program, hwf, hbyte, hnv⟩ := miss h' hb
    subst hbyte
    have hval := run_valid_zk_for hwf hlogup hbl hlm'.1 hlm'.2 hh.1.2 hh.2.1.2 hh.2.2.2 hbc hpad
      _ hz1 (fun x hx' => hDt _ (wh3_mem_tables hx')) (wh3_le_max _ _ _) heps hrel hclaim hrl
      hfinal hlen hpml hpub (H.near_base _ _ Pol hP) hst hgood
    rw [execOf_eq] at hval
    exfalso
    exact hnv _ ⟨⟨d0, d1, a, b, c⟩, root, word, cfg, Pol, hp₂.trans hp,
      decide_eq_true ⟨hlb, hlm', hh⟩, hcfg, hP, rfl⟩ hval
  · exact le_rfl

set_option maxHeartbeats 1600000 in
/-- **The verifier of a masked proof is sound round by round**: its first group of challenges
is doomed. The hiding opening is sound round by round (`H`); the bus has at most `2^30` cells
and the ledger at most 55 checks, of the sizes the verifier allows; each group's bad challenges,
for the at most `L` polynomials the committed word is close to, are few against `ε`; and an
acceptance is bad only if, for a well-formed program with this bytecode, no execution read off a
committed word (`plainCand`) is valid on the public input. -/
theorem zk_root (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L : ℕ}
    (whirConfigs : WhirConfigs) (H : ZkWhirSound whirConfigs ε κ L) (profile : Option Profile)
    (hzk : profile.any (·.zkWhir) = true)
    {bytecode publicInput : List F} (hpub : publicInput.length = publicInputLen)
    (hbc : bytecode.length = 2 ^ (Nat.log2 bytecode.length - 4 + 4))
    (hε₁ : (5 * (L * 2 ^ 30 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (32 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + ((L * (3 + 54) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε) :
    Doomed ε (plainB H.near (bytecode, publicInput)) []
      (zkProg whirConfigs profile (bytecode, publicInput)) := by
  refine zk_root_with hε0 hκ whirConfigs H profile hzk hpub hbc hε₁ hε₂ hε₃ hε₄ hε₅ ?_
  rintro h ⟨p, wf, eq, miss⟩
  refine ⟨p, wf, eq, ?_⟩
  rintro e ⟨d, r, w, cfg, pol, pre, _, _, mem, rfl⟩
  exact miss r w (pre.subset (by simp)) _ ⟨cfg, _, _, _, _, pol, mem, rfl⟩

/-! ## The family of sessions, and knowledge soundness -/

/-- A verifier that accepts a masked proof has checked the session's sizes and the profile. -/
theorem sessionOk_of_accepts_zk {m : Type → Type} [Monad m] [MonadSupport m]
    {π : List F → m (List F)} {whirConfigs : WhirConfigs} {profile : Option Profile}
    (hzk : profile.any (·.zkPiop) = true) {program : Program} {publicInput : List F}
    {proof : Proof}
    (h : MonadSupport.mayReturn (verifier π whirConfigs profile program publicInput proof) true) :
    SessionOk (program.bytecode, publicInput) ∧ profile.all (·.valid) = true := by
  unfold verifier verifyExecution at h
  rw [MonadSupport.mayReturn_bind] at h
  obtain ⟨r, hr, hpure⟩ := h
  rw [MonadSupport.mayReturn_pure] at hpure
  obtain ⟨⟨u, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hpure.symm
  obtain ⟨hbc, hpub, -⟩ := ret_verifyExecution_zk π hzk hr
  exact ⟨⟨hbc, hpub⟩, ret_verifyExecution_valid π hr⟩

/-- A profile the verifier allows that masks the proof hides the opening. -/
theorem zkWhir_of_valid {profile : Option Profile} (hv : profile.all (·.valid) = true)
    (hzkP : profile.any (·.zkPiop) = true) : profile.any (·.zkWhir) = true := by
  cases profile with
  | none => simp at hzkP
  | some p =>
    simp only [Option.all_some, Option.any_some, Profile.valid, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true'] at hv hzkP ⊢
    rcases hv.2 with h | h
    · rw [hzkP] at h
      cases h
    · exact h

/-- **The sessions of masked proofs.** A session of the sizes the verifier checks, under a
profile it allows, runs the verification's body, whose first group is doomed (`hroot`); an
acceptance is bad when, for a well-formed program with the session's bytecode, no execution read
off a committed word is valid. -/
abbrev zkFamilyWith (hε0 : 0 ≤ ε) (whirConfigs : WhirConfigs) (profile : Option Profile)
    (bad : Session → List Ev → Prop)
    (hroot : ∀ s : Session, SessionOk s → profile.all (·.valid) = true →
      Doomed ε (bad s) [] (zkProg whirConfigs profile s)) : Family Session where
  prog s := if SessionOk s ∧ profile.all (·.valid) = true then zkProg whirConfigs profile s
    else .fail
  ε := ε
  ε_nonneg := hε0
  B s := bad s
  root s := by
    split
    · next hs => exact hroot s hs.1 hs.2
    · rw [doomed_iff]
      exact avg_le fun r => le_trans (le_of_eq E_failure) hε0
  opens s := by
    intro h root lh i pre k v hs
    split at hs
    · exact zkProg_opens whirConfigs profile s hs
    · exact opens_of_wp (p := VP.fail) trivial hs
  iv := seedIv
  c₀ := seedC
  steps := seedSteps profile
  iv_form := seedIv_form
  iv_ne := seedIv_ne
  left := seedSteps_left profile
  sep s s' l l' _ hc h := seed_sep profile s s' l l' hc h

def zkFamily (hε0 : 0 ≤ ε) (whirConfigs : WhirConfigs) (profile : Option Profile)
    (near : WhirConfig → Word → List (List EF))
    (hroot : ∀ s : Session, SessionOk s → profile.all (·.valid) = true →
      Doomed ε (plainB near s) [] (zkProg whirConfigs profile s)) : Family Session :=
  zkFamilyWith hε0 whirConfigs profile (plainB near) hroot

/-- **Knowledge soundness of a masked proof**, in the random-permutation model, for the
extractor that reads the adversary's log. The hiding opening is sound round by round (`H`): a
committed word is close to at most `L` polynomials, and if none satisfies the statements and the
pads' claim the opening escapes with at most `κ`. Each group's bad challenges are few against
`ε`. An accepting verifier makes at most `QV` new calls and reads a proof of at most `8 T`
elements. -/
theorem ks_zk (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L : ℕ}
    (whirConfigs : WhirConfigs) (H : ZkWhirSound whirConfigs ε κ L) (profile : Option Profile)
    (hzkP : profile.any (·.zkPiop) = true)
    (hε₁ : (5 * (L * 2 ^ 30 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (32 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + ((L * (3 + 54) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (QV T : ℕ)
    (hsize : ∀ (program : Program) (publicInput : List F) (proof : Proof) (E₁ E : Rpm.Edges),
      program.WellFormed →
      Runs (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true E →
      E.length ≤ E₁.length + QV ∧ proof.transcript.size ≤ 8 * T) :
    KnowledgeSoundness whirConfigs profile (fsBound ε QV T) (logExtractor (plainCand H.near)) := by
  refine ks_of_family whirConfigs profile
    (zkFamily hε0 whirConfigs profile H.near fun s hs hv =>
      zk_root hε0 hκ whirConfigs H profile (zkWhir_of_valid hv hzkP) hs.2 hs.1 hε₁ hε₂ hε₃ hε₄
        hε₅)
    (plainCand H.near) QV T ?_ ?_ hsize
  · intro program publicInput h hwf hno
    exact ⟨program, hwf, rfl, hno⟩
  · intro m _ _ _ π E hπ program publicInput proof _ hacc
    obtain ⟨e, σ, σ', hch, hs, hf, hat, hret⟩ := verifier_zk hπ hzkP hacc
    refine ⟨e, σ, σ', hch, hs, hf, hat, ?_⟩
    show Ret (VP.run π (if SessionOk (program.bytecode, publicInput)
      ∧ profile.all (·.valid) = true then _ else _)) σ true σ'
    rw [ite_eq_left (sessionOk_of_accepts_zk hzkP hacc)]
    exact hret

/-- **Knowledge soundness of a proof that is not masked, its opening hidden**, in the
random-permutation model, for the extractor that reads the adversary's log: `ks_plain` with the
hiding opening, sound round by round on a statement alone (`H.opening_plain`). -/
theorem ks_plain_hiding (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L : ℕ}
    (whirConfigs : WhirConfigs) (H : ZkWhirSound whirConfigs ε κ L) (profile : Option Profile)
    (hzkP : profile.any (·.zkPiop) = false) (hzk : profile.any (·.zkWhir) = true)
    (hε₁ : (5 * (L * 2 ^ 30 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (3 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ) / (Fintype.card EF : ℚ)
      ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + (3 * (L : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (QV T : ℕ)
    (hsize : ∀ (program : Program) (publicInput : List F) (proof : Proof) (E₁ E : Rpm.Edges),
      program.WellFormed →
      Runs (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true E →
      E.length ≤ E₁.length + QV ∧ proof.transcript.size ≤ 8 * T) :
    KnowledgeSoundness whirConfigs profile (fsBound ε QV T) (logExtractor (plainCand H.near)) :=
  ks_plain_of_root hε0 whirConfigs profile hzkP H.near (fun s hs =>
    plain_root hε0 hκ whirConfigs profile H.near H.near_length H.near_base H.near_size
      (fun h => by rw [hzk] at h; exact absurd h (by decide))
      (fun _ a b cfg hcfg => H.opening_plain a b cfg hcfg) hs.2 hs.1 hε₁ hε₂ hε₃ hε₄ hε₅)
    QV T hsize

/-! ## Every profile -/

/-- **What the soundness theorem is proved from**, about the parameters' table: the opening is
sound round by round, hidden or not (H1, H2), and a commitment that is not hidden has an
out-of-domain sample. -/
structure Assumptions (whirConfigs : WhirConfigs) (ε κ : ℚ) (L : ℕ) where
  whir : WhirSound whirConfigs ε κ L
  zkWhir : ZkWhirSound whirConfigs ε κ L
  ood : ∀ a b cfg, whirConfigs a b = some cfg → 0 < cfg.commitmentOodSamples

/-- The polynomials a committed word is close to, for the opening the profile has. -/
def Assumptions.near {whirConfigs : WhirConfigs} {κ : ℚ} {L : ℕ}
    (A : Assumptions whirConfigs ε κ L) (profile : Option Profile) :
    WhirConfig → Word → List (List EF) :=
  if profile.any (·.zkPiop) || profile.any (·.zkWhir) then A.zkWhir.near else A.whir.near

/-- **Knowledge soundness of a proof, under any profile**, in the random-permutation model, for
the extractor that reads the adversary's log: a valid execution read off a word one of the
adversary's Merkle roots holds. From the openings' soundness round by round (`A`), each group's
bad challenges being few against `ε`, and an accepting verifier making at most `QV` new calls on
a proof of at most `8 T` elements (`hsize`). -/
theorem knowledge_soundness_of_size (hε0 : 0 ≤ ε) {κ : ℚ} (hκ : 0 ≤ κ) {L : ℕ}
    (whirConfigs : WhirConfigs) (A : Assumptions whirConfigs ε κ L) (profile : Option Profile)
    (hε₁ : (5 * (L * 2 ^ 30 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (32 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + ((L * (3 + 54) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (QV T : ℕ)
    (hsize : ∀ (program : Program) (publicInput : List F) (proof : Proof) (E₁ E : Rpm.Edges),
      program.WellFormed →
      Runs (verifier oraclePermutation whirConfigs profile program publicInput proof) E₁ true E →
      E.length ≤ E₁.length + QV ∧ proof.transcript.size ≤ 8 * T) :
    KnowledgeSoundness whirConfigs profile (fsBound ε QV T)
      (logExtractor (plainCand (A.near profile))) := by
  have hq : (0 : ℚ) ≤ (Fintype.card EF : ℚ) := Nat.cast_nonneg _
  have hε₂' : (6 * (L * (3 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.mul_le_mul_left L (by omega)) (by norm_num)) hq) hε₂
  have hε₅' : κ + (3 * (L : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε :=
    le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (by
      have : (0 : ℚ) ≤ L := Nat.cast_nonneg _
      push_cast
      nlinarith) hq)) hε₅
  unfold Assumptions.near
  cases hP : profile.any (·.zkPiop) with
  | true =>
    simp only [Bool.true_or, ↓reduceIte]
    exact ks_zk hε0 hκ whirConfigs A.zkWhir profile hP hε₁ hε₂ hε₃ hε₄ hε₅ QV T hsize
  | false =>
    cases hW : profile.any (·.zkWhir) with
    | true =>
      simp only [Bool.false_or, ↓reduceIte]
      exact ks_plain_hiding hε0 hκ whirConfigs A.zkWhir profile hP hW hε₁ hε₂' hε₃ hε₄ hε₅' QV T
        hsize
    | false =>
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ks_plain hε0 hκ whirConfigs A.whir profile hP hW A.ood hε₁ hε₂' hε₃ hε₄ hε₅' QV T
        hsize

end ZkLeanVM.Fs
