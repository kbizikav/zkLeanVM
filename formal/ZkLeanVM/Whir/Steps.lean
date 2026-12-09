module

public import ZkLeanVM.Whir.Sums
public import ZkLeanVM.Fs.Queries

@[expose] public section

/-!
# The opening's steps

What each part of a round of the opening escapes with, whatever follows it.

* A challenge with few bad values (`Eavg_sampleEFP_le`).
* A proof of work before a group (`Eavg_checkPow_le`).
* A commitment and its out-of-domain points: the points separate the polynomials of a list, but
  for the pairs of the list times the fraction of the points a pair agrees on, to the power of
  the number of points (`avgList_pairwise_le`, `E_parseP_good`).
* The queries: each reads a leaf of the committed word and states its folding as a value of the
  next polynomial; all indices fall in a set of `A` with the fraction of `A` to the power of the
  number of queries (`Eavg_whirQueriesP_le`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs

variable {ε : ℚ}

/-! ## Unions of events over lists -/

section
variable {α : Type} [Fintype α] [Nonempty α]

theorem avg_add {ι : Type} [Fintype ι] (f g : ι → ℚ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

omit [Nonempty α] in
theorem avgList_add_fn (n : ℕ) (f g : List α → ℚ) :
    avgList n (fun l => f l + g l) = avgList n f + avgList n g := avg_add _ _

open Classical in
/-- A union of events over lists: the sum of their fractions. -/
theorem avgList_any_le {β : Type} (n : ℕ) (ev : β → List α → Prop) {t : ℚ}
    (ht : ∀ b, avgList n (fun l => if ev b l then (1 : ℚ) else 0) ≤ t) :
    ∀ bs : List β, avgList n (fun l => if ∃ b ∈ bs, ev b l then (1 : ℚ) else 0) ≤ bs.length * t
  | [] => by simp [avgList_const]
  | b :: bs => by
    refine (avgList_mono n (g' := fun l => (if ev b l then (1 : ℚ) else 0)
      + if ∃ b ∈ bs, ev b l then (1 : ℚ) else 0) fun l _ => ?_).trans ?_
    · by_cases h1 : ev b l <;> by_cases h2 : ∃ b ∈ bs, ev b l <;> simp [h1, h2]
    · rw [avgList_add_fn, List.length_cons]
      have := avgList_any_le n ev ht bs
      have := ht b
      push_cast
      linarith

open Classical in
/-- **Points that separate a list**: `n` uniform points tell every two elements of a list apart,
but for the pairs of the list times the fraction of the points that do not tell a pair apart, to
the power `n`. -/
theorem avgList_pairwise_le [DecidableEq α] {β : Type} (T : β → β → Finset α) {D : ℕ}
    (hT : ∀ P P', (T P P').card ≤ D) (n : ℕ) (cs : List β) :
    avgList n (fun pts => if cs.Pairwise (fun P P' => ∃ x ∈ pts, x ∉ T P P') then (0 : ℚ) else 1)
      ≤ (cs.length.choose 2 : ℚ) * ((D : ℚ) / (Fintype.card α : ℚ)) ^ n := by
  have ht : ∀ b : List β, avgList n (fun pts =>
      if ∃ P P', b = [P, P'] ∧ ∀ x ∈ pts, x ∈ T P P' then (1 : ℚ) else 0)
      ≤ ((D : ℚ) / (Fintype.card α : ℚ)) ^ n := fun b => by
    by_cases hb : ∃ P P', b = [P, P']
    · obtain ⟨P, P', rfl⟩ := hb
      refine (avgList_mono n fun l _ => ?_).trans ((avgList_all (T P P') n).le.trans
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
          (by exact_mod_cast hT P P') (Nat.cast_nonneg _)) n))
      by_cases hc : ∃ P₁ P₁', [P, P'] = [P₁, P₁'] ∧ ∀ x ∈ l, x ∈ T P₁ P₁'
      · obtain ⟨P₁, P₁', e, hall⟩ := hc
        obtain ⟨rfl, rfl⟩ : P = P₁ ∧ P' = P₁' := by simpa using e
        simp
      · simp only [hc, ↓reduceIte]
        split <;> norm_num
    · refine (avgList_mono n (g' := fun _ => 0) fun l _ => ?_).trans
        ((avgList_const n 0).le.trans (by positivity))
      rw [ite_eq_right fun ⟨P, P', e, _⟩ => hb ⟨P, P', e⟩]
  refine (avgList_mono n fun pts _ => ?_).trans
    ((avgList_any_le n _ ht (List.sublistsLen 2 cs)).trans (le_of_eq ?_))
  · by_cases hp : cs.Pairwise fun P P' => ∃ x ∈ pts, x ∉ T P P'
    · simp only [hp, ↓reduceIte]
      split <;> norm_num
    · have hp' := hp
      rw [List.pairwise_iff_forall_sublist] at hp'
      push Not at hp'
      obtain ⟨a, b, hsub, hR⟩ := hp'
      simp only [hp, ↓reduceIte]
      rw [ite_eq_left ⟨[a, b], List.mem_sublistsLen.mpr ⟨hsub, rfl⟩, a, b, rfl, hR⟩]
  · rw [List.length_sublistsLen]

end

/-! ## A challenge, a proof of work, a commitment -/

/-- **A challenge with few bad values.** -/
theorem Eavg_sampleEFP_le (S : Finset EF) {κ : ℚ} (hκ : 0 ≤ κ) {K : EF → List Ev → View → ℚ}
    (h : List Ev) (hK1 : ∀ a h v, K a h v ≤ 1)
    (hK : ∀ c h' v', h <+: h' → c ∉ S → K c h' v' ≤ κ) :
    Eavg ε sampleEFP K h ≤ κ + (S.card : ℚ) / (Fintype.card EF : ℚ) := by
  refine avg_le_of_efOf S hκ (fun r => E_le_one _ hK1 _ _) fun r hr => ?_
  rw [show View.permuted (List.ofFn r) = ⟨List.ofFn r, false, true⟩ from rfl, E_sampleEFP]
  exact hK _ _ _ (prefix_look _ _) hr

/-- **A proof of work before a group**: the group's escape probability is divided by the work,
whether there is work or not. -/
theorem Eavg_checkPow_le (hε0 : 0 ≤ ε) (bits : ℕ) {K : Unit → List Ev → View → ℚ} {c : ℚ}
    (hcε : powFrac bits * c ≤ ε) (h : List Ev)
    (hK : ∀ h', h <+: h' → avg (fun r : Rate => K () h' (View.permuted (List.ofFn r))) ≤ c) :
    Eavg ε (checkPowGrindingP bits) K h ≤ ε := by
  by_cases hb : bits = 0
  · subst hb
    rw [powFrac_zero, one_mul] at hcε
    refine le_trans (le_of_eq ?_) ((hK h List.prefix_rfl).trans hcε)
    exact congrArg avg (funext fun r => by
      unfold checkPowGrindingP
      rw [ite_eq_left rfl, E_pure])
  · exact le_trans (avg_le fun r => (E_checkPow hb hcε h _ hK).le) hε0

open Classical in
/-- **A commitment read with its out-of-domain points**: it escapes nothing if the points are
good but for a fraction `ε` of them, and good points and their answers are followed by a group
that escapes with at most `ε`. -/
theorem E_parseP_good (n : ℕ) {ood : ℕ} (hood : 0 < ood) (good : List F → Word → List EF → Prop)
    {K : WhirCommitment → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1) (h : List Ev)
    (v : View)
    (hg : ∀ root word, root.length = 8 →
      avgList ood (fun pts => if good root word pts then (0 : ℚ) else 1) ≤ ε)
    (hK : ∀ root word pts values h', root.length = 8 → pts.length = ood →
      values.length = 5 * ood → (h ++ [Ev.commit root word]) <+: h' → good root word pts →
      avg (fun r : Rate => K ⟨n, root, pts, embedEF values⟩ (h' ++ [Ev.read values])
        (View.permuted (List.ofFn r))) ≤ ε) :
    E ε (parseP n ood) K h v = 0 := by
  unfold parseP
  rw [E_seq]
  refine E_rootP fun root word hr => ?_
  simp only [E_seq, E_pure]
  refine (Eavg_sampleEFsP_le hood _ _ fun pts h' v' hp hl => ?_).trans (hg root word hr)
  split
  · next hgd =>
    refine (E_nextEFsP hood fun values hl' => ?_).le
    exact hK root word pts values h' hr hl hl' hp hgd
  · exact E_le_one _ (fun _ _ _ => hK1 _ _ _) _ _

/-! ## The queries -/

/-- **A leaf of a committed word**, as the verifier reads it: of the right length. -/
def leafOf (w : Word) (lh : ℕ) (base : Bool) (k j : ℕ) : Option (List EF) :=
  (w lh j).bind fun data =>
    if data.length = (if base then 1 else 5) * 2 ^ k then
      some (if base then data.map EF.ofBase else embedEF data)
    else none

/-- **The table of a committed word**: its leaves, zero where the word has none. -/
def tableOf (w : Word) (lh : ℕ) (base : Bool) (k j : ℕ) : List EF :=
  (leafOf w lh base k j).getD (List.replicate (2 ^ k) 0)

theorem length_tableOf (w : Word) (lh : ℕ) (base : Bool) (k j : ℕ) :
    (tableOf w lh base k j).length = 2 ^ k := by
  unfold tableOf leafOf
  cases w lh j with
  | none => simp
  | some data =>
    cases base
    · by_cases hl : data.length = 5 * 2 ^ k <;> simp [hl, length_embedEF]
    · by_cases hl : data.length = 2 ^ k <;> simp [hl]

theorem wordOf_mono {h h' : List Ev} {root : List F} {w : Word} (hp : h <+: h')
    (hw : wordOf h root = some w) : wordOf h' root = some w := by
  obtain ⟨t, rfl⟩ := hp
  rw [wordOf] at hw ⊢
  rw [List.findSome?_append, hw]
  rfl

/-- The point of the domain at an index. -/
def domPt (lh j : ℕ) : EF := EF.ofBase ((twoAdicGenerator lh).pow j)

/-- **What a query states**: the leaf's folding is the next polynomial's value at the point of
the index. -/
def queryStmt (lh nv : ℕ) (cs : List EF) (leaf : List EF) (j : ℕ) : SparseStatement :=
  { totalNumVariables := nv
    point := expandFromUnivariate (domPt lh j) nv
    values := [(0, evalMultilinearByEvals leaf cs)] }

/-- Steps that do not draw, each failing or returning a value: all of them. -/
theorem E_mapM {α β : Type} (f : α → VP β) (ok : α → Prop) [DecidablePred ok] (out : α → β)
    (h : List Ev) (v : View)
    (hf : ∀ a (K : β → List Ev → View → ℚ), E ε (f a) K h v = if ok a then K (out a) h v else 0) :
    ∀ (l : List α) (K : List β → List Ev → View → ℚ),
      E ε (l.mapM f) K h v = if ∀ a ∈ l, ok a then K (l.map out) h v else 0
  | [], K => by rw [List.mapM_nil, E_pure]; simp
  | a :: l, K => by
    rw [List.mapM_cons, E_seq, hf]
    by_cases ha : ok a
    · simp only [ha, ↓reduceIte, E_seq, E_pure]
      rw [E_mapM f ok out h v hf l]
      by_cases hl : ∀ a ∈ l, ok a <;> simp [ha, hl]
    · simp [ha]

theorem E_query {root : List F} {w : Word} {h : List Ev} (hw : wordOf h root = some w)
    (lh : ℕ) (base : Bool) (k nv : ℕ) (cs : List EF) (j : ℕ) (v : View)
    (K : SparseStatement → List Ev → View → ℚ) :
    E ε (do
      let leafData ← openingP root lh j fun _ => true
      requireP (leafData.length == (if base then 1 else 5) * 2 ^ k)
      let leaf := if base then leafData.map EF.ofBase else embedEF leafData
      let leafEval := evalMultilinearByEvals leaf cs
      let x := EF.ofBase ((twoAdicGenerator lh).pow j)
      pure ({ totalNumVariables := nv, point := expandFromUnivariate x nv,
              values := [(0, leafEval)] } : SparseStatement)) K h v
      = if (leafOf w lh base k j).isSome then
          K (queryStmt lh nv cs (tableOf w lh base k j) j) h v else 0 := by
  simp only [E_seq, E_openingP, answer, hw, Option.bind_some, E_requireP, E_pure]
  cases hd : w lh j with
  | none => simp [leafOf, hd]
  | some data =>
    cases base <;> by_cases hl : data.length = 5 * 2 ^ k <;> by_cases hl' : data.length = 2 ^ k <;>
      simp [leafOf, tableOf, hd, hl, hl', queryStmt, domPt]

/-- **The queries.** With the indices not all in a set of `A`, each reading a leaf of the word,
they state the leaves' foldings as values of the next polynomial; the indices all fall in the
set with the fraction of `A` to the power of their number, and a proof of work divides the
whole. -/
theorem Eavg_whirQueriesP_le (hε0 : 0 ≤ ε) {root : List F} {w : Word} {h : List Ev}
    (hw : wordOf h root = some w) (lh : ℕ) (round : WhirRound) (base : Bool) (k nv : ℕ)
    (cs : List EF) (hq : 0 < round.numQueries) (G : Finset ℕ) {A : ℕ} (hG : G.card ≤ A)
    {κ : ℚ} (hκ : 0 ≤ κ)
    (hε : powFrac round.queryPowBits * (κ + idxFrac lh A ^ round.numQueries) ≤ ε)
    {K : List SparseStatement → List Ev → View → ℚ} (hK1 : ∀ a h v, K a h v ≤ 1)
    (hK : ∀ (idx : List ℕ) h' v', h <+: h' → idx.length = round.numQueries → (∀ i ∈ idx, i < 2 ^ lh) →
      (∃ i ∈ idx, i ∉ G) → (∀ i ∈ idx, (leafOf w lh base k i).isSome) →
      K (idx.map fun j => queryStmt lh nv cs (tableOf w lh base k j) j) h' v' ≤ κ) :
    Eavg ε (whirQueriesP root lh round base k nv cs) K h ≤ ε := by
  by_cases hlh : lh ≤ 24
  · have heq : whirQueriesP root lh round base k nv cs
        = checkPowGrindingP round.queryPowBits >>= fun _ =>
          sampleInRangeP lh round.numQueries >>= fun indices => indices.mapM fun idx => (do
            let leafData ← openingP root lh idx fun _ => true
            requireP (leafData.length == (if base then 1 else 5) * 2 ^ k)
            let leaf := if base then leafData.map EF.ofBase else embedEF leafData
            let leafEval := evalMultilinearByEvals leaf cs
            let x := EF.ofBase ((twoAdicGenerator lh).pow idx)
            pure ({ totalNumVariables := nv, point := expandFromUnivariate x nv,
                    values := [(0, leafEval)] } : SparseStatement)) := by
      unfold whirQueriesP
      rw [decide_eq_true hlh]
      rfl
    rw [heq]
    unfold Eavg
    simp only [E_seq]
    refine Eavg_checkPow_le hε0 _ hε h fun h' hp => ?_
    refine Eavg_sampleInRangeP_le hq lh G hG hκ h' (fun _ _ _ => E_le_one _ hK1 _ _)
      fun idx h'' v'' hp' hl hlt hex => ?_
    rw [E_mapM _ (fun j => (leafOf w lh base k j).isSome = true)
      (fun j => queryStmt lh nv cs (tableOf w lh base k j) j) h'' v'' fun j K =>
      E_query (wordOf_mono (hp.trans hp') hw) lh base k nv cs j v'' K]
    split
    · next hok => exact hK idx h'' v'' (hp.trans hp') hl hlt hex hok
    · exact hκ
  · refine le_trans (avg_le fun r => le_of_eq ?_) hε0
    unfold whirQueriesP
    rw [E_seq, E_requireP]
    simp [hlh]

end ZkLeanVM.Whir
