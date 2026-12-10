module

public import ZkLeanVM.Terminal.Rounds
public import ZkLeanVM.Whir.Steps

@[expose] public section

/-!
# The terminal opening's steps

As `Whir/Steps.lean`, in means over uniform bytes: what each part of a round of the terminal
opening escapes with, whatever follows it.

* A commitment and its out-of-domain points (`mE_parseCommitmentP_good`).
* The query indices, after their proof of work: uniform below the tree's size, so all of them
  fall in a set of `A` with `(A / 2 ^ lh) ^ n` (`mE_queryIndicesP_le`).
* The leaves opened: those of the word committed under the root (`mE_openLeavesP`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier
open ZkLeanVM.Fs (Word avg avg_mono avg_const avg_le avg_nonneg avgList avgList_mono avgList_le_all)
open ZkLeanVM.Whir (leafOf tableOf queryStmt domPt)

variable {α β : Type} {ε : ℚ} {h : List KEv}

/-! ## The words of a history -/

theorem kwordOf_mono {h h' : List KEv} {root : List F} {w : Word} (hp : h <+: h')
    (hw : kwordOf h root = some w) : kwordOf h' root = some w := by
  obtain ⟨t, rfl⟩ := hp
  rw [kwordOf] at hw ⊢
  rw [List.findSome?_append, hw]
  rfl

/-- A root committed to holds a word: the one first committed under it. -/
theorem kwordOf_commit (h : List KEv) (root : List F) (word : Word) :
    kwordOf (h ++ [KEv.commit root word]) root
      = some ((kwordOf (h ++ [KEv.commit root word]) root).getD word) := by
  cases hw : kwordOf h root with
  | some w' =>
    rw [kwordOf_mono (h' := h ++ [KEv.commit root word]) (List.prefix_append _ _) hw]
    rfl
  | none =>
    have : kwordOf (h ++ [KEv.commit root word]) root = some word := by
      rw [kwordOf] at hw ⊢
      rw [List.findSome?_append, hw]
      simp
    rw [this]
    rfl

/-! ## A commitment -/

/-- **A Merkle root of the proof**: the group ends, and what follows starts a new one. -/
theorem mE_readRootP {K : List F → List KEv → ℚ}
    (hK : ∀ (root : List F) (word : Word), root.length = 8 → (decode240 root).isSome →
      K root (h ++ [KEv.commit root word]) ≤ ε) :
    mE ε readRootP K h = 0 := by
  simp only [readRootP, mE]
  exact ite_eq_left hK

theorem mE_openingP (root : List F) (lh i : ℕ) (pre : List F → Bool)
    {K : List F → List KEv → ℚ} :
    mE ε (openingP root lh i pre) K h =
      match kanswer h root lh i with
      | some leaf => if pre leaf then K leaf h else 0
      | none => 0 := by
  simp only [openingP, mE]
  cases kanswer h root lh i <;> rfl

open Classical in
/-- **A commitment read with its out-of-domain points**: it escapes nothing if the points are
good but for a fraction `ε` of them, and good points and their answers are followed by a group
that escapes with at most `ε`. -/
theorem mE_parseCommitmentP_good (n : ℕ) {ood : ℕ} (hood : 0 < ood)
    (good : List F → Word → List EF → Prop) {K : WhirCommitment → List KEv → ℚ}
    (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1) (h : List KEv)
    (hg : ∀ root word, root.length = 8 →
      avgList ood (fun pts => if good root word pts then (0 : ℚ) else 1) ≤ ε)
    (hK : ∀ root word pts values, root.length = 8 → pts.length = ood →
      values.length = 5 * ood → good root word pts →
      K ⟨n, root, pts, embedEF values⟩ (h ++ [KEv.commit root word] ++ [KEv.read values]) ≤ ε) :
    mE ε (parseCommitmentP n ood) K h = 0 := by
  unfold parseCommitmentP
  rw [mE_seq]
  refine mE_readRootP fun root word hr _ => ?_
  rw [mE_seq]
  refine (mE_drawEFsP_le ood fun pts h' => mE_nonneg _ hK0 h').trans
    ((avgList_mono ood fun pts hl => ?_).trans (hg root word hr))
  split
  · next hgd =>
    rw [mE_seq]
    refine (mE_readEFsP hood fun values hl' => ?_).le
    rw [mE_pure]
    exact hK root word pts values hr hl hl' hgd
  · exact mE_le_one _ hK1 _

/-! ## The queries -/

/-- **The query indices**, after their proof of work: with the indices not all in a set of `A`,
the rest escapes with at most `κ`; the indices all fall in the set with the fraction of `A` to
the power of their number, and the work divides the whole. What precedes is a message. -/
theorem mE_queryIndicesP_le (hε0 : 0 ≤ ε) (lh : ℕ) (round : WhirRound)
    (hbits : round.queryPowBits ≤ 32) (G : Finset ℕ) {A : ℕ} (hG : G.card ≤ A) {κ : ℚ}
    (hκ : 0 ≤ κ)
    (hε : (κ + ((A : ℚ) / 2 ^ lh) ^ round.numQueries) / 2 ^ round.queryPowBits ≤ ε)
    {K : List ℕ → List KEv → ℚ} (hK0 : ∀ a h, 0 ≤ K a h) (hK1 : ∀ a h, K a h ≤ 1)
    (hK : ∀ (idx : List ℕ) h', h <+: h' → idx.length = round.numQueries →
      (∀ i ∈ idx, i < 2 ^ lh) → (∃ i ∈ idx, i ∉ G) → K idx h' ≤ κ) :
    mE ε (queryIndicesP lh round) K h ≤ ε := by
  classical
  unfold queryIndicesP
  rw [mE_seq, mE_needP]
  split
  swap
  · exact hε0
  next hlh =>
  have hlh' : lh ≤ 24 := by simpa using hlh
  have hdraw : ∀ h₁, h <+: h₁ → mE ε (drawIndicesP lh round.numQueries) K h₁
      ≤ κ + ((A : ℚ) / 2 ^ lh) ^ round.numQueries := by
    intro h₁ hp₁
    let S : Finset (Fin (2 ^ lh)) := Finset.univ.filter fun v => v.val ∈ G
    have hS : S.card ≤ A := le_trans (Finset.card_le_card_of_injOn (fun v => v.val)
      (fun v hv => (Finset.mem_filter.mp hv).2) fun a _ b _ hab => Fin.ext hab) hG
    refine (mE_drawIndicesP_le (by omega) _ hK0).trans ((avgList_le_all S _ hκ
      (fun l => hK1 _ _) fun l hl hex => ?_).trans (add_le_add le_rfl ?_))
    · refine hK _ h₁ hp₁ (by rw [List.length_map, hl]) (fun i hi => ?_) ?_
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
        exact v.isLt
      · obtain ⟨x, hx, hxS⟩ := hex
        exact ⟨x.val, List.mem_map.mpr ⟨x, hx, rfl⟩, fun hG' =>
          hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'⟩)⟩
    · refine pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ _
      rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hS) (by positivity)
  rw [mE_seq]
  by_cases hb : round.queryPowBits = 0
  · rw [hb, show checkPowP 0 = pure () from rfl, mE_pure]
    refine (hdraw _ (List.prefix_refl _)).trans (le_trans (le_of_eq ?_) hε)
    rw [hb, pow_zero, div_one]
  · exact le_trans (le_of_eq (mE_checkPowP hb hbits hε fun h₁ hp₁ => hdraw h₁ hp₁)) hε0

/-- Steps that do not draw, each failing or returning a value: all of them. -/
theorem mE_mapM_det (f : α → KP β) (ok : α → Prop) [DecidablePred ok] (out : α → β)
    (h : List KEv)
    (hf : ∀ a (K : β → List KEv → ℚ), mE ε (f a) K h = if ok a then K (out a) h else 0) :
    ∀ (l : List α) (K : List β → List KEv → ℚ),
      mE ε (l.mapM f) K h = if ∀ a ∈ l, ok a then K (l.map out) h else 0
  | [], K => by rw [List.mapM_nil, mE_pure]; simp
  | a :: l, K => by
    rw [List.mapM_cons, mE_seq, hf]
    by_cases ha : ok a
    · simp only [ha, ↓reduceIte, mE_seq, mE_pure]
      rw [mE_mapM_det f ok out h hf l]
      by_cases hl : ∀ a ∈ l, ok a <;> simp [ha, hl]
    · simp [ha]

/-- A leaf opened and folded: the committed word's. -/
theorem mE_openLeaf {root : List F} {w : Word} {h : List KEv} (hw : kwordOf h root = some w)
    (lh : ℕ) (base : Bool) (k : ℕ) (cs : List EF) (j : ℕ) (K : EF → List KEv → ℚ) :
    mE ε (do
      let leafData ← openingP root lh j
        fun l => l.length == (if base then 1 else 5) * 2 ^ k
      let leaf := if base then leafData.map EF.ofBase else embedEF leafData
      pure (evalMultilinearByEvals leaf cs)) K h
      = if (leafOf w lh base k j).isSome then
          K (evalMultilinearByEvals (tableOf w lh base k j) cs) h else 0 := by
  simp only [mE_seq, mE_openingP, kanswer, hw, Option.bind_some, mE_pure]
  cases hd : w lh j with
  | none => simp [leafOf, hd]
  | some data =>
    cases base <;> by_cases hl : data.length = 5 * 2 ^ k <;> by_cases hl' : data.length = 2 ^ k <;>
      simp [leafOf, tableOf, hd, hl, hl']

/-- **The leaves opened** are the committed word's, each folded. -/
theorem mE_openLeavesP {root : List F} {w : Word} {h : List KEv}
    (hw : kwordOf h root = some w) (lh : ℕ) (idx : List ℕ) (base : Bool) (k : ℕ) (cs : List EF)
    (K : List EF → List KEv → ℚ) :
    mE ε (openLeavesP root lh idx base k cs) K h
      = if ∀ j ∈ idx, (leafOf w lh base k j).isSome = true then
          K (idx.map fun j => evalMultilinearByEvals (tableOf w lh base k j) cs) h else 0 := by
  unfold openLeavesP
  exact mE_mapM_det _ (fun j => (leafOf w lh base k j).isSome = true) _ h
    (fun j K => mE_openLeaf hw lh base k cs j K) idx K

/-- The statements of folded values, each of the index it was opened at. -/
theorem stirStatements_map (lh nv : ℕ) (f : ℕ → EF) (idx : List ℕ) :
    stirStatements lh nv idx (idx.map f) = idx.map fun j =>
      ({ totalNumVariables := nv, point := expandFromUnivariate (domPt lh j) nv,
         values := [(0, f j)] } : SparseStatement) := by
  unfold stirStatements
  induction idx with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.zipWith_cons_cons, ih]
    rfl

end ZkLeanVM.Terminal
