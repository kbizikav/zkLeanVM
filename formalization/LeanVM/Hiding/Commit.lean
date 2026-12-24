module

public import LeanVM.Hiding.Many
public import LeanVM.Hiding.Salt
public import LeanVM.Hiding.Chunks

@[expose] public section

/-!
# Salted leaves

A leaf is a row followed by a salt of `k ≥ 4` uniform field elements, its length `8 * (n + 1)`;
its digest is the verifier's sponge (`spongeHash`) on its chunks of eight, last to first. A game
given the digests of rows so salted returns as one given uniform rates (`ex_leaves`), whatever
the rows.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

variable {α : Type}

/-! ## The sponge on lists -/

theorem getD_of_lt (l : List F) {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Eight elements as a half of a state. -/
def toHalf (ch : List F) : Half := fun i => ch.getD i.val 0

/-- The sponge of `spongeHash` from `start`: each chunk overwrites the rate, then the
permutation. -/
def spongeC (start : List F) (chunks : List (List F)) : Comp (List F) :=
  (·.drop capacity) <$> chunks.foldlM
    (fun (full : List F) chunk => oraclePermutation (full.take capacity ++ chunk)) start

/-- The sponge's first state for `total` elements (`spongeHash`). -/
def startList (total : Nat) : List F :=
  natToF total :: List.replicate (capacity - 1) 0 ++ List.replicate rate 0

/-- The digest of a leaf, as `merkleVerifyPath` computes it. -/
def leafHash (leaf : List F) : Comp (List F) :=
  spongeC (startList leaf.length) (chunks8 leaf).reverse

/-- The first state as a state. -/
def startState (total : Nat) : PoseidonState := Vector.ofFn fun i => (startList total).getD i.val 0

theorem startState_toList (total : Nat) : (startState total).toList = startList total := by
  apply List.ext_getElem
  · simp [startState, startList, capacity, rate]
  · intro i h₁ h₂
    simp only [startState, Vector.getElem_toList, Vector.getElem_ofFn]
    exact getD_of_lt _ h₂

theorem oracle_step (s : PoseidonState) {ch : List F} (h : ch.length = 8) :
    oraclePermutation (s.toList.take capacity ++ ch)
      = (·.toList) <$> queryPermutation (stepInput s (toHalf ch)) := by
  unfold oraclePermutation
  congr 2
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, stepInput, splitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    toHalf, capacity]
  by_cases hi8 : i < 8
  · rw [dite_eq_left hi8, getD_of_lt _ (by simp; omega),
      List.getElem_append_left (by simp; omega)]
    simp
  · rw [dite_eq_right hi8, getD_of_lt _ (by simp; omega),
      List.getElem_append_right (by simp; omega), getD_of_lt _ (by omega)]
    simp

theorem foldlM_eq_absorb : ∀ (chunks : List (List F)), (∀ c ∈ chunks, c.length = 8) →
    ∀ s : PoseidonState, chunks.foldlM
      (fun (full : List F) chunk => oraclePermutation (full.take capacity ++ chunk)) s.toList
      = (·.toList) <$> absorb s (chunks.map toHalf)
  | [], _, s => rfl
  | c :: cs, h, s => by
    rw [List.foldlM_cons, oracle_step s (h c (List.mem_cons_self ..)), bind_map_left]
    simp only [List.map_cons, absorb]
    show _ = Free.bind (Free.query _ _) _
    simp only [Free.bind]
    show Free.bind (Free.query _ Free.pure) _ = _
    simp only [Free.bind]
    congr 1
    funext y
    exact foldlM_eq_absorb cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) y

theorem rateOf_eq (y : PoseidonState) : y.toList.drop capacity = List.ofFn (splitEquiv y).2 := by
  have := rateOf_split (splitEquiv y).1 (splitEquiv y).2
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
  exact this

/-- The verifier's sponge is the sponge of states. -/
theorem spongeC_eq (total : Nat) (chunks : List (List F)) (h : ∀ c ∈ chunks, c.length = 8) :
    spongeC (startList total) chunks
      = (fun y => List.ofFn (splitEquiv y).2) <$> absorb (startState total) (chunks.map toHalf) := by
  unfold spongeC
  rw [← startState_toList, foldlM_eq_absorb chunks h, ← comp_map]
  congr 1
  funext y
  exact rateOf_eq y

/-! ## A salted leaf -/

/-- A salt of `k` elements as it is, any other list cut or padded to `k`. -/
def fitSalt (k : Nat) (σ : List F) : List F := (σ ++ List.replicate k 0).take k

theorem fitSalt_length (k : Nat) (σ : List F) : (fitSalt k σ).length = k := by
  simp [fitSalt]

theorem fitSalt_eq {k : Nat} {σ : List F} (h : σ.length = k) : fitSalt k σ = σ := by
  simp [fitSalt, ← h]

/-- The salted leaf of `row` as an input of the sponge, `n + 1` chunks. -/
def saltedRow (k n : Nat) (row : List F) : Salted (List F) where
  T := saltC k
  c := fun σ => toHalf ((row ++ fitSalt k σ).drop (8 * n))
  rest := fun σ => ((chunks8 ((row ++ fitSalt k σ).take (8 * n))).reverse).map toHalf

theorem may_saltC_length : ∀ (k : Nat) (σ : List F), May (saltC k) σ → σ.length = k
  | 0, σ, h => by
    have := (may_pure _ _).mp h
    rw [this]; rfl
  | k + 1, σ, h => by
    obtain ⟨a, _, h⟩ := (may_bind _ _ _).mp h
    obtain ⟨l, hl, h⟩ := (may_bind _ _ _).mp h
    rw [(may_pure _ _).mp h, List.length_cons, may_saltC_length k l hl]

/-- The leaf's first chunk holds the salt's last four elements: it is any given one with
probability at most `1 / P^4`. -/
theorem ex_saltedRow_first {k n : Nat} (hk : 4 ≤ k) (row : List F)
    (hlen : row.length + k = 8 * (n + 1)) (s₀ z : PoseidonState) :
    Ex (saltedRow k n row).T (fun σ => ind (z = stepInput s₀ ((saltedRow k n row).c σ)))
      ≤ (1 / (P : ℚ)) ^ 4 := by
  set r := (splitEquiv z).2
  set t : List F := [r 4, r 5, r 6, r 7]
  have hle : ∀ σ, May (saltC k) σ →
      ind (z = stepInput s₀ ((saltedRow k n row).c σ)) ≤ ind (σ.drop (k - 4) = t) := by
    intro σ hσ
    have hσl := may_saltC_length k σ hσ
    simp only [saltedRow, fitSalt_eq hσl]
    refine ind_mono fun hz => ?_
    have hr : toHalf ((row ++ σ).drop (8 * n)) = r := by
      simp only [r, hz, rate_stepInput]
    have hj : ∀ j : Fin 4, σ[k - 4 + j.val]'(by omega) = r ⟨4 + j.val, by omega⟩ := by
      intro j
      rw [← hr]
      simp only [toHalf]
      rw [getD_of_lt _ (by simp; omega), List.getElem_drop,
        List.getElem_append_right (by omega)]
      congr 1
      omega
    apply List.ext_getElem
    · simp [t]; omega
    · intro i h₁ h₂
      have hi : i < 4 := by simpa [t] using h₂
      rw [List.getElem_drop]
      have := hj ⟨i, hi⟩
      simp only at this
      rw [this]
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
  refine (ex_mono_may _ hle).trans ?_
  exact ex_salt_drop k 4 t hk

theorem saltedRow_rest_length {k n : Nat} (row : List F) (hlen : row.length + k = 8 * (n + 1))
    (σ : List F) : ((saltedRow k n row).rest σ).length = n := by
  simp only [saltedRow, List.length_map, List.length_reverse]
  exact (chunks8_length n _ (by simp [fitSalt_length]; omega)).2

/-- The digest of a salted leaf is the sponge of its input. -/
theorem leafHash_salted {k n : Nat} (row : List F) (hlen : row.length + k = 8 * (n + 1))
    (σ : List F) (hσ : σ.length = k) :
    leafHash (row ++ σ) = (fun y => List.ofFn (splitEquiv y).2) <$>
      absorb (startState (8 * (n + 1)))
        ((saltedRow k n row).c σ :: (saltedRow k n row).rest σ) := by
  have hl : (row ++ σ).length = 8 * (n + 1) := by simp; omega
  unfold leafHash
  simp only [saltedRow, fitSalt_eq hσ]
  rw [chunks8_reverse n _ hl, spongeC_eq, hl]
  · rfl
  · intro c hc
    rcases List.mem_cons.mp hc with hc | hc
    · rw [hc]; simp; omega
    · exact (chunks8_length n _ (by simp; omega)).1 c (List.mem_reverse.mp hc)

/-! ## Many salted leaves -/

/-- The digests of the rows salted by `σs`, then `K` on them. -/
def leavesThen (K : List (List F) → Comp α) : List (List F) → List (List F) → Comp α
  | r :: rs, σ :: σs => leafHash (r ++ σ) >>= fun d => leavesThen (fun ds => K (d :: ds)) rs σs
  | _, _ => K []

theorem may_saltsC_rows {k n : Nat} : ∀ (rows σs : List (List F)),
    May (saltsC (rows.map (saltedRow k n))) σs →
    List.Forall₂ (fun (_ : Salted (List F)) σ => σ.length = k) (rows.map (saltedRow k n)) σs
  | [], σs, h => by rw [(may_pure _ _).mp h]; exact List.Forall₂.nil
  | r :: rs, σs, h => by
    obtain ⟨σ, hσ, h⟩ := (may_bind _ _ _).mp h
    obtain ⟨σs', hσs, h⟩ := (may_bind _ _ _).mp h
    rw [(may_pure _ _).mp h]
    exact List.Forall₂.cons (may_saltC_length k σ hσ) (may_saltsC_rows rs σs' hσs)

theorem leavesThen_eq {k n : Nat} (K : List (List F) → Comp α) : ∀ (rows σs : List (List F)),
    (∀ r ∈ rows, r.length + k = 8 * (n + 1)) →
    List.Forall₂ (fun (_ : Salted (List F)) σ => σ.length = k) (rows.map (saltedRow k n)) σs →
    leavesThen K rows σs = spongesThen (startState (8 * (n + 1)))
      (fun ds => K (ds.map List.ofFn)) (rows.map (saltedRow k n)) σs
  | [], σs, _, h => by
    cases h; rfl
  | r :: rs, σs, hr, h => by
    cases h with
    | cons hσ hrest =>
      rename_i σ σs'
      simp only [List.map_cons, leavesThen, spongesThen]
      rw [leafHash_salted r (hr r (List.mem_cons_self ..)) σ hσ, bind_map_left]
      congr 1
      funext y
      rw [leavesThen_eq (fun ds => K (List.ofFn (splitEquiv y).2 :: ds)) rs σs'
        (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')) hrest]

/-- **Salted leaves hide their rows.** Rows of width `w`, each followed by `k ≥ 4` uniform field
elements, the leaf `8 * (n + 1)` elements: a game `K` given their digests, making at most `Q`
calls of the permutation from the edges `E`, returns as when given the rates of uniform states,
which depend on no row. -/
theorem ex_leaves {k n Q N : Nat} (hk : 4 ≤ k) (rows : List (List F))
    (hrows : ∀ r ∈ rows, r.length + k = 8 * (n + 1)) (K : List (List F) → Comp α)
    {f : α → ℚ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    (hK : ∀ ds, (K ds).QueryCostAtMost permutationCallCost Q) (E : Edges)
    (hE : E.length + rows.length * (n + 1) + Q ≤ N) (hN : N + (n + 1) < stateCount) :
    |Ex (saltsC (rows.map (saltedRow k n))) (fun σs =>
        Ex (((leavesThen K rows σs).interp lazyPermutation).run E) (fun p => f p.1))
      - Ex (ratesC rows.length) (fun ds =>
        Ex (((K (ds.map List.ofFn)).interp lazyPermutation).run E) (fun p => f p.1))|
      ≤ rows.length * saltedBound E ((1 / (P : ℚ)) ^ 4) n (rows.length * (n + 1) + Q) N := by
  have hreal : Ex (saltsC (rows.map (saltedRow k n))) (fun σs =>
      Ex (((leavesThen K rows σs).interp lazyPermutation).run E) (fun p => f p.1))
      = Ex (saltsC (rows.map (saltedRow k n))) (fun σs =>
        Ex (((spongesThen (startState (8 * (n + 1))) (fun ds => K (ds.map List.ofFn))
          (rows.map (saltedRow k n)) σs).interp lazyPermutation).run E) (fun p => f p.1)) := by
    have hpt : ∀ σs, May (saltsC (rows.map (saltedRow k n))) σs →
        Ex (((leavesThen K rows σs).interp lazyPermutation).run E) (fun p => f p.1)
        = Ex (((spongesThen (startState (8 * (n + 1))) (fun ds => K (ds.map List.ofFn))
          (rows.map (saltedRow k n)) σs).interp lazyPermutation).run E) (fun p => f p.1) := by
      intro σs hσs
      rw [leavesThen_eq K rows σs hrows (may_saltsC_rows rows σs hσs)]
    exact le_antisymm (ex_mono_may _ fun σs h => (hpt σs h).le)
      (ex_mono_may _ fun σs h => (hpt σs h).ge)
  rw [hreal]
  have hl : rows.length = (rows.map (saltedRow k n)).length := (List.length_map _).symm
  have h := ex_many (startState (8 * (n + 1))) E (m := n) (Q := Q) (N := N)
    (ε := (1 / (P : ℚ)) ^ 4) (by positivity) hf (rows.map (saltedRow k n))
    (fun ds => K (ds.map List.ofFn))
    (fun l hl' θ => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl'
      exact saltedRow_rest_length r (hrows r hr) θ)
    (fun l hl' z => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl'
      exact ex_saltedRow_first hk r (hrows r hr) _ z)
    (fun ds => hK _) (by rw [← hl]; exact hE) hN
  rw [← hl] at h
  exact h

/-- **Two choices of rows look alike under their salts**: a game given the digests tells them
apart by at most twice the bound of `ex_leaves`. -/
theorem leaves_hide {k n Q N : Nat} (hk : 4 ≤ k) (rows₁ rows₂ : List (List F))
    (hlen : rows₁.length = rows₂.length)
    (h₁ : ∀ r ∈ rows₁, r.length + k = 8 * (n + 1)) (h₂ : ∀ r ∈ rows₂, r.length + k = 8 * (n + 1))
    (K : List (List F) → Comp α) {f : α → ℚ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    (hK : ∀ ds, (K ds).QueryCostAtMost permutationCallCost Q) (E : Edges)
    (hE : E.length + rows₁.length * (n + 1) + Q ≤ N) (hN : N + (n + 1) < stateCount) :
    |Ex (saltsC (rows₁.map (saltedRow k n))) (fun σs =>
        Ex (((leavesThen K rows₁ σs).interp lazyPermutation).run E) (fun p => f p.1))
      - Ex (saltsC (rows₂.map (saltedRow k n))) (fun σs =>
        Ex (((leavesThen K rows₂ σs).interp lazyPermutation).run E) (fun p => f p.1))|
      ≤ 2 * (rows₁.length * saltedBound E ((1 / (P : ℚ)) ^ 4) n (rows₁.length * (n + 1) + Q) N) := by
  have a := ex_leaves hk rows₁ h₁ K hf hK E hE hN
  have b := ex_leaves hk rows₂ h₂ K hf hK E (by rw [← hlen]; exact hE) hN
  rw [← hlen] at b
  calc _ ≤ _ := abs_sub_le _ (Ex (ratesC rows₁.length) (fun ds =>
        Ex (((K (ds.map List.ofFn)).interp lazyPermutation).run E) (fun p => f p.1))) _
    _ ≤ _ := by rw [abs_sub_comm] at b; linarith

end LeanVM.Hiding
