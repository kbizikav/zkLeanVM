module

public import ZkLeanVM.Fs.Grind

@[expose] public section

/-!
# Indices drawn from the sponge

A query's index is the low bits of an element of the sponge. An index falls in a set of `A`
indices with probability bounded by counting the full blocks and the last partial block
(`idxFrac`, `card_index_count`), and `n` indices all fall in it with that to the power `n`
(`avgList_all`): what the rest escapes with after the indices are drawn is at most this, plus what
it does when an index falls outside (`Eavg_sampleInRangeP_le`).
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier

variable {α β : Type} {ε : ℚ}

/-! ## Lists all of whose elements are in a set -/

section
variable {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]

theorem avg_mul_const {ι : Type} [Fintype ι] (f : ι → ℚ) (c : ℚ) :
    avg (fun i => f i * c) = avg f * c := by
  unfold avg
  rw [← Finset.sum_mul]
  ring

/-- The lists of `n` uniform elements all in a set are the set's fraction to the power `n`. -/
theorem avgList_all (S : Finset α) : ∀ n : ℕ,
    avgList n (fun l : List α => if ∀ x ∈ l, x ∈ S then (1 : ℚ) else 0)
      = ((S.card : ℚ) / (Fintype.card α : ℚ)) ^ n
  | 0 => by rw [avgList_zero, pow_zero]; simp
  | n + 1 => by
    rw [avgList_succ, pow_succ, ← avgList_all S n]
    unfold avgList
    rw [← avg_mul_const]
    refine congrArg avg (funext fun r => ?_)
    dsimp only
    by_cases hl : ∀ x ∈ List.ofFn r, x ∈ S
    · rw [ite_eq_left hl, one_mul]
      unfold avg
      rw [Finset.sum_congr rfl fun x _ => show (if ∀ y ∈ List.ofFn r ++ [x], y ∈ S then (1 : ℚ)
        else 0) = if x ∈ S then 1 else 0 from if_congr (by
          simp only [List.mem_append, List.mem_singleton]
          exact ⟨fun h => h x (Or.inr rfl), fun hx y hy => hy.elim (hl y) fun e => e ▸ hx⟩)
          rfl rfl]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hl, zero_mul]
      have : (fun x : α => if ∀ y ∈ List.ofFn r ++ [x], y ∈ S then (1 : ℚ) else 0)
          = fun _ => 0 :=
        funext fun x => ite_eq_right fun h => hl fun y hy => h y (List.mem_append_left _ hy)
      rw [this, avg_const]

/-- **A mean over lists is at most the fraction of those all in a set, plus what the others
give.** -/
theorem avgList_le_all (S : Finset α) (n : ℕ) {g : List α → ℚ} {κ : ℚ} (hκ : 0 ≤ κ)
    (hg1 : ∀ l, g l ≤ 1) (hg : ∀ l, l.length = n → (∃ x ∈ l, x ∉ S) → g l ≤ κ) :
    avgList n g ≤ κ + ((S.card : ℚ) / (Fintype.card α : ℚ)) ^ n := by
  rw [← avgList_all S n, ← avgList_const (α := α) n κ]
  have : avgList n (fun _ : List α => κ) + avgList n (fun l : List α => if ∀ x ∈ l, x ∈ S then
      (1 : ℚ) else 0) = avgList n fun l => κ + if ∀ x ∈ l, x ∈ S then (1 : ℚ) else 0 := by
    unfold avgList avg
    rw [← add_div, ← Finset.sum_add_distrib]
  rw [this]
  refine avgList_mono n fun l hl => ?_
  by_cases h : ∀ x ∈ l, x ∈ S
  · rw [ite_eq_left h]
    linarith [hg1 l]
  · rw [ite_eq_right h, add_zero]
    push Not at h
    exact hg l hl h

end

/-! ## Indices -/

/-- The elements with given low bits are at most the field's size over `2 ^ bits`, rounded up. -/
theorem card_lowBits_le (bits i : ℕ) :
    (Finset.univ.filter fun x : F => x.val % 2 ^ bits = i).card ≤ (P - 1) / 2 ^ bits + 1 := by
  rw [← Finset.card_range ((P - 1) / 2 ^ bits + 1)]
  refine Finset.card_le_card_of_injOn (fun x => x.val / 2 ^ bits) (fun x _ => ?_) fun x hx y hy h => ?_
  · have := x.isLt
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    have h' : x.val / 2 ^ bits = y.val / 2 ^ bits := h
    refine Fin.ext ?_
    rw [← Nat.div_add_mod x.val (2 ^ bits), ← Nat.div_add_mod y.val (2 ^ bits), hx, hy, h']

/-- The elements whose low bits are an index of a set. -/
theorem card_index_le (bits : ℕ) (G : Finset ℕ) :
    (Finset.univ.filter fun x : F => x.val % 2 ^ bits ∈ G).card
      ≤ G.card * ((P - 1) / 2 ^ bits + 1) := by
  have hsub : (Finset.univ.filter fun x : F => x.val % 2 ^ bits ∈ G)
      ⊆ G.biUnion fun i => Finset.univ.filter fun x : F => x.val % 2 ^ bits = i := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_biUnion.mpr ⟨_, hx, by simp⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => card_lowBits_le bits i

/-- A field element consists of full blocks of low bits and a final partial block.
Only residues in that last block can gain an extra representative. -/
def lastBlockHits (bits A : ℕ) : ℕ := min A ((P - 1) % 2 ^ bits + 1)

theorem card_index_count (bits : ℕ) (G : Finset ℕ) {A : ℕ} (hG : G.card ≤ A) :
    (Finset.univ.filter fun x : F => x.val % 2 ^ bits ∈ G).card ≤
      A * ((P - 1) / 2 ^ bits) + lastBlockHits bits A := by
  let w := 2 ^ bits
  let q := (P - 1) / w
  let r := (P - 1) % w + 1
  let full := G ×ˢ Finset.range q
  let last := (G ∩ Finset.range r) ×ˢ ({q} : Finset ℕ)
  have hlast : (G ∩ Finset.range r).card ≤ min A r := by
    apply le_min
    · exact (Finset.card_le_card Finset.inter_subset_left).trans hG
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_range r).le
  have hcard : (full ∪ last).card ≤ A * ((P - 1) / 2 ^ bits) + lastBlockHits bits A := by
    apply (Finset.card_union_le full last).trans
    simp only [full, last, Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right q hG) hlast
  refine le_trans (Finset.card_le_card_of_injOn (fun x : F => (x.val % w, x.val / w)) ?_ ?_) hcard
  · intro x hx
    have hm : x.val % w ∈ G := (Finset.mem_filter.mp hx).2
    have hval : x.val ≤ P - 1 := by have := x.isLt; omega
    rcases (Nat.div_le_div_right (c := w) hval).lt_or_eq with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_product.mpr ⟨hm, Finset.mem_range.mpr h⟩))
    · have hmod : x.val % w < r := by
        have hx' := Nat.mod_add_div x.val w
        rw [h] at hx'
        have hp := Nat.mod_add_div (P - 1) w
        unfold r
        omega
      exact Finset.mem_union.mpr (.inr (Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hm, Finset.mem_range.mpr hmod⟩, Finset.mem_singleton.mpr h⟩))
  · intro x _ y _ h
    obtain ⟨hm, hd⟩ := Prod.mk.inj h
    exact Fin.ext (by rw [← Nat.mod_add_div x.val w, hm, hd, Nat.mod_add_div])

/-- **The probability that an index falls in a set of `A` indices**, at most. -/
noncomputable def idxFrac (bits A : ℕ) : ℚ :=
  ((A * ((P - 1) / 2 ^ bits) + lastBlockHits bits A : ℕ) : ℚ) / (Fintype.card F : ℚ)

theorem idxFrac_nonneg (bits A : ℕ) : 0 ≤ idxFrac bits A :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Indices are drawn from the sponge**: what the rest escapes with after `n` indices is at
most what it does when an index falls outside a set of `A`, plus the probability that all fall in
it. -/
theorem Eavg_sampleInRangeP_le {n : ℕ} (hn : 0 < n) (bits : ℕ) (G : Finset ℕ) {A : ℕ}
    (hG : G.card ≤ A) {κ : ℚ} (hκ : 0 ≤ κ) {K : List ℕ → List Ev → View → ℚ} (h : List Ev)
    (hK1 : ∀ a h v, K a h v ≤ 1)
    (hK : ∀ idx h' v', h <+: h' → idx.length = n → (∀ i ∈ idx, i < 2 ^ bits) →
      (∃ i ∈ idx, i ∉ G) → K idx h' v' ≤ κ) :
    Eavg ε (sampleInRangeP bits n) K h ≤ κ + idxFrac bits A ^ n := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, (n + rate - 1) / rate = k + 1 :=
    ⟨(n + rate - 1) / rate - 1, by simp only [rate]; omega⟩
  have hle : n ≤ 8 * (k + 1) := by simp only [rate] at hk; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  let S : Finset F := Finset.univ.filter fun x : F => x.val % 2 ^ bits ∈ G
  let g : List F → ℚ := fun l => if (∃ x ∈ l, x ∉ S) then κ else 1
  have hbound : avgList n g ≤ κ + idxFrac bits A ^ n := by
    by_cases hκ1 : κ ≤ 1
    · refine (avgList_le_all S n hκ (fun l => by simp only [g]; split <;> simp [hκ1])
        fun l _ hl => by simp only [g]; rw [ite_eq_left hl]).trans (add_le_add le_rfl ?_)
      refine pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ n
      exact div_le_div_of_nonneg_right (by
        exact_mod_cast card_index_count bits G hG) (Nat.cast_nonneg _)
    · have h1 : avgList n g ≤ κ := (avgList_mono n fun l _ => by
        simp only [g]; split <;> linarith).trans (avgList_const n κ).le
      linarith [pow_nonneg (idxFrac_nonneg bits A) n]
  rw [← avgList_take n j, ← hj] at hbound
  refine le_trans ?_ hbound
  unfold Eavg sampleInRangeP
  simp only [hk, E_seq, E_pure]
  refine Eavg_sampleRatesP_le k _ h fun flat h' v' hp hl => ?_
  show _ ≤ g (flat.take n)
  simp only [g]
  split
  · next hx =>
    obtain ⟨x, hx, hxS⟩ := hx
    refine hK _ _ _ hp (by rw [List.length_map, List.length_take, hl]; omega)
      (fun i hi => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hi
        exact Nat.mod_lt _ (Nat.two_pow_pos _))
      ⟨x.val % 2 ^ bits, List.mem_map.mpr ⟨x, hx, rfl⟩, fun hG' => hxS ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hG'
  · exact hK1 _ _ _

end ZkLeanVM.Fs
