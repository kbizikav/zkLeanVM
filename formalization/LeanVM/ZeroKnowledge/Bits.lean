module

public import LeanVM.ZeroKnowledge.Messages

@[expose] public section

/-!
# Fixed-cost sampling from unbiased bits

One word per base element, reduced modulo the field size. Complete residue
blocks cancel in the difference of expectations. Only a final partial block
can contribute any bias. No rejection loop is needed.
-/

namespace LeanVM.ZeroKnowledge.Bits

open LeanVMStatement LeanVM.Fs

def width : ℕ := 176
abbrev Word := Fin (2 ^ width)
def bias : ℚ := P / 2 ^ width

def reduce {n : ℕ} (words : Vec n Word) : Vec n F :=
  fun i => natToF (words i).val

private theorem centered (f : F → ℚ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (q r : ℕ) :
    |∑ i : Fin (q * P + r), (f (natToF i.val) - avg f)| ≤ (r : ℚ) := by
  have hz : ∑ x : F, (f x - avg f) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      avg, mul_div_cancel₀ _ (card_pos' (ι := F)).ne', sub_self]
  have full : ∑ i : Fin (q * P), (f (natToF i.val) - avg f) = 0 := by
    rw [← Equiv.sum_comp (@finProdFinEquiv q P), Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    have eq (j : F) : natToF (finProdFinEquiv (i, j)).val = j := by
      apply Fin.ext
      simp [natToF, finProdFinEquiv, Nat.mod_eq_of_lt j.isLt]
    simpa only [eq] using hz
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, full, zero_add]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hb : 0 ≤ avg f := avg_nonneg fun i => (hf i).1
  have ht : avg f ≤ 1 := avg_le fun i => (hf i).2
  have h (x : F) : |f x - avg f| ≤ 1 := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ hb).trans (hf x).2, (sub_le_self _ (hf x).1).trans ht⟩
  exact (Finset.sum_le_sum (fun i _ => h _)).trans (by simp)

private theorem word (f : F → ℚ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |avg (fun i : Word => f (natToF i.val)) - avg f| ≤ bias := by
  have eq : 2 ^ width / P * P + 2 ^ width % P = 2 ^ width := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hs := centered f hf (2 ^ width / P) (2 ^ width % P)
  rw [eq] at hs
  have hd : 0 < (Fintype.card Word : ℚ) := card_pos'
  rw [← avg_const (ι := Word) (avg f)]
  unfold avg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hd]
  refine (div_le_div_of_nonneg_right hs hd.le).trans ?_
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt _ (NeZero.pos P)).le)
    (by positivity)

private theorem average {X : Type} [Fintype X] [Nonempty X] {f g : X → ℚ} {b : ℚ}
    (h : ∀ x, |f x - g x| ≤ b) : |avg f - avg g| ≤ b := by
  rw [show avg f - avg g = avg (fun x => f x - g x) by
    unfold avg; rw [Finset.sum_sub_distrib, sub_div], abs_le]
  exact ⟨(avg_const (ι := X) _).ge.trans (avg_mono fun x => (abs_le.mp (h x)).1),
    avg_le fun x => (abs_le.mp (h x)).2⟩

theorem distance {n : ℕ} (f : Vec n F → ℚ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |avg (fun w : Vec n Word => f (reduce w)) - avg f| ≤ n * bias := by
  induction n with
  | zero =>
    have eq (x y : Vec 0 F) : f x - f y = 0 := sub_eq_zero.mpr (congrArg f (Subsingleton.elim x y))
    simp only [avg, Fintype.sum_unique, Fintype.card_unique, Nat.cast_zero, Nat.cast_one,
      zero_mul, div_one, eq, abs_zero, le_refl]
  | succ n ih =>
    rw [← avg_equiv (Fin.consEquiv (n := n) fun _ => Word), avg_prod,
      ← avg_equiv (Fin.consEquiv (n := n) fun _ => F) f, avg_prod]
    let g := fun x : F => avg fun v : Vec n F => f (Fin.cons x v)
    have hg (x) : 0 ≤ g x ∧ g x ≤ 1 :=
      ⟨avg_nonneg fun _ => (hf _).1, avg_le fun _ => (hf _).2⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (abs_sub_le _ (avg fun x : Word => g (natToF x.val)) _).trans
      (add_le_add (average fun x => ?_) (word g hg))
    have eq (v : Vec n Word) :
        reduce (Fin.cons x v) = Fin.cons (natToF x.val) (reduce v) := by
      funext i
      cases i using Fin.cases <;> simp [reduce]
    simp only [Fin.consEquiv_apply, eq]
    exact ih (fun v => f (Fin.cons (natToF x.val) v)) fun _ => hf _

end LeanVM.ZeroKnowledge.Bits
