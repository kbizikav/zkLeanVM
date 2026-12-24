module

public import LeanVM.Hiding.Leaf
public import LeanVMStatement.Verifier.Merkle

@[expose] public section

/-!
# The salt of a leaf

A leaf is a row followed by a salt of uniform field elements, at least four, its length a
multiple of eight. The sponge hashes its chunks of eight last to first (`chunks8`), so the first
input holds the salt's last four elements: it is any given state with probability at most
`1 / P^4` (`ex_salt_first`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

theorem P_pos : 0 < P := by unfold P; norm_num

/-- A uniform field element. -/
def fieldC : Coins F :=
  (fun i => ⟨i.val, by have := i.isLt; have := P_pos; omega⟩) <$> coin (P - 1)

/-- `n` uniform field elements. -/
def saltC : ℕ → Coins (List F)
  | 0 => pure []
  | n + 1 => fieldC >>= fun a => saltC n >>= fun l => pure (a :: l)

theorem ex_fieldC_eq (t : F) : Ex fieldC (fun a => ind (a = t)) = 1 / P := by
  rw [fieldC, ex_map, ex_coin]
  have ht : t.val < P - 1 + 1 := by have := t.isLt; have := P_pos; omega
  rw [Fintype.sum_eq_single ⟨t.val, ht⟩ fun i hi => by
    simp only [Function.comp_apply]
    exact ind_of_not fun h => hi (Fin.ext (by have := congrArg Fin.val h; simpa using this))]
  simp only [Function.comp_apply]
  rw [ind_of trivial]
  have : ((P - 1 : ℕ) : ℚ) + 1 = P := by
    have := P_pos
    have h : P - 1 + 1 = P := Nat.sub_add_cancel (by omega)
    exact_mod_cast h
  rw [this]

theorem ex_mul_const {α : Type} (c : Coins α) (f : α → ℚ) (r : ℚ) :
    Ex c (fun a => f a * r) = Ex c f * r := by
  have := ex_div_const c f r⁻¹
  simpa only [div_inv_eq_mul] using this

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p
  · by_cases hq : q
    · rw [ind_of ⟨hp, hq⟩, ind_of hp, ind_of hq, one_mul]
    · rw [ind_of_not (fun h => hq h.2), ind_of_not hq, mul_zero]
  · rw [ind_of_not (fun h => hp h.1), ind_of_not hp, zero_mul]

/-- The last `k` elements of a salt are given ones with probability at most `1 / P^k`. -/
theorem ex_salt_drop : ∀ (n k : ℕ) (t : List F), k ≤ n →
    Ex (saltC n) (fun l => ind (l.drop (n - k) = t)) ≤ (1 / (P : ℚ)) ^ k := by
  intro n
  induction n with
  | zero =>
    intro k t hk
    rw [Nat.le_zero.mp hk]
    exact (ex_le_const _ fun l => ind_le_one _).trans (by norm_num)
  | succ n ih =>
    intro k t hk
    show Ex (fieldC >>= fun a => saltC n >>= fun l => pure (a :: l)) _ ≤ _
    simp only [ex_bind, ex_pure']
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · have h : n + 1 - k = (n - k) + 1 := by omega
      simp only [h, List.drop_succ_cons]
      exact ex_le_const _ fun a => ih k t (by omega)
    · have hk' : k = n + 1 := le_antisymm hk hge
      subst hk'
      simp only [Nat.sub_self, List.drop_zero]
      cases t with
      | nil =>
        have : ∀ (a : F) (l : List F), ind (a :: l = []) = 0 := fun a l => ind_of_not (List.cons_ne_nil a l)
        simp only [this, ex_const]
        positivity
      | cons t₀ t' =>
        have hsplit : ∀ a l, ind ((a :: l : List F) = t₀ :: t') = ind (l = t') * ind (a = t₀) := by
          intro a l
          rw [List.cons.injEq, ind_and, mul_comm]
        simp only [hsplit, ex_mul_const]
        have hrest : ∀ a, Ex (saltC n) (fun l => ind (l = t')) * ind (a = t₀)
            ≤ (1 / (P : ℚ)) ^ n * ind (a = t₀) := fun a => by
          have := ih n t' le_rfl
          simp only [Nat.sub_self, List.drop_zero] at this
          exact mul_le_mul_of_nonneg_right this (ind_nonneg _)
        refine (ex_mono fieldC hrest).trans ?_
        rw [show (fun a => (1 / (P : ℚ)) ^ n * ind (a = t₀)) = fun a => ind (a = t₀) * (1 / (P : ℚ)) ^ n
          from funext fun a => mul_comm _ _, ex_mul_const, ex_fieldC_eq, pow_succ]
        ring_nf
        exact le_rfl

end LeanVM.Hiding
