module

public import ZkLeanVM.Fs.Escape
public import ZkLeanVM.Fs.Code
public import ZkLeanVM.Run
public import ZkLeanVM.ExtField

@[expose] public section

/-!
# Challenges are uniform

The verifier's `n` extension challenges are the first `5 n` elements of as many rates as hold
them, a permutation between two. Each rate being uniform, they are `n` uniform extension
elements: what the rest escapes with after them is at most its mean over the lists of `n`
extension elements (`Eavg_sampleEFsP_le`).

So if each challenge, given those before it, has at most `b` bad values, the group escapes with
at most `n b / |EF|` more than its rest does on challenges none of which is bad
(`Eavg_sampleEFsP_seq`).
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier

variable {ε : ℚ}

/-! ## Means over products -/

theorem avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Fintype.sum_equiv e (fun a => f (e a)) f fun _ => rfl, Fintype.card_congr e]

theorem avg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    avg f = avg fun a => avg fun b => f (a, b) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv]
  ring

/-! ## Lists of uniform elements -/

/-- **The mean over the lists of `n` elements** of a finite type. -/
noncomputable def avgList {α : Type} [Fintype α] (n : ℕ) (g : List α → ℚ) : ℚ :=
  avg fun r : Fin n → α => g (List.ofFn r)

section
variable {α : Type} [Fintype α]

theorem avgList_zero (g : List α → ℚ) : avgList 0 g = g [] := by
  unfold avgList avg
  rw [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one, List.ofFn_zero]

/-- A list of `n + 1` uniform elements is one of `n` and one more, drawn after it. -/
theorem avgList_succ (n : ℕ) (g : List α → ℚ) :
    avgList (n + 1) g = avgList n fun l => avg fun x : α => g (l ++ [x]) := by
  unfold avgList
  rw [← avg_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (n + 1) => α)),
    avg_prod]
  refine congrArg avg (funext fun r => congrArg avg (funext fun x => ?_))
  rw [List.ofFn_succ']
  simp [Fin.snocEquiv]

variable [Nonempty α]

theorem avgList_mono (n : ℕ) : ∀ {g g' : List α → ℚ}, (∀ l, l.length = n → g l ≤ g' l) →
    avgList n g ≤ avgList n g' := by
  induction n with
  | zero =>
    intro g g' hg
    rw [avgList_zero, avgList_zero]
    exact hg [] rfl
  | succ n ih =>
    intro g g' hg
    rw [avgList_succ, avgList_succ]
    exact ih fun l hl => avg_mono fun x => hg (l ++ [x]) (by simp [hl])

theorem avgList_congr (n : ℕ) {g g' : List α → ℚ} (hg : ∀ l, l.length = n → g l = g' l) :
    avgList n g = avgList n g' :=
  le_antisymm (avgList_mono n fun l hl => (hg l hl).le) (avgList_mono n fun l hl => (hg l hl).ge)

theorem avgList_const (n : ℕ) (c : ℚ) : avgList n (fun _ : List α => c) = c :=
  avg_const c

/-- Elements drawn after others. -/
theorem avgList_add (n m : ℕ) : ∀ g : List α → ℚ,
    avgList (n + m) g = avgList n fun l => avgList m fun l' => g (l ++ l') := by
  induction m with
  | zero =>
    intro g
    rw [Nat.add_zero]
    refine avgList_congr n fun l _ => ?_
    rw [avgList_zero, List.append_nil]
  | succ m ih =>
    intro g
    rw [← Nat.add_assoc, avgList_succ, ih]
    refine avgList_congr n fun l _ => ?_
    rw [avgList_succ]
    simp only [List.append_assoc]

/-- Elements drawn and not read. -/
theorem avgList_take (m j : ℕ) (g : List α → ℚ) :
    avgList (m + j) (fun l => g (l.take m)) = avgList m g := by
  rw [avgList_add]
  refine avgList_congr _ fun l hl => ?_
  simp only [List.take_left' hl]
  exact avgList_const j _

theorem avgList_le_one (n : ℕ) {g : List α → ℚ} (hg : ∀ cs, g cs ≤ 1) : avgList n g ≤ 1 :=
  avg_le fun _ => hg _

/-- **Elements each of which has few bad values**, given those before it: if `A` holds of no
element yet, and of a list that it holds of one more, but for `b` of them, then the mean is at
most `n b / |α|` more than what `A` gives. -/
theorem avgList_le_seq [DecidableEq α] (A : List α → Prop) (b : ℕ) (n : ℕ) :
    ∀ {g : List α → ℚ} {κ : ℚ}, 0 ≤ κ →
    (∀ pre, pre.length < n → A pre → ∃ S : Finset α, S.card ≤ b ∧ ∀ c ∉ S, A (pre ++ [c])) →
    (∀ cs, g cs ≤ 1) → (∀ cs, cs.length = n → A cs → g cs ≤ κ) → A [] →
    avgList n g ≤ κ + (n * b : ℚ) / (Fintype.card α : ℚ) := by
  induction n with
  | zero =>
    intro g κ _ _ _ hg hA
    rw [avgList_zero, Nat.cast_zero, zero_mul, zero_div, add_zero]
    exact hg [] rfl hA
  | succ n ih =>
    intro g κ hκ hstep hg1 hg hA
    have hb : (0 : ℚ) ≤ (b : ℚ) / (Fintype.card α : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have := ih (g := fun cs => avg fun e : α => g (cs ++ [e]))
      (κ := κ + (b : ℚ) / (Fintype.card α : ℚ)) (by linarith)
      (fun pre hp => hstep pre (by omega)) (fun cs => avg_le fun e => hg1 _)
      (fun cs hl hcs => by
        obtain ⟨S, hS, hSA⟩ := hstep cs (by omega) hcs
        refine (avg_le_add_card (· ∈ S) hκ (fun e => hg1 _) fun e he =>
          hg _ (by simp [hl]) (hSA e he)).trans ?_
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact_mod_cast hS) hA
    rw [avgList_succ]
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end

/-! ## Extension elements -/

/-- An extension element is five field elements. -/
def efEquiv : (Fin 5 → F) ≃ EF where
  toFun r := ⟨r 0, r 1, r 2, r 3, r 4⟩
  invFun e := ![e.c0, e.c1, e.c2, e.c3, e.c4]
  left_inv r := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem embedEF_ofFn (r : Fin 5 → F) : embedEF (List.ofFn r) = [efEquiv r] := by
  simp [List.ofFn_succ, embedEF, efEquiv]
  rfl

theorem embedEF_append : ∀ (n : ℕ) (l l' : List F), l.length = 5 * n →
    embedEF (l ++ l') = embedEF l ++ embedEF l'
  | 0, l, l', hl => by
    obtain rfl := List.length_eq_zero_iff.mp (by simpa using hl)
    rfl
  | n + 1, a :: b :: c :: d :: e :: l, l', hl => by
    simp only [List.cons_append, embedEF]
    rw [embedEF_append n l l' (by simp at hl; omega)]
  | n + 1, [], _, hl => by simp at hl
  | n + 1, [_], _, hl => by simp at hl; omega
  | n + 1, [_, _], _, hl => by simp at hl; omega
  | n + 1, [_, _, _], _, hl => by simp at hl; omega
  | n + 1, [_, _, _, _], _, hl => by simp at hl; omega

/-- **`5 n` uniform field elements are `n` uniform extension elements.** -/
theorem avgList_embedEF (n : ℕ) : ∀ g : List EF → ℚ,
    avgList (5 * n) (fun l => g (embedEF l)) = avgList n g := by
  induction n with
  | zero =>
    intro g
    rw [Nat.mul_zero, avgList_zero, avgList_zero]
    rfl
  | succ n ih =>
    intro g
    rw [Nat.mul_succ, avgList_add, avgList_succ, ← ih]
    refine avgList_congr _ fun l hl => ?_
    show avg (fun r : Fin 5 → F => g (embedEF (l ++ List.ofFn r))) = _
    exact (congrArg avg (funext fun r => by rw [embedEF_append n l _ hl, embedEF_ofFn])).trans
      (avg_equiv efEquiv fun e => g (embedEF l ++ [e]))

/-! ## The verifier's challenges -/

/-- **Rates are uniform**: what the rest escapes with after `k + 1` rates is at most its mean
over their elements. -/
theorem Eavg_sampleRatesP_le : ∀ (k : ℕ) (g : List F → ℚ) {K : List F → List Ev → View → ℚ}
    (h : List Ev), (∀ flat h' v', h <+: h' → flat.length = 8 * (k + 1) → K flat h' v' ≤ g flat) →
    Eavg ε (sampleRatesP (k + 1)) K h ≤ avgList (8 * (k + 1)) g
  | 0, g, K, h, hK => by
    show _ ≤ avg fun r : Fin 8 → F => g (List.ofFn r)
    refine avg_mono fun r => ?_
    rw [show sampleRatesP (0 + 1) = sampleRateP from rfl, E_sampleRateP]
    simp only [View.permuted, ite_true]
    exact hK _ _ _ (prefix_look _ _) (by simp)
  | k + 1, g, K, h, hK => by
    have heq : sampleRatesP (k + 1 + 1) = sampleRatesP (k + 1) >>= fun first =>
        duplexP >>= fun _ => sampleRateP >>= fun last => pure (first ++ last) := rfl
    rw [show 8 * (k + 1 + 1) = 8 * (k + 1) + 8 by ring, avgList_add]
    unfold Eavg
    simp only [heq, E_seq]
    refine Eavg_sampleRatesP_le k _ h fun flat h' v' hp hl => ?_
    rw [E_duplexP]
    show _ ≤ avg fun r : Fin 8 → F => g (flat ++ List.ofFn r)
    refine avg_mono fun r => ?_
    rw [E_sampleRateP]
    simp only [View.permuted, ite_true, E_pure]
    exact hK _ _ _ (hp.trans (prefix_look _ _)) (by simp [hl]; omega)

/-- **The verifier's challenges are uniform**: what the rest escapes with after `n` extension
challenges is at most its mean over the lists of `n` extension elements. -/
theorem Eavg_sampleEFsP_le {n : ℕ} (hn : 0 < n) (g : List EF → ℚ)
    {K : List EF → List Ev → View → ℚ} (h : List Ev)
    (hK : ∀ cs h' v', h <+: h' → cs.length = n → K cs h' v' ≤ g cs) :
    Eavg ε (sampleEFsP n) K h ≤ avgList n g := by
  obtain ⟨k, hk⟩ : ∃ k, (5 * n + rate - 1) / rate = k + 1 :=
    ⟨(5 * n + rate - 1) / rate - 1, by simp only [rate]; omega⟩
  have hle : 5 * n ≤ 8 * (k + 1) := by simp only [rate] at hk; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [← avgList_embedEF, ← avgList_take (5 * n) j, ← hj]
  unfold Eavg sampleEFsP
  simp only [hk, E_seq, E_pure]
  exact Eavg_sampleRatesP_le k _ h fun flat h' v' hp hl =>
    hK _ _ _ hp (by rw [length_embedEF, List.length_take, hl]; omega)

/-- **Challenges each of which has few bad values**: the group escapes with at most
`n b / |EF|` more than its rest does on challenges none of which is bad. -/
theorem Eavg_sampleEFsP_seq {n : ℕ} (hn : 0 < n) (A : List EF → Prop) (b : ℕ) {κ : ℚ}
    (hκ : 0 ≤ κ) {K : List EF → List Ev → View → ℚ} (h : List Ev)
    (hstep : ∀ pre, pre.length < n → A pre →
      ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, A (pre ++ [c]))
    (hA : A []) (hK1 : ∀ a h v, K a h v ≤ 1)
    (hK : ∀ cs h' v', h <+: h' → cs.length = n → A cs → K cs h' v' ≤ κ) :
    Eavg ε (sampleEFsP n) K h ≤ κ + (n * b : ℚ) / (Fintype.card EF : ℚ) := by
  by_cases hκ1 : κ ≤ 1
  · classical
    refine (Eavg_sampleEFsP_le hn (fun cs => if A cs then κ else 1) h
      fun cs h' v' hp hl => ?_).trans
      (avgList_le_seq A b n hκ hstep (fun cs => by split <;> simp [hκ1])
        (fun cs _ hcs => by simp [hcs]) hA)
    split
    · next hcs => exact hK cs h' v' hp hl hcs
    · exact hK1 _ _ _
  · have h1 : Eavg ε (sampleEFsP n) K h ≤ 1 := avg_le fun r => E_le_one _ hK1 _ _
    have hb : (0 : ℚ) ≤ (n * b : ℚ) / (Fintype.card EF : ℚ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith

end ZkLeanVM.Fs
