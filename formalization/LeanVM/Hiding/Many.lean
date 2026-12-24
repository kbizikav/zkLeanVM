module

public import LeanVM.Hiding.Leaf
public import LeanVM.Fs.Cost

@[expose] public section

/-!
# Many salted digests

A game given the digests of several salted inputs returns as one given the rates of as many
uniform states (`ex_many`): the inputs are replaced one at a time, first to last, each step
bounded by `ex_salted` with the later inputs' sponges counted in the game's calls.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVM.Fs

variable {α Θ : Type}

/-- A salted input: its salt drawn by `T`, then absorbed as `c θ`, then the chunks `rest θ`. -/
structure Salted (Θ : Type) where
  T : Coins Θ
  c : Θ → Half
  rest : Θ → List Half

/-- The salts of the inputs, drawn one after another. -/
def saltsC : List (Salted Θ) → Coins (List Θ)
  | [] => pure []
  | l :: ls => l.T >>= fun θ => saltsC ls >>= fun θs => pure (θ :: θs)

/-- The rates of `n` uniform states. -/
noncomputable def ratesC : ℕ → Coins (List Half)
  | 0 => pure []
  | n + 1 => anyState >>= fun v => ratesC n >>= fun ds => pure ((splitEquiv v).2 :: ds)

/-- The sponges of the inputs from `s₀` with the salts `θs`, then `K` on their digests. -/
def spongesThen (s₀ : PoseidonState) (K : List Half → Comp α) :
    List (Salted Θ) → List Θ → Comp α
  | l :: ls, θ :: θs => absorb s₀ (l.c θ :: l.rest θ) >>= fun y =>
      spongesThen s₀ (fun ds => K ((splitEquiv y).2 :: ds)) ls θs
  | _, _ => K []

/-- The bound of one salted input (`ex_salted`). -/
noncomputable def saltedBound (E : Edges) (ε : ℚ) (m Q N : ℕ) : ℚ :=
  ind (¬ Inj E) + 2 * (E.length * ε + 2 * E.length / stateCount + m * (E.length + m) * κ)
    + Q * (ε + (m + 1) / (P : ℚ) ^ 8 + m / stateCount)
    + Q * ((m + 1) / ((stateCount : ℚ) - N))

theorem saltedBound_mono (E : Edges) {ε : ℚ} (hε : 0 ≤ ε) (m : ℕ) {Q Q' N : ℕ} (hQ : Q ≤ Q')
    (hN : N < stateCount) : saltedBound E ε m Q N ≤ saltedBound E ε m Q' N := by
  unfold saltedBound
  have hQ' : (Q : ℚ) ≤ Q' := by exact_mod_cast hQ
  have hN' : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast hN
    linarith
  have h1 : 0 ≤ ε + (m + 1) / (P : ℚ) ^ 8 + m / stateCount := by positivity
  have h2 : (0 : ℚ) ≤ (m + 1) / ((stateCount : ℚ) - N) := div_nonneg (by positivity) hN'.le
  nlinarith

theorem saltedBound_nonneg (E : Edges) {ε : ℚ} (hε : 0 ≤ ε) (m Q : ℕ) {N : ℕ}
    (hN : N < stateCount) : 0 ≤ saltedBound E ε m Q N := by
  refine le_trans ?_ (saltedBound_mono E hε m (Nat.zero_le Q) hN)
  unfold saltedBound
  have := ind_nonneg (¬ Inj E)
  have := κ_nonneg
  simp only [Nat.cast_zero, zero_mul, add_zero]
  positivity

theorem qc_absorb (s : PoseidonState) (cs : List Half) :
    (absorb s cs).QueryCostAtMost permutationCallCost cs.length := by
  induction cs generalizing s with
  | nil => trivial
  | cons c cs ih =>
    exact ⟨by show 1 ≤ cs.length + 1; omega, fun y => qc_mono (by show cs.length ≤ cs.length + 1 - 1; omega) (ih y)⟩

theorem qc_spongesThen (s₀ : PoseidonState) {m Q : ℕ} : ∀ (ls : List (Salted Θ)) (θs : List Θ)
    (K : List Half → Comp α), (∀ l ∈ ls, ∀ θ, (l.rest θ).length = m) →
    (∀ ds, (K ds).QueryCostAtMost permutationCallCost Q) →
    (spongesThen s₀ K ls θs).QueryCostAtMost permutationCallCost (ls.length * (m + 1) + Q)
  | [], _, K, _, hK => by simpa [spongesThen] using hK []
  | _ :: _, [], K, _, hK => by
      simp only [spongesThen]
      exact qc_mono (by omega) (hK [])
  | l :: ls, θ :: θs, K, hm, hK => by
      simp only [spongesThen]
      have h1 := qc_absorb s₀ (l.c θ :: l.rest θ)
      rw [List.length_cons, hm l (List.mem_cons_self ..) θ] at h1
      have h2 := fun y : PoseidonState => qc_spongesThen s₀ ls θs
        (fun ds => K ((splitEquiv y).2 :: ds))
        (fun l' hl' => hm l' (List.mem_cons_of_mem _ hl')) (fun ds => hK _)
      refine qc_mono ?_ (qc_bind _ _ h1 h2)
      rw [List.length_cons]
      ring_nf
      omega

/-- **A game given the digests of salted inputs returns as one given uniform rates.** Every
input is absorbed from `s₀`, its salt's first chunk being any given state with probability at
most `ε`, then `m` chunks more. `K` makes at most `Q` calls, from the edges `E`. -/
theorem ex_many (s₀ : PoseidonState) (E : Edges) {m Q N : ℕ} {ε : ℚ} (hε : 0 ≤ ε)
    {f : α → ℚ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    ∀ (ls : List (Salted Θ)) (K : List Half → Comp α),
    (∀ l ∈ ls, ∀ θ, (l.rest θ).length = m) →
    (∀ l ∈ ls, ∀ z, Ex l.T (fun θ => ind (z = stepInput s₀ (l.c θ))) ≤ ε) →
    (∀ ds, (K ds).QueryCostAtMost permutationCallCost Q) →
    E.length + ls.length * (m + 1) + Q ≤ N → N + (m + 1) < stateCount →
    |Ex (saltsC ls) (fun θs => Ex (((spongesThen s₀ K ls θs).interp lazyPermutation).run E)
        (fun p => f p.1))
      - Ex (ratesC ls.length) (fun ds => Ex (((K ds).interp lazyPermutation).run E)
        (fun p => f p.1))|
      ≤ ls.length * saltedBound E ε m (ls.length * (m + 1) + Q) N
  | [], K, _, _, _, _, _ => by
    simp only [saltsC, ratesC, ex_pure', spongesThen, sub_self, abs_zero, List.length_nil,
      Nat.cast_zero, zero_mul, le_refl]
  | l :: ls, K, hm, hsalt, hK, hE, hN => by
    have hNs : N < stateCount := by omega
    -- the game after the first digest
    set K' : List Θ → Half → Comp α := fun θs d => spongesThen s₀ (fun ds => K (d :: ds)) ls θs
    have hK' : ∀ θs d, (K' θs d).QueryCostAtMost permutationCallCost (ls.length * (m + 1) + Q) :=
      fun θs d => qc_spongesThen s₀ ls θs _ (fun l' hl' => hm l' (List.mem_cons_of_mem _ hl'))
        (fun ds => hK _)
    have hreal : Ex (saltsC (l :: ls)) (fun θs =>
        Ex (((spongesThen s₀ K (l :: ls) θs).interp lazyPermutation).run E) (fun p => f p.1))
        = Ex (saltsC ls) fun θs => Ex l.T fun θ =>
          Ex (((absorb s₀ (l.c θ :: l.rest θ) >>= fun y => K' θs (splitEquiv y).2).interp
            lazyPermutation).run E) (fun p => f p.1) := by
      simp only [saltsC, ex_bind, ex_pure']
      rw [ex_comm]
      rfl
    set mid := Ex (saltsC ls) fun θs => Ex anyState fun v =>
      Ex (((K' θs (splitEquiv v).2).interp lazyPermutation).run E) (fun p => f p.1) with hmid
    have hstep : |Ex (saltsC ls) (fun θs => Ex l.T fun θ =>
        Ex (((absorb s₀ (l.c θ :: l.rest θ) >>= fun y => K' θs (splitEquiv y).2).interp
          lazyPermutation).run E) (fun p => f p.1)) - mid|
        ≤ saltedBound E ε m (ls.length * (m + 1) + Q) N := by
      rw [hmid]
      refine (abs_ex_sub_le _ (b := fun _ => saltedBound E ε m (ls.length * (m + 1) + Q) N)
        fun θs => ?_).trans (by rw [ex_const])
      exact ex_salted l.T s₀ l.c l.rest (hm l (List.mem_cons_self ..))
        (hsalt l (List.mem_cons_self ..)) (K' θs) hf (hK' θs) E (by
          rw [List.length_cons] at hE; ring_nf at hE ⊢; omega) hN
    have hmid' : mid = Ex anyState fun v => Ex (saltsC ls) fun θs =>
        Ex (((spongesThen s₀ (fun ds => K ((splitEquiv v).2 :: ds)) ls θs).interp
          lazyPermutation).run E) (fun p => f p.1) := by
      rw [hmid, ex_comm]
    have hideal : Ex (ratesC (l :: ls).length) (fun ds =>
        Ex (((K ds).interp lazyPermutation).run E) (fun p => f p.1))
        = Ex anyState fun v => Ex (ratesC ls.length) fun ds =>
          Ex (((K ((splitEquiv v).2 :: ds)).interp lazyPermutation).run E) (fun p => f p.1) := by
      simp only [List.length_cons, ratesC, ex_bind, ex_pure']
    have hrest : |mid - Ex (ratesC (l :: ls).length) (fun ds =>
        Ex (((K ds).interp lazyPermutation).run E) (fun p => f p.1))|
        ≤ ls.length * saltedBound E ε m (ls.length * (m + 1) + Q) N := by
      rw [hmid', hideal]
      refine (abs_ex_sub_le _
        (b := fun _ => ls.length * saltedBound E ε m (ls.length * (m + 1) + Q) N)
        fun v => ?_).trans (by rw [ex_const])
      exact ex_many s₀ E hε hf ls _ (fun l' hl' => hm l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => hsalt l' (List.mem_cons_of_mem _ hl')) (fun ds => hK _)
        (by rw [List.length_cons] at hE; ring_nf at hE ⊢; omega) hN
    have hmono := saltedBound_mono E hε m (Q := ls.length * (m + 1) + Q)
      (Q' := (l :: ls).length * (m + 1) + Q) (by rw [List.length_cons]; ring_nf; omega) hNs
    have hnn := saltedBound_nonneg E hε m (ls.length * (m + 1) + Q) hNs
    rw [hreal]
    calc _ ≤ _ := abs_sub_le _ mid _
      _ ≤ saltedBound E ε m (ls.length * (m + 1) + Q) N
          + ls.length * saltedBound E ε m (ls.length * (m + 1) + Q) N := add_le_add hstep hrest
      _ ≤ _ := by
        rw [List.length_cons] at hmono ⊢
        push_cast
        have : (0 : ℚ) ≤ ls.length := Nat.cast_nonneg _
        nlinarith

end LeanVM.Hiding
