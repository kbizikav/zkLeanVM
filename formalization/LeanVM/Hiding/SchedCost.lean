module

public import LeanVM.Hiding.Sched

@[expose] public section

/-!
# What a prover on a schedule costs

Along every path, the prover's own calls (hashing its trees) and the sponge's steps, the two
counts `fiat_shamir_zk` takes.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

variable {α β : Type}

section
variable {Q : Type} {Ans : Q → Type} (cost : Q → ℕ)

theorem fqc_mono {x : Free Q Ans α} : ∀ {n n' : ℕ}, n ≤ n' →
    x.QueryCostAtMost cost n → x.QueryCostAtMost cost n' := by
  induction x with
  | pure a => intro _ _ _ _; trivial
  | query q k ih =>
    intro n n' hn h
    exact ⟨le_trans h.1 hn, fun r => ih r (by omega) (h.2 r)⟩

theorem fqc_bind (x : Free Q Ans α) (f : α → Free Q Ans β) : ∀ {n₁ n₂ : ℕ},
    x.QueryCostAtMost cost n₁ → (∀ a, (f a).QueryCostAtMost cost n₂) →
    (x >>= f).QueryCostAtMost cost (n₁ + n₂) := by
  show ∀ {n₁ n₂ : ℕ}, _ → _ → (Free.bind x f).QueryCostAtMost cost (n₁ + n₂)
  induction x with
  | pure a =>
    intro n₁ n₂ _ h
    exact fqc_mono cost (by omega) (h a)
  | query q k ih =>
    intro n₁ n₂ h hf
    have h1 := h.1
    exact ⟨by omega, fun r => fqc_mono cost (by omega) (ih r (h.2 r) hf)⟩
end

/-- A part of a script costs at most `n`, from any rate. -/
def PC (cost : Cmd → ℕ) (p : Pr α) (n : ℕ) : Prop := ∀ r, (p.run r).QueryCostAtMost cost n

variable {cost : Cmd → ℕ}

theorem pc_mono {p : Pr α} {n n' : ℕ} (hn : n ≤ n') (h : PC cost p n) : PC cost p n' :=
  fun r => fqc_mono cost hn (h r)

theorem pc_bind {p : Pr α} {f : α → Pr β} {n₁ n₂ : ℕ} (h : PC cost p n₁)
    (hf : ∀ a, PC cost (f a) n₂) : PC cost (p >>= f) (n₁ + n₂) :=
  fun r => fqc_bind cost (p.run r) (fun x => (f x.1).run x.2) (h r) fun x => hf x.1 x.2

theorem pc_pure (a : α) : PC cost (pure a : Pr α) 0 := fun _ => trivial

theorem pc_get : PC cost (get : Pr Half) 0 := fun _ => trivial

theorem pc_cmdT (c : Cmd) : PC cost (cmdT c) (cost c) :=
  fun _ => ⟨le_refl _, fun _ => trivial⟩

theorem pc_absorbT (c : List F) : PC cost (absorbT c) (cost (.send (toHalf (pad8 c)))) := by
  have hs : ∀ y : Half, PC cost (set y : Pr PUnit) 0 := fun _ _ => trivial
  have := pc_bind (cost := cost) (f := fun y => (set y : Pr PUnit)) (pc_cmdT (.send (toHalf (pad8 c)))) hs
  rw [Nat.add_zero] at this
  exact this

theorem pc_readT_sponge : ∀ cs : List (List F), PC spongeCost (cs.forM absorbT) cs.length
  | [] => pc_pure _
  | c :: cs => by
    show PC _ (absorbT c >>= fun _ => cs.forM absorbT) _
    exact pc_mono (by simp [spongeCost]; omega) (pc_bind (pc_absorbT c) fun _ => pc_readT_sponge cs)

theorem pc_readT_call : ∀ cs : List (List F), PC callCost (cs.forM absorbT) 0
  | [] => pc_pure _
  | c :: cs => by
    show PC _ (absorbT c >>= fun _ => cs.forM absorbT) _
    exact pc_bind (pc_absorbT c) fun _ => pc_readT_call cs

theorem fqc_liftTalk : ∀ (c : Comp α) {n : ℕ}, c.QueryCostAtMost permutationCallCost n →
    (liftTalk c).QueryCostAtMost callCost n
  | .pure _, _, _ => trivial
  | .query _ k, _, h => ⟨h.1, fun x => fqc_liftTalk (k x) (h.2 x)⟩

theorem fqc_liftTalk_sponge : ∀ (c : Comp α), (liftTalk c).QueryCostAtMost spongeCost 0
  | .pure _ => trivial
  | .query _ k => ⟨le_refl 0, fun x => fqc_liftTalk_sponge (k x)⟩

theorem pc_liftT {c : Comp α} {n : ℕ} (h : c.QueryCostAtMost permutationCallCost n) :
    PC callCost (liftT c) n :=
  fun _ => fqc_bind callCost _ _ (n₂ := 0) (fqc_liftTalk c h) fun _ => trivial

theorem pc_liftT_sponge (c : Comp α) : PC spongeCost (liftT c) 0 :=
  fun _ => fqc_bind spongeCost _ _ (n₂ := 0) (fqc_liftTalk_sponge c) fun _ => trivial

theorem qc_spongeC : ∀ (cs : List (List F)) (start : List F),
    (spongeC start cs).QueryCostAtMost permutationCallCost cs.length := by
  intro cs
  induction cs with
  | nil => intro _; trivial
  | cons c cs ih =>
    intro start
    have := qc_bind _ _ (qc_oracle (start.take capacity ++ c)) fun full => ih full
    simpa [spongeC, List.foldlM_cons, add_comm] using this

/-- Each leaf of `n + 1` chunks costs `n + 1` calls, whatever its salt, once the salt has its
length. -/
theorem qc_leavesThen {k n Q : ℕ} (K : List (List F) → Comp α)
    (hK : ∀ ds, (K ds).QueryCostAtMost permutationCallCost Q) :
    ∀ rows σs : List (List F), (∀ r ∈ rows, r.length + k = 8 * (n + 1)) → (∀ σ ∈ σs, σ.length = k) →
    (leavesThen K rows σs).QueryCostAtMost permutationCallCost (rows.length * (n + 1) + Q)
  | [], _, _, _ => by simpa [leavesThen] using hK []
  | _ :: _, [], _, _ => qc_mono (by omega) (hK [])
  | r :: rs, σ :: σs, hr, hσ => by
    have hl : (r ++ σ).length = 8 * (n + 1) := by
      rw [List.length_append, hσ σ (List.mem_cons_self ..)]
      exact hr r (List.mem_cons_self ..)
    have h1 : (leafHash (r ++ σ)).QueryCostAtMost permutationCallCost (n + 1) := by
      have := qc_spongeC (chunks8 (r ++ σ)).reverse (startList (r ++ σ).length)
      rwa [List.length_reverse, (chunks8_length (n + 1) _ hl).2] at this
    have := qc_bind _ _ h1 fun d => qc_leavesThen (fun ds => K (d :: ds)) (fun ds => hK _) rs σs
      (fun r' h' => hr r' (List.mem_cons_of_mem _ h')) (fun σ' h' => hσ σ' (List.mem_cons_of_mem _ h'))
    refine qc_mono (le_of_eq ?_) this
    simp only [List.length_cons]
    ring

theorem fitted_length (k : ℕ) (σss : List (List (List F))) : ∀ σ ∈ fitted k σss, σ.length = k := by
  intro σ h
  obtain ⟨σ', -, rfl⟩ := List.mem_map.mp h
  exact fitSalt_length k σ'

/-- The prover's calls of one move. -/
def callsOf : Move → ℕ
  | .commit rows _ n height => rows.length * (n + 1) + 2 ^ height
  | _ => 0

theorem pc_stepM_sponge (x : Move) (s : Store) : PC spongeCost (stepM x s) x.cost := by
  cases x with
  | send m =>
    exact pc_mono (by simp [Move.cost]) (pc_bind (pc_readT_sponge (chunks8 m)) fun _ => pc_pure s)
  | dup => exact pc_mono (by simp [Move.cost, spongeCost]) (pc_bind (pc_absorbT _) fun _ => pc_pure s)
  | grind bits =>
    show PC spongeCost (grindT bits >>= fun _ => pure s) _
    unfold grindT Move.cost
    by_cases hb : bits = 0
    · simp only [hb, ↓reduceIte, pure_bind]
      exact pc_pure s
    · simp only [hb, ↓reduceIte, bind_assoc]
      exact pc_mono (by simp [spongeCost])
        (pc_bind (pc_cmdT _) fun _ => pc_bind (pc_absorbT _) fun _ => pc_pure s)
  | commit rows k n height =>
    obtain ⟨σss, ts⟩ := s
    exact pc_mono (by simp [Move.cost])
      (pc_bind (pc_liftT_sponge _) fun _ => pc_bind (pc_absorbT _) fun _ => pc_pure _)
  | reveal i j => exact pc_mono (by simp [Move.cost, spongeCost]) (pc_bind (pc_cmdT _) fun _ => pc_pure s)

theorem pc_stepM_call {M : ℕ} (x : Move) (s : Store) (hx : Fits M [x]) :
    PC callCost (stepM x s) (callsOf x) := by
  cases x with
  | send m => exact pc_bind (pc_readT_call (chunks8 m)) fun _ => pc_pure s
  | dup => exact pc_mono (by simp [callCost]) (pc_bind (pc_absorbT _) fun _ => pc_pure s)
  | grind bits =>
    show PC callCost (grindT bits >>= fun _ => pure s) _
    unfold grindT
    by_cases hb : bits = 0
    · simp only [hb, ↓reduceIte, pure_bind]
      exact pc_pure s
    · simp only [hb, ↓reduceIte, bind_assoc]
      exact pc_mono (by simp [callCost])
        (pc_bind (pc_cmdT _) fun _ => pc_bind (pc_absorbT _) fun _ => pc_pure s)
  | commit rows k n height =>
    obtain ⟨σss, ts⟩ := s
    have hq := qc_leavesThen (levelsC height) (qc_levelsC height) rows (fitted k σss) hx.1.2.2
      (fitted_length k σss)
    exact pc_mono (by simp [callsOf])
      (pc_bind (pc_liftT hq) fun _ => pc_bind (pc_absorbT _) fun _ => pc_pure _)
  | reveal i j => exact pc_mono (by simp [callCost]) (pc_bind (pc_cmdT _) fun _ => pc_pure s)

variable (A : List Half → ℕ → Option Move)

/-- **The sponge's steps of a prover on a schedule** are at most the schedule's. -/
theorem pc_sched_sponge : ∀ (pat : List Slot) (Rs : List Half) (i : ℕ) (s : Store),
    Costs A pat Rs i → PC spongeCost (exec s (sched A pat Rs i)) (costS pat)
  | [], _, _, _, _ => fun _ => trivial
  | .draw :: pat, Rs, i, s, hc => by
    have := pc_bind (cost := spongeCost) pc_get fun r => pc_sched_sponge pat (Rs ++ [r]) i s (hc r)
    show PC _ (get >>= fun r => exec s (sched A pat (Rs ++ [r]) i)) _
    simpa [costS, Slot.cost] using this
  | .act c :: pat, Rs, i, s, hc => by
    simp only [sched]
    cases hA : A Rs i with
    | none => exact fun _ => trivial
    | some x =>
      have := pc_bind (pc_stepM_sponge x s) fun s' => pc_sched_sponge pat Rs (i + 1) s' hc.2
      rw [hc.1 x hA] at this
      show PC _ (stepM x s >>= fun s' => exec s' (sched A pat Rs (i + 1))) _
      simpa [costS, Slot.cost] using this

theorem costL_cons (x : Move) (ms : List Move) : costL (x :: ms) = callsOf x + costL ms := by
  cases x <;> simp [costL, callsOf]

theorem fits_cons {M : ℕ} {x : Move} {ms : List Move} (h : Fits M (x :: ms)) :
    Fits M [x] ∧ Fits M ms := by
  cases x <;> simp_all [Fits]

/-- **The prover's own calls on a schedule** are at most those of its moves on every draw. -/
theorem pc_sched_call {M : ℕ} : ∀ (pat : List Slot) (Rs : List Half) (i : ℕ) (s : Store) (Q : ℕ),
    (∀ R, Fits M (schedD A pat Rs R i) ∧ costL (schedD A pat Rs R i) ≤ Q) →
    PC callCost (exec s (sched A pat Rs i)) Q
  | [], _, _, _, _, _ => fun _ => trivial
  | .draw :: pat, Rs, i, s, Q, h => by
    have := pc_bind (cost := callCost) pc_get fun r => pc_sched_call pat (Rs ++ [r]) i s Q
      fun R => by simpa [schedD] using h (r :: R)
    show PC _ (get >>= fun r => exec s (sched A pat (Rs ++ [r]) i)) _
    simpa using this
  | .act c :: pat, Rs, i, s, Q, h => by
    simp only [sched]
    cases hA : A Rs i with
    | none => exact fun _ => trivial
    | some x =>
      have hx : ∀ R, Fits M (x :: schedD A pat Rs R (i + 1)) ∧
          callsOf x + costL (schedD A pat Rs R (i + 1)) ≤ Q := fun R => by
        have := h R
        simp only [schedD, hA, costL_cons] at this
        exact this
      have hfx := (fits_cons (hx []).1).1
      show PC _ (stepM x s >>= fun s' => exec s' (sched A pat Rs (i + 1))) _
      refine pc_mono ?_ (pc_bind (pc_stepM_call x s hfx) fun s' =>
        pc_sched_call pat Rs (i + 1) s' (Q - callsOf x) fun R =>
          ⟨(fits_cons (hx R).1).2, by have := (hx R).2; omega⟩)
      have := (hx []).2
      omega

end LeanVM.Hiding
