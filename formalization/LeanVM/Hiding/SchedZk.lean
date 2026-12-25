module

public import LeanVM.Hiding.SchedCost

@[expose] public section

/-!
# Zero knowledge of a prover on a schedule

The prover's moves, on given challenges, are a view's moves but for rows no move opens
(`Agree`). If the view is simulated on every choice of challenges, within an error whose
average over uniform states is small, the proof is simulated: Fiat–Shamir
(`fiat_shamir_zk`), with uniform digests at unopened leaves (`ex_unopened`).
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

variable {β : Type}

/-- The number of trees in a line of moves. -/
def commitsOf : List Move → ℕ
  | [] => 0
  | .commit .. :: ms => commitsOf ms + 1
  | _ :: ms => commitsOf ms

theorem may_allSalts_length : ∀ (ms : List Move) (a : List (List (List F))),
    May (allSalts ms) a → a.length = commitsOf ms
  | [], a, h => by rw [allSalts, may_pure] at h; rw [h]; rfl
  | .commit rows k n height :: ms, a, h => by
    obtain ⟨σs, a', rfl, -, h'⟩ := may_allSalts_commit h
    simp [commitsOf, may_allSalts_length ms a' h']
  | .send _ :: ms, a, h => may_allSalts_length ms a h
  | .dup :: ms, a, h => may_allSalts_length ms a h
  | .grind _ :: ms, a, h => may_allSalts_length ms a h
  | .reveal _ _ :: ms, a, h => may_allSalts_length ms a h

/-- Salts past the line's trees are not used. -/
theorem execL_salts : ∀ (ms : List Move) (a b : List (List (List F))) (ts : List Tree),
    a.length = commitsOf ms → execL (a ++ b, ts) ms = execL (a, ts) ms
  | [], _, _, _, _ => rfl
  | .commit rows k n height :: ms, a, b, ts, h => by
    obtain ⟨σs, a', rfl⟩ := List.exists_cons_of_length_pos (show 0 < a.length by
      simp [commitsOf] at h; omega)
    show stepM _ _ >>= (fun s' => execL s' ms) = stepM _ _ >>= (fun s' => execL s' ms)
    simp only [stepM, fitted, List.cons_append, List.headD_cons, List.tail_cons, bind_assoc,
      pure_bind]
    congr 1
    funext levels
    congr 1
    funext _
    exact execL_salts ms a' b _ (by simpa [commitsOf] using h)
  | .send m :: ms, a, b, ts, h => by
    show stepM _ _ >>= (fun s' => execL s' ms) = stepM _ _ >>= (fun s' => execL s' ms)
    simp only [stepM_moveP (x := .send m) id, bind_assoc, pure_bind]
    congr 1
    funext _
    exact execL_salts ms a b ts h
  | .dup :: ms, a, b, ts, h => by
    show stepM _ _ >>= (fun s' => execL s' ms) = stepM _ _ >>= (fun s' => execL s' ms)
    simp only [stepM_moveP (x := .dup) id, bind_assoc, pure_bind]
    congr 1
    funext _
    exact execL_salts ms a b ts h
  | .grind g :: ms, a, b, ts, h => by
    show stepM _ _ >>= (fun s' => execL s' ms) = stepM _ _ >>= (fun s' => execL s' ms)
    simp only [stepM_moveP (x := .grind g) id, bind_assoc, pure_bind]
    congr 1
    funext _
    exact execL_salts ms a b ts h
  | .reveal i j :: ms, a, b, ts, h => by
    show stepM _ _ >>= (fun s' => execL s' ms) = stepM _ _ >>= (fun s' => execL s' ms)
    simp only [stepM_moveP (x := .reveal i j) id, bind_assoc, pure_bind]
    congr 1
    funext _
    exact execL_salts ms a b ts h

theorem execH_salts : ∀ (ms : List Move) (a b : List (List (List F))) (ts : List Tree),
    a.length = commitsOf ms → execH (a ++ b, ts) ms = execH (a, ts) ms
  | [], _, _, _, _ => rfl
  | .commit rows k n height :: ms, a, b, ts, h => by
    obtain ⟨σs, a', rfl⟩ := List.exists_cons_of_length_pos (show 0 < a.length by
      simp [commitsOf] at h; omega)
    show stepH ms _ _ >>= (fun s' => execH s' ms) = stepH ms _ _ >>= (fun s' => execH s' ms)
    simp only [stepH, List.cons_append, List.headD_cons, List.tail_cons, bind_assoc, pure_bind]
    congr 1
    funext p
    congr 1
    funext _
    exact execH_salts ms a' b _ (by simpa [commitsOf] using h)
  | .send m :: ms, a, b, ts, h => by
    show stepH ms _ _ >>= (fun s' => execH s' ms) = stepH ms _ _ >>= (fun s' => execH s' ms)
    simp only [stepH_stepM (x := .send m) id, stepM_moveP (x := .send m) id, bind_assoc, pure_bind]
    congr 1
    funext _
    exact execH_salts ms a b ts h
  | .dup :: ms, a, b, ts, h => by
    show stepH ms _ _ >>= (fun s' => execH s' ms) = stepH ms _ _ >>= (fun s' => execH s' ms)
    simp only [stepH_stepM (x := .dup) id, stepM_moveP (x := .dup) id, bind_assoc, pure_bind]
    congr 1
    funext _
    exact execH_salts ms a b ts h
  | .grind g :: ms, a, b, ts, h => by
    show stepH ms _ _ >>= (fun s' => execH s' ms) = stepH ms _ _ >>= (fun s' => execH s' ms)
    simp only [stepH_stepM (x := .grind g) id, stepM_moveP (x := .grind g) id, bind_assoc,
      pure_bind]
    congr 1
    funext _
    exact execH_salts ms a b ts h
  | .reveal i j :: ms, a, b, ts, h => by
    show stepH ms _ _ >>= (fun s' => execH s' ms) = stepH ms _ _ >>= (fun s' => execH s' ms)
    simp only [stepH_stepM (x := .reveal i j) id, stepM_moveP (x := .reveal i j) id, bind_assoc,
      pure_bind]
    congr 1
    funext _
    exact execH_salts ms a b ts h

/-- Salts drawn for more trees than a line has, the line's first. -/
theorem ex_salts_prefix {γ : Type} (S T : Coins (List (List (List F)))) (ms : List Move)
    (hS : S = allSalts ms >>= fun a => T >>= fun b => pure (a ++ b))
    (G : List (List (List F)) → γ) (g : γ → ℚ)
    (hG : ∀ a b, May (allSalts ms) a → G (a ++ b) = G a) :
    Ex S (fun σ => g (G σ)) = Ex (allSalts ms) (fun a => g (G a)) := by
  rw [hS, ex_bind]
  refine ex_congr_may _ fun a ha => ?_
  simp only [ex_bind, ex_pure', hG a _ ha, ex_const]

theorem abs_ex_sub_le_may' {γ : Type} (c : Coins γ) {f g b : γ → ℚ}
    (h : ∀ a, May c a → |f a - g a| ≤ b a) : |Ex c f - Ex c g| ≤ Ex c b := by
  rw [← ex_sub, abs_le]
  have hneg : Ex c (fun a => 0 - b a) = 0 - Ex c b := by rw [ex_sub, ex_const]
  constructor
  · have := ex_mono_may c (f := fun a => 0 - b a) (g := fun a => f a - g a) fun a ha => by
      have := (abs_le.mp (h a ha)).1
      linarith
    linarith
  · exact ex_mono_may c fun a ha => (abs_le.mp (h a ha)).2

section
variable {Ω Ωs Vw : Type} (W : Coins Ω) (Ws : Coins Ωs) (S : Coins (List (List (List F))))
  (pat : List Slot) (r₀ : Half) (pr : Ω → Tr)
  (view : Ω → List Half → Vw) (simView : Ωs → List Half → Vw)
  (wire : List Half → Vw → List Move)

/-- The prover with the coins `ω` and the salts `σss`. -/
def schedTalk (ω : Ω) (σss : List (List (List F))) : Talk (Unit × Half) :=
  (exec (σss, []) (pr ω)).run r₀

/-- The simulator on rates: uniform states, the simulated view on their challenges, its moves
with every unopened digest uniform. -/
noncomputable def schedSim (L : ℕ) : Comp (List Event × List Step) :=
  liftC (statesC L) >>= fun us => liftC Ws >>= fun ωs => liftC S >>= fun σss =>
    skelWith ((execH (σss, []) (wire (reads pat r₀ us) (simView ωs (reads pat r₀ us)))).run r₀) [] us

/-- **The simulator approaches the prover on rates**, followed by any game `K`. -/
theorem sched_sim {f : β → ℚ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) (bad : List Half → ℚ)
    {M L LV QD Qp N : ℕ} {ε : ℚ} (E₀ : Edges) (hE₀ : Inj E₀)
    (hcost : ∀ ω, Follows (pr ω) pat) (hL : costS pat ≤ L)
    (hmoves : ∀ ω R, R.length = draws pat → Fits M (flat (pr ω) R) ∧ costL (flat (pr ω) R) ≤ Qp ∧
      leavesOf (flat (pr ω) R) ≤ LV)
    (hagree : ∀ ω R, R.length = draws pat → Agree 0 (flat (pr ω) R) (wire R (view ω R)))
    (hS : ∀ ω R, R.length = draws pat → ∃ T, S = allSalts (flat (pr ω) R) >>= fun a => T >>= fun b => pure (a ++ b))
    (hSs : ∀ ωs R, R.length = draws pat → ∃ T,
      S = allSalts (wire R (simView ωs R)) >>= fun a => T >>= fun b => pure (a ++ b))
    (hview : ∀ R, R.length = draws pat → ∀ g : Vw → ℚ, (∀ v, 0 ≤ g v ∧ g v ≤ 1) →
      |Ex W (fun ω => g (view ω R)) - Ex Ws (fun ωs => g (simView ωs R))| ≤ bad R)
    (hbad : Ex (statesC L) (fun us => bad (reads pat r₀ us)) ≤ ε)
    (hN : E₀.length + Qp + QD ≤ N) (hM : N + (M + 1) < stateCount)
    (K : List Event × List Step → Comp β) (hK : ∀ p, (K p).QueryCostAtMost permutationCallCost QD) :
    |Ex W (fun ω => Ex S fun σss =>
        Ex (((skelRun (schedTalk r₀ pr ω σss) [] >>= K).interp lazyPermutation).run E₀)
          (fun p => f p.1))
      - Ex (((schedSim Ws S pat r₀ simView wire L >>= K).interp lazyPermutation).run E₀)
          (fun p => f p.1)|
      ≤ LV * shownBound ((1 / (P : ℚ)) ^ 4) M (Qp + QD) N + ε := by
  set G : List PoseidonState → Vw → ℚ := fun us v =>
    Ex (allSalts (wire (reads pat r₀ us) v)) fun a =>
      Ex (((skelWith ((execH (a, []) (wire (reads pat r₀ us) v)).run r₀) [] us >>= K).interp
        lazyPermutation).run E₀) (fun p => f p.1) with hGdef
  have hG : ∀ us v, 0 ≤ G us v ∧ G us v ≤ 1 := fun us v => ex_unit _ fun _ => ex_unit _ fun p => hf p.1
  set ms := fun ω us => flat (pr ω) (reads pat r₀ us)
  set real : List PoseidonState → Ω → ℚ := fun us ω => Ex (allSalts (ms ω us)) fun a =>
    Ex (((skelWith ((execL (a, []) (ms ω us)).run r₀) [] us >>= K).interp lazyPermutation).run E₀)
      (fun p => f p.1) with hrealdef
  have hl : ∀ ω σss, Free.QueryCostAtMost spongeCost (schedTalk r₀ pr ω σss) L :=
    fun ω σss => fqc_mono spongeCost hL (pc_follows_sponge (pr ω) pat _ (hcost ω) r₀)
  have hreal : (Ex W fun ω => Ex S fun σss =>
      Ex (((skelRun (schedTalk r₀ pr ω σss) [] >>= K).interp lazyPermutation).run E₀)
        (fun p => f p.1)) = Ex (statesC L) fun us => Ex W (real us) := by
    have hω : ∀ ω, (Ex S fun σss =>
        Ex (((skelRun (schedTalk r₀ pr ω σss) [] >>= K).interp lazyPermutation).run E₀)
          (fun p => f p.1)) = Ex (statesC L) fun us => real us ω := by
      intro ω
      have e1 : ∀ σss, Ex (((skelRun (schedTalk r₀ pr ω σss) [] >>= K).interp
          lazyPermutation).run E₀) (fun p => f p.1) = Ex (statesC L) fun us =>
            Ex (((skelWith (schedTalk r₀ pr ω σss) [] us >>= K).interp lazyPermutation).run E₀)
              (fun p => f p.1) := by
        intro σss
        rw [ex_run_bind, ex_skel_states _ [] L E₀ _ (hl ω σss)]
        simp only [ex_run_bind]
      simp only [e1]
      rw [ex_comm S]
      refine ex_congr_may _ fun us hus => ?_
      have hlen := may_statesC_length _ _ hus
      have e : ∀ σss, skelWith (schedTalk r₀ pr ω σss) [] us
          = skelWith ((execL (σss, []) (ms ω us)).run r₀) [] us := fun σss => by
        rw [schedTalk, skelWith_straight, straight_follows _ pat r₀ us (hcost ω) (by omega)]
      simp only [e]
      obtain ⟨T, hT⟩ := hS ω (reads pat r₀ us) (reads_length ..)
      exact ex_salts_prefix S T (ms ω us) hT
        (fun σss => skelWith ((execL (σss, []) (ms ω us)).run r₀) [] us >>= K)
        (fun c => Ex ((c.interp lazyPermutation).run E₀) fun p => f p.1)
        fun a b ha => by rw [execL_salts _ a b _ (may_allSalts_length _ a ha)]
    simp only [hω]
    exact ex_comm _ _ _
  have hsim : Ex (((schedSim Ws S pat r₀ simView wire L >>= K).interp lazyPermutation).run E₀)
      (fun p => f p.1) = Ex (statesC L) fun us => Ex Ws fun ωs => G us (simView ωs (reads pat r₀ us)) := by
    simp only [schedSim, bind_assoc, ex_run_liftC_bind]
    refine congrArg (Ex (statesC L)) (funext fun us => congrArg (Ex Ws) (funext fun ωs => ?_))
    obtain ⟨T, hT⟩ := hSs ωs (reads pat r₀ us) (reads_length ..)
    exact ex_salts_prefix S T _ hT
      (fun σss => skelWith ((execH (σss, []) (wire (reads pat r₀ us)
        (simView ωs (reads pat r₀ us)))).run r₀) [] us >>= K)
      (fun c => Ex ((c.interp lazyPermutation).run E₀) fun p => f p.1)
      fun a b ha => by rw [execH_salts _ a b _ (may_allSalts_length _ a ha)]
  rw [hreal, hsim]
  refine (abs_ex_sub_le_may' _ (b := fun us =>
    LV * shownBound ((1 / (P : ℚ)) ^ 4) M (Qp + QD) N + bad (reads pat r₀ us)) fun us hus => ?_).trans
    (by
      have := ex_add_const (statesC L) (fun us => bad (reads pat r₀ us))
        (LV * shownBound ((1 / (P : ℚ)) ^ 4) M (Qp + QD) N)
      simp only [add_comm _ (bad _)] at this ⊢
      linarith)
  have hB : 0 ≤ shownBound ((1 / (P : ℚ)) ^ 4) M (Qp + QD) N :=
    shownBound_nonneg (by positivity) M (Qp + QD) (by omega)
  have h1 : |Ex W (real us) - Ex W (fun ω => G us (view ω (reads pat r₀ us)))|
      ≤ LV * shownBound ((1 / (P : ℚ)) ^ 4) M (Qp + QD) N := by
    refine abs_ex_sub_le_of W fun ω => ?_
    have hm : Fits M (ms ω us) ∧ costL (ms ω us) ≤ Qp ∧ leavesOf (ms ω us) ≤ LV :=
      hmoves ω (reads pat r₀ us) (reads_length ..)
    obtain ⟨hfit, hc, hlv⟩ := hm
    have ha : Agree 0 (ms ω us) (wire (reads pat r₀ us) (view ω (reads pat r₀ us))) :=
      hagree ω (reads pat r₀ us) (reads_length ..)
    have eG : G us (view ω (reads pat r₀ us)) = Ex (allSalts (ms ω us)) fun a =>
        Ex (((skelWith ((execH (a, []) (ms ω us)).run r₀) [] us >>= K).interp lazyPermutation).run E₀)
          (fun p => f p.1) := by
      rw [hGdef]
      dsimp only
      rw [← allSalts_agree 0 _ _ ha]
      refine congrArg (Ex _) (funext fun a => ?_)
      rw [skelWith_execH_agree _ _ a [] [] r₀ [] us ha rfl (fun _ _ => rfl)]
    rw [eG]
    refine (ex_unopened (Qmax := Qp + QD) hM hf (ms ω us) [] r₀ [] us E₀ K hK hfit (by omega) hE₀
      (by omega)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlv) hB)
  have h2 := hview (reads pat r₀ us) (reads_length ..) (G us) (hG us)
  calc _ ≤ |Ex W (real us) - Ex W (fun ω => G us (view ω (reads pat r₀ us)))|
        + |Ex W (fun ω => G us (view ω (reads pat r₀ us)))
          - Ex Ws (fun ωs => G us (simView ωs (reads pat r₀ us)))| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2
/-- **A prover on a schedule is zero knowledge** when its view is: from the capacity `a₀` and the
table `E₀`, the proof followed by any distinguisher `D` approaches the simulator, followed by
uniform capacities, the sponge's edges built from them, and `D` answered from those edges first.
The error is that of `fiat_shamir_zk`, plus `shownBound` per leaf and the view's error. -/
theorem sched_zk (D : List Event → Comp β) {f : β → ℚ} (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1)
    (bad : List Half → ℚ) {M L LV QD Qp NE N : ℕ} {ε : ℚ}
    (hD : ∀ τ, Free.QueryCostAtMost permutationCallCost (D τ) QD) (a₀ : Half) (E₀ : Edges)
    (hE₀ : Inj E₀)
    (hcost : ∀ ω, Follows (pr ω) pat) (hL : costS pat ≤ L)
    (hmoves : ∀ ω R, R.length = draws pat → Fits M (flat (pr ω) R) ∧ costL (flat (pr ω) R) ≤ Qp ∧
      leavesOf (flat (pr ω) R) ≤ LV)
    (hagree : ∀ ω R, R.length = draws pat → Agree 0 (flat (pr ω) R) (wire R (view ω R)))
    (hS : ∀ ω R, R.length = draws pat → ∃ T, S = allSalts (flat (pr ω) R) >>= fun a => T >>= fun b => pure (a ++ b))
    (hSs : ∀ ωs R, R.length = draws pat → ∃ T,
      S = allSalts (wire R (simView ωs R)) >>= fun a => T >>= fun b => pure (a ++ b))
    (hview : ∀ R, R.length = draws pat → ∀ g : Vw → ℚ, (∀ v, 0 ≤ g v ∧ g v ≤ 1) →
      |Ex W (fun ω => g (view ω R)) - Ex Ws (fun ωs => g (simView ωs R))| ≤ bad R)
    (hbad : Ex (statesC L) (fun us => bad (reads pat r₀ us)) ≤ ε)
    (hNE : E₀.length + Qp ≤ NE) (hN : NE + QD ≤ N) (hNL : N + L < stateCount)
    (hM : N + (M + 1) < stateCount) :
    |Ex W (fun ω => Ex S fun σss =>
        Ex (((realRun (schedTalk r₀ pr ω σss) a₀ [] >>= D).interp lazyPermutation).run E₀)
          (fun p => f p.1))
      - Ex (((schedSim Ws S pat r₀ simView wire L >>= fun p => liftC (statesC p.2.length) >>= fun us =>
          withEdges (stepEdges a₀ p.2 us).2 (D p.1)).interp lazyPermutation).run E₀) (fun p => f p.1)|
      ≤ Ex W (fun ω => Ex S fun σss =>
          Ex (((skelRun (schedTalk r₀ pr ω σss) []).interp lazyPermutation).run E₀)
            (fun p => ind (BlockHit a₀ p.1.2 [] p.2)))
        + L * (2 * NE + L) / (P : ℚ) ^ 8
        + (L * ((NE + L) / stateCount) + (Qp + QD) * (L / ((stateCount : ℚ) - N)))
        + (LV * shownBound ((1 / (P : ℚ)) ^ 4) M (Qp + QD) N + ε) := by
  have hW : ∀ F : Ω × List (List (List F)) → ℚ,
      Ex (W >>= fun ω => S >>= fun σss => pure (ω, σss)) F = Ex W fun ω => Ex S fun σss => F (ω, σss) :=
    fun F => by simp only [ex_bind, ex_pure']
  have h := fiat_shamir_zk (W >>= fun ω => S >>= fun σss => pure (ω, σss))
    (fun ωσ => schedTalk r₀ pr ωσ.1 ωσ.2) D hf (Qp := Qp) (Ls := L) (QD := QD)
    (fun ωσ => pc_flat_call (pr ωσ.1) pat _ Qp (hcost ωσ.1) (fun R hR => ⟨(hmoves ωσ.1 R hR).1, (hmoves ωσ.1 R hR).2.1⟩) r₀)
    (fun ωσ => fqc_mono spongeCost hL (pc_follows_sponge (pr ωσ.1) pat _ (hcost ωσ.1) r₀))
    hD a₀ E₀ hE₀ hNE le_rfl hN hNL (schedSim Ws S pat r₀ simView wire L)
    (δ := LV * shownBound ((1 / (P : ℚ)) ^ 4) M (Qp + QD) N + ε) fun K hK => by
      rw [hW]
      exact sched_sim W Ws S pat r₀ pr view simView wire hf bad E₀ hE₀ hcost hL hmoves hagree hS hSs
        hview hbad (by omega) hM K hK
  rw [hW, hW] at h
  exact h

/-- **A uniform starting capacity misses the table**: drawn independently of the prover's run,
the capacity `a₀` starts an input of the table at its end with chance at most `NE / P^8`. -/
theorem ex_blockHit {Qp NE M L : ℕ} (E₀ : Edges) (hcost : ∀ ω, Follows (pr ω) pat)
    (hL : costS pat ≤ L) (hmoves : ∀ ω R, R.length = draws pat → Fits M (flat (pr ω) R) ∧
      costL (flat (pr ω) R) ≤ Qp) (hNE : E₀.length + Qp ≤ NE) :
    Ex anyState (fun u => Ex W fun ω => Ex S fun σss =>
      Ex (((skelRun (schedTalk r₀ pr ω σss) []).interp lazyPermutation).run E₀)
        (fun p => ind (BlockHit (capS u) p.1.2 [] p.2))) ≤ NE / (P : ℚ) ^ 8 := by
  rw [ex_comm]
  refine (ex_mono W fun ω => ?_).trans (le_of_eq (ex_const W _))
  rw [ex_comm]
  refine (ex_mono S fun σss => ?_).trans (le_of_eq (ex_const S _))
  rw [ex_comm]
  refine (ex_mono_may _ fun p hr => ?_).trans (le_of_eq (ex_const _ _))
  obtain ⟨-, -, hE⟩ := runs_skel _ [] E₀ p.1 p.2 Qp L
    (pc_flat_call (pr ω) pat _ Qp (hcost ω) (fun R hR => hmoves ω R hR) r₀)
    (fqc_mono spongeCost hL (pc_follows_sponge (pr ω) pat _ (hcost ω) r₀)) hr
  refine (ex_mono anyState fun u => ind_mono (q := capS u ∈ p.2.map (capS ∘ Prod.fst))
    fun ⟨c, _, h⟩ => ?_).trans ((ex_cap_mem _).trans ?_)
  · rw [List.length_map]
    have hP : (0 : ℚ) < P := by unfold P; norm_num
    have : (0 : ℚ) < (P : ℚ) ^ 8 := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast hE.trans hNE) this.le
  · rcases h with h | h
    · obtain ⟨e, he, hx⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨e, he, by simp [Function.comp, hx, capS, mkState]⟩
    · simp at h
end

end LeanVM.Hiding
