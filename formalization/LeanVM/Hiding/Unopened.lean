module

public import LeanVM.Hiding.Tr

@[expose] public section

/-!
# Leaves no move opens

On a line of moves, the leaves a tree will open are known when it is committed: those its
`reveal` moves name. A tree's other leaves may then be given the rates of uniform states as
digests (`execH`): the run tells the two apart by at most the bound of `ex_shown` per leaf
(`ex_unopened`). In the run so changed, an unopened leaf's row and salt are used nowhere.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

variable {α β Θ : Type}

/-! ## The leaves opened -/

/-- The leaves a line of moves opens, as tree and leaf. -/
def reveals : List Move → List (ℕ × ℕ)
  | [] => []
  | .reveal i j :: ms => (i, j) :: reveals ms
  | _ :: ms => reveals ms

/-- Which of the `count` leaves of the tree `c` the moves open. -/
def opened (c count : ℕ) (ms : List Move) : List Bool :=
  (List.range count).map fun j => decide ((c, j) ∈ reveals ms)

theorem length_opened (c count : ℕ) (ms : List Move) : (opened c count ms).length = count := by
  simp [opened]

/-- The salts of the trees, drawn one after another. -/
def allSalts : List Move → Coins (List (List (List F)))
  | [] => pure []
  | .commit rows k n _ :: ms => saltsC (rows.map (saltedRow k n)) >>= fun σs =>
      allSalts ms >>= fun σss => pure (σs :: σss)
  | _ :: ms => allSalts ms

/-- The leaves of the trees. -/
def leavesOf : List Move → ℕ
  | [] => 0
  | .commit rows .. :: ms => rows.length + leavesOf ms
  | _ :: ms => leavesOf ms

/-- The calls of the moves: per tree, its leaves' sponges, and at most one call a leaf for the
levels above them. -/
def costL : List Move → ℕ
  | [] => 0
  | .commit rows _ n height :: ms => rows.length * (n + 1) + 2 ^ height + costL ms
  | _ :: ms => costL ms

/-- Every tree is salted by at least four elements, its leaves at most `8 * (M + 1)` long. -/
def Fits (M : ℕ) : List Move → Prop
  | [] => True
  | .commit rows k n _ :: ms =>
      (4 ≤ k ∧ n ≤ M ∧ ∀ r ∈ rows, r.length + k = 8 * (n + 1)) ∧ Fits M ms
  | _ :: ms => Fits M ms

/-! ## Digests in continuation-passing form -/

theorem leavesThen_bind (K : List (List F) → Comp α) (g : α → Comp β) :
    ∀ rows σs : List (List F),
    leavesThen K rows σs >>= g = leavesThen (fun ds => K ds >>= g) rows σs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, σ :: σs => by
    simp only [leavesThen, bind_assoc]
    congr 1
    funext d
    exact leavesThen_bind _ g rs σs

theorem spongesThen_shown (s₀ : PoseidonState) (K : List Half → Comp α) :
    ∀ (ls : List (Salted Θ)) (bs : List Bool) (θs : List Θ), bs.length = ls.length →
    spongesThen s₀ K ls θs = shownThen s₀ (fun ds => K (ds.map Prod.fst)) (ls.zip bs) θs
  | [], [], _, _ => by simp only [List.zip_nil_left, shownThen, spongesThen, List.map_nil]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _ => rfl
  | l :: ls, b :: bs, θ :: θs, h => by
    simp only [List.zip_cons_cons, spongesThen, shownThen]
    congr 1
    funext y
    exact spongesThen_shown s₀ _ ls bs θs (by simpa using h)

/-- The salts a list of digests gives away, each where its input is opened. -/
def Gives (bs : List Bool) (θs : List Θ) (ds : List (Half × Option Θ)) : Prop :=
  ds.length = bs.length ∧ ∀ j < ds.length, bs.getD j false = true → (ds.getD j default).2 = θs[j]?

theorem shownThen_congr (s₀ : PoseidonState) :
    ∀ (ls : List (Salted Θ)) (bs : List Bool) (θs : List Θ) (K K' : List (Half × Option Θ) → Comp α),
    bs.length = ls.length → θs.length = ls.length →
    (∀ ds, Gives bs θs ds → K ds = K' ds) →
    shownThen s₀ K (ls.zip bs) θs = shownThen s₀ K' (ls.zip bs) θs
  | [], [], [], K, K', _, _, hK => hK [] ⟨rfl, fun j hj => by simp at hj⟩
  | l :: ls, b :: bs, θ :: θs, K, K', hb, hθ, hK => by
    simp only [List.zip_cons_cons, shownThen]
    congr 1
    funext y
    refine shownThen_congr s₀ ls bs θs _ _ (by simpa using hb) (by simpa using hθ) fun ds hds => ?_
    refine hK _ ⟨by simp [hds.1], fun j hj hbj => ?_⟩
    cases j with
    | zero =>
      cases b
      · simp at hbj
      · rfl
    | succ j =>
      simp only [List.length_cons] at hj
      simpa using hds.2 j (by omega) (by simpa using hbj)
  | [], _ :: _, _, _, _, hb, _, _ => by simp at hb
  | _ :: _, [], _, _, _, hb, _, _ => by simp at hb
  | [], [], _ :: _, _, _, _, hθ, _ => by simp at hθ
  | _ :: _, _ :: _, [], _, _, _, hθ, _ => by simp at hθ

theorem shownThen_bind (s₀ : PoseidonState) {γ δ : Type} (g : γ → Comp δ) :
    ∀ (K : List (Half × Option Θ) → Comp γ) (ls : List (Salted Θ × Bool)) (θs : List Θ),
    shownThen s₀ K ls θs >>= g = shownThen s₀ (fun ds => K ds >>= g) ls θs
  | K, (l, b) :: ls, θ :: θs => by
    simp only [shownThen, bind_assoc]
    congr 1
    funext y
    exact shownThen_bind s₀ g _ ls θs
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl

theorem hiddenThen_bind (s₀ : PoseidonState) :
    ∀ {γ : Type} (K : List (Half × Option Θ) → Comp γ) (ls : List (Salted Θ × Bool)) (θs : List Θ),
    hiddenThen s₀ K ls θs = hiddenThen s₀ pure ls θs >>= K
  | _, K, [], _ => by simp only [hiddenThen, pure_bind]
  | _, K, _ :: _, [] => by simp only [hiddenThen, pure_bind]
  | _, K, (l, true) :: ls, θ :: θs => by
    simp only [hiddenThen, bind_assoc]
    congr 1
    funext y
    rw [hiddenThen_bind s₀ _ ls θs, hiddenThen_bind s₀ (fun ds => pure (_ :: ds)) ls θs, bind_assoc]
    simp only [pure_bind]
  | _, K, (l, false) :: ls, θ :: θs => by
    simp only [hiddenThen, bind_assoc]
    congr 1
    funext v
    rw [hiddenThen_bind s₀ _ ls θs, hiddenThen_bind s₀ (fun ds => pure (_ :: ds)) ls θs, bind_assoc]
    simp only [pure_bind]

/-! ## Trees agreeing where they are opened -/

theorem getD_append_singleton {γ : Type} [Inhabited γ] (l : List γ) (x : γ) (i : ℕ) :
    (l ++ [x]).getD i default = if i < l.length then l.getD i default
      else if i = l.length then x else default := by
  split
  · next h => simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · split
    · next _ h₂ => subst h₂; simp [List.getD_eq_getElem?_getD]
    · next h₁ h₂ =>
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

theorem skelWith_moveP_congr {x : Move} (hx : ¬ x.IsTree) {ts ts' : List Tree}
    (hm : moveP ts x = moveP ts' x) {f f' : Pr Unit} {r : Half} {h : List Event}
    {us : List PoseidonState}
    (hf : ∀ h', skelWith (f.run (after x r us).1) h' (after x r us).2
      = skelWith (f'.run (after x r us).1) h' (after x r us).2) :
    skelWith ((moveP ts x >>= fun _ => f).run r) h us
      = skelWith ((moveP ts' x >>= fun _ => f').run r) h us := by
  rw [← hm]
  rcases moveP_cases hx ts r h us with hs | ⟨h', st, hg⟩
  · exact skelWith_stops hs
  · exact skelWith_goes hg (hf h')

theorem execL_other {x : Move} (hx : ¬ x.IsTree) {ms : List Move} {σss : List (List (List F))}
    {ts ts' : List Tree} {r : Half} {h : List Event} {us : List PoseidonState}
    (hm : moveP ts x = moveP ts' x)
    (ih : ∀ h', skelWith ((execL (σss, ts) ms).run (after x r us).1) h' (after x r us).2
      = skelWith ((execL (σss, ts') ms).run (after x r us).1) h' (after x r us).2) :
    skelWith ((execL (σss, ts) (x :: ms)).run r) h us
      = skelWith ((execL (σss, ts') (x :: ms)).run r) h us := by
  show skelWith ((stepM _ _ >>= fun s' => execL s' ms).run r) h us
    = skelWith ((stepM _ _ >>= fun s' => execL s' ms).run r) h us
  rw [stepM_moveP hx, stepM_moveP hx, bind_assoc, bind_assoc]
  simp only [pure_bind]
  exact skelWith_moveP_congr hx hm ih

/-- **The run reads a tree only where it opens it.** -/
theorem skelWith_execL_congr : ∀ (ms : List Move) (σss : List (List (List F))) (ts ts' : List Tree)
    (r : Half) (h : List Event) (us : List PoseidonState), ts.length = ts'.length →
    (∀ ij ∈ reveals ms, (ts.getD ij.1 default).opening ij.2 = (ts'.getD ij.1 default).opening ij.2) →
    skelWith ((execL (σss, ts) ms).run r) h us = skelWith ((execL (σss, ts') ms).run r) h us
  | [], _, _, _, _, _, _, _, _ => rfl
  | .commit rows k n height :: ms, σss, ts, ts', r, h, us, hl, ho => by
    show skelWith ((stepM _ _ >>= fun s' => execL s' ms).run r) h us
      = skelWith ((stepM _ _ >>= fun s' => execL s' ms).run r) h us
    rw [skelWith_commit, skelWith_commit]
    congr 1
    funext levels
    cases us with
    | nil => rfl
    | cons v us =>
      show skelWith _ _ _ >>= _ = skelWith _ _ _ >>= _
      rw [skelWith_execL_congr ms σss.tail _ (ts' ++ [⟨rows, fitted k σss, levels⟩]) _ _ _
        (by simp [hl])]
      intro ij hij
      rw [getD_append_singleton, getD_append_singleton, hl]
      split
      · exact ho ij hij
      · rfl
  | .reveal i j :: ms, σss, ts, ts', r, h, us, hl, ho => by
    have e := ho (i, j) (List.mem_cons_self ..)
    simp only at e
    refine execL_other (x := .reveal i j) (fun h => h)
      (by
        show cmdT (.note ((ts.getD i default).opening j)) = cmdT (.note ((ts'.getD i default).opening j))
        rw [e])
      fun h' => skelWith_execL_congr ms σss ts ts' _ h' _ hl fun ij hij => ?_
    exact ho ij (List.mem_cons_of_mem _ hij)
  | .send m :: ms, σss, ts, ts', r, h, us, hl, ho =>
    execL_other (x := .send m) (fun h => h) rfl fun h' => skelWith_execL_congr ms σss ts ts' _ h' _ hl ho
  | .dup :: ms, σss, ts, ts', r, h, us, hl, ho =>
    execL_other (x := .dup) (fun h => h) rfl fun h' => skelWith_execL_congr ms σss ts ts' _ h' _ hl ho
  | .grind b :: ms, σss, ts, ts', r, h, us, hl, ho =>
    execL_other (x := .grind b) (fun h => h) rfl fun h' => skelWith_execL_congr ms σss ts ts' _ h' _ hl ho

/-! ## Calls -/

theorem qc_levelC_bind : ∀ (ds : List (List F)) (g : List (List F) → Comp α) {B : ℕ},
    (∀ up, up.length = ds.length / 2 → (g up).QueryCostAtMost permutationCallCost B) →
    (levelC ds >>= g).QueryCostAtMost permutationCallCost (ds.length / 2 + B)
  | [], g, B, hg => by simpa [levelC] using hg [] rfl
  | [_], g, B, hg => by simpa [levelC] using hg [] (by simp)
  | a :: b :: rest, g, B, hg => by
    simp only [levelC, bind_assoc, pure_bind]
    have h := qc_bind (compressC a b) (fun c => levelC rest >>= fun cs => g (c :: cs))
      (n₁ := 1) (n₂ := rest.length / 2 + B) (by
        unfold compressC
        exact ⟨Nat.le_refl 1, fun _ => trivial⟩)
      (fun c => qc_levelC_bind rest _ fun up hup => hg _ (by simp [hup]; omega))
    refine qc_mono ?_ h
    simp only [List.length_cons]
    omega

theorem qc_treeC_bind : ∀ (height : ℕ) (ds : List (List F)) (g : List (List (List F)) → Comp α)
    {B : ℕ}, (∀ lv, (g lv).QueryCostAtMost permutationCallCost B) →
    (treeC height ds >>= g).QueryCostAtMost permutationCallCost (ds.length + B)
  | 0, ds, g, B, hg => qc_mono (by omega) (hg [ds])
  | h + 1, ds, g, B, hg => by
    simp only [treeC, bind_assoc, pure_bind]
    refine qc_mono ?_ (qc_levelC_bind ds _ (B := ds.length / 2 + B) fun up hup => by
      rw [← hup]
      exact qc_treeC_bind h up (fun rest => g (ds :: rest)) fun lv => hg _)
    omega

theorem qc_levelsC_bind (height : ℕ) (ds : List (List F)) (g : List (List (List F)) → Comp α)
    {B : ℕ} (hg : ∀ lv, (g lv).QueryCostAtMost permutationCallCost B) :
    (levelsC height ds >>= g).QueryCostAtMost permutationCallCost (2 ^ height + B) :=
  qc_mono (by simp only [List.length_take]; omega) (qc_treeC_bind height _ g hg)

theorem qc_hiddenThen (s₀ : PoseidonState) {m Q : ℕ} : ∀ (ls : List (Salted Θ × Bool))
    (θs : List Θ) (K : List (Half × Option Θ) → Comp α), (∀ l ∈ ls, ∀ θ, (l.1.rest θ).length = m) →
    (∀ ds, (K ds).QueryCostAtMost permutationCallCost Q) →
    (hiddenThen s₀ K ls θs).QueryCostAtMost permutationCallCost (ls.length * (m + 1) + Q) := by
  intro ls
  induction ls with
  | nil => intro θs K _ hK; exact qc_mono (by omega) (hK [])
  | cons x ls ih =>
    intro θs K hm hK
    obtain ⟨l, b⟩ := x
    have hm' : ∀ l' ∈ ls, ∀ θ, (l'.1.rest θ).length = m := fun l' hl' => hm l' (List.mem_cons_of_mem _ hl')
    cases θs with
    | nil => cases b <;> exact qc_mono (by omega) (hK [])
    | cons θ θs =>
      cases b with
      | true =>
        show (absorb s₀ (l.c θ :: l.rest θ) >>= _).QueryCostAtMost _ _
        have h1 := qc_absorb s₀ (l.c θ :: l.rest θ)
        rw [List.length_cons, hm _ (List.mem_cons_self ..) θ] at h1
        refine qc_mono ?_ (qc_bind _ _ h1 fun y => ih θs _ hm' fun ds => hK _)
        rw [List.length_cons]
        ring_nf
        omega
      | false =>
        simp only [hiddenThen]
        generalize anyState = c
        refine qc_mono ?_ (qc_liftC_bind c _ fun v => ih θs _ hm' fun ds => hK _)
        rw [List.length_cons]
        ring_nf
        omega

theorem qc_map (c : Comp α) (g : α → β) {Q : ℕ} (h : c.QueryCostAtMost permutationCallCost Q) :
    (c >>= fun a => pure (g a)).QueryCostAtMost permutationCallCost Q :=
  qc_mono (by omega) (qc_bind c _ h (n₂ := 0) fun _ => trivial)

theorem ex_run_map (c : Comp α) (g : α → β) (E : Edges) (f : β → ℚ) :
    Ex (((c >>= fun a => pure (g a)).interp lazyPermutation).run E) (fun p => f p.1)
      = Ex ((c.interp lazyPermutation).run E) (fun p => f (g p.1)) := by
  rw [run_bind_eq, ex_bind]
  congr 1
  funext p
  exact ex_run_pure' _ _ _

theorem shownBound_mono {ε : ℚ} (hε : 0 ≤ ε) {m M Q Q' N : ℕ} (hm : m ≤ M) (hQ : Q ≤ Q')
    (hN : N < stateCount) : shownBound ε m Q N ≤ shownBound ε M Q' N := by
  have hpos : (0 : ℚ) < (stateCount : ℚ) - N := by
    have : (N : ℚ) < stateCount := by exact_mod_cast hN
    linarith
  have hm' : (m : ℚ) ≤ M := by exact_mod_cast hm
  have hQ' : (Q : ℚ) ≤ Q' := by exact_mod_cast hQ
  have := κ_nonneg
  have h0 : (0 : ℚ) ≤ m := Nat.cast_nonneg _
  have hQ0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hN0 : (0 : ℚ) ≤ N := Nat.cast_nonneg _
  have hP : (0 : ℚ) < (P : ℚ) ^ 8 := by
    have : (0 : ℚ) < P := by unfold P; norm_num
    positivity
  have hSC : (0 : ℚ) < stateCount := lt_of_le_of_lt hN0 (by exact_mod_cast hN)
  unfold shownBound
  have a1 : (m : ℚ) * (N + m) * κ ≤ M * (N + M) * κ :=
    mul_le_mul_of_nonneg_right (by nlinarith) κ_nonneg
  have a2 : ε + (m + 1) / (P : ℚ) ^ 8 + m / stateCount ≤ ε + (M + 1) / (P : ℚ) ^ 8 + M / stateCount := by
    have := div_le_div_of_nonneg_right (show (m : ℚ) + 1 ≤ M + 1 by linarith) hP.le
    have := div_le_div_of_nonneg_right hm' hSC.le
    linarith
  have a3 : (m + 1) / ((stateCount : ℚ) - N) ≤ (M + 1) / ((stateCount : ℚ) - N) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have b2 : 0 ≤ ε + (m + 1) / (P : ℚ) ^ 8 + m / stateCount := by positivity
  have b3 : 0 ≤ (m + 1) / ((stateCount : ℚ) - N) := div_nonneg (by positivity) hpos.le
  nlinarith

theorem may_allSalts_commit {rows : List (List F)} {k n height : ℕ} {ms : List Move}
    {σss : List (List (List F))} (h : May (allSalts (.commit rows k n height :: ms)) σss) :
    ∃ σs σss', σss = σs :: σss' ∧ May (saltsC (rows.map (saltedRow k n))) σs ∧
      May (allSalts ms) σss' := by
  obtain ⟨σs, hσs, h⟩ := (may_bind _ _ _).mp h
  obtain ⟨σss', hσss', h⟩ := (may_bind _ _ _).mp h
  exact ⟨σs, σss', (may_pure _ _).mp h, hσs, hσss'⟩

theorem fitted_cons {rows : List (List F)} {k n : ℕ} {σs : List (List F)}
    (hσ : May (saltsC (rows.map (saltedRow k n))) σs) (σss : List (List (List F))) :
    fitted k (σs :: σss) = σs := by
  have h := may_saltsC_rows rows σs hσ
  simp only [fitted, List.headD_cons]
  clear hσ
  generalize rows.map (saltedRow k n) = ls at h
  induction h with
  | nil => rfl
  | cons hl _ ih => rw [List.map_cons, fitSalt_eq hl, ih]

theorem skelWith_stops_pure {p : Pr α} {f : α → Pr β} {r : Half} {h : List Event}
    {us : List PoseidonState} (hp : Stops p r h us) :
    ∃ q, skelWith ((p >>= f).run r) h us = pure q := by
  obtain ⟨q, hq⟩ := skelWith_stops_eq hp
  exact ⟨q, hq f⟩

/-- A real tree on salts that fit, in the form of `ex_shown`. -/
theorem leavesThen_shown {rows σs : List (List F)} {k n : ℕ} (K : List (List F) → Comp α)
    (hr : ∀ r ∈ rows, r.length + k = 8 * (n + 1)) (hσ : May (saltsC (rows.map (saltedRow k n))) σs)
    (bs : List Bool) (hb : bs.length = rows.length) :
    leavesThen K rows σs = shownThen (startState (8 * (n + 1)))
      (fun ds => K (ds.map fun d => List.ofFn d.1)) ((rows.map (saltedRow k n)).zip bs) σs := by
  rw [leavesThen_eq K rows σs hr (may_saltsC_rows rows σs hσ),
    spongesThen_shown _ _ _ bs σs (by simp [hb])]
  simp only [List.map_map, Function.comp_def]

/-- **The calls of a line of moves.** -/
theorem qc_execL {M : ℕ} : ∀ (ms : List Move) (σss : List (List (List F))) (ts : List Tree)
    (r : Half) (h : List Event) (us : List PoseidonState), Fits M ms → May (allSalts ms) σss →
    (skelWith ((execL (σss, ts) ms).run r) h us).QueryCostAtMost permutationCallCost (costL ms) := by
  intro ms
  induction ms with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons x ms ih =>
    intro σss ts r h us hfit hmay
    by_cases hx : x.IsTree
    · cases x with
      | commit rows k n height =>
        obtain ⟨σs, σss', rfl, hσs, hσss'⟩ := may_allSalts_commit hmay
        obtain ⟨⟨_, _, hr⟩, hfit'⟩ := hfit
        show (skelWith ((stepM _ _ >>= fun s' => execL s' ms).run r) h us).QueryCostAtMost _ _
        rw [skelWith_commit, leavesThen_bind, fitted_cons hσs]
        simp only [List.tail_cons]
        rw [leavesThen_shown _ hr hσs (List.replicate rows.length false) (by simp)]
        refine qc_mono (le_of_eq ?_) (qc_shownThen (startState (8 * (n + 1))) (m := n)
          (Q := 2 ^ height + costL ms) _ σs _ (fun l hl θ => ?_) fun ds => ?_)
        · simp only [List.length_zip, List.length_map, List.length_replicate, min_self, costL]
          ring
        · obtain ⟨r', hr'⟩ := List.mem_map.mp (List.of_mem_zip hl).1
          rw [← hr'.2]
          exact saltedRow_rest_length r' (hr r' hr'.1) θ
        · refine qc_levelsC_bind height _ _ fun lv => ?_
          cases us with
          | nil => exact True.intro
          | cons v us => exact qc_map _ _ (ih σss' _ _ _ _ hfit' hσss')
      | _ => exact absurd hx id
    · have hfit' : Fits M ms := by cases x <;> first | exact hfit | exact absurd trivial hx
      have hmay' : May (allSalts ms) σss := by cases x <;> first | exact hmay | exact absurd trivial hx
      have hc : costL (x :: ms) = costL ms := by cases x <;> first | rfl | exact absurd trivial hx
      rw [hc]
      show (skelWith ((stepM _ _ >>= fun s' => execL s' ms).run r) h us).QueryCostAtMost _ _
      rw [stepM_moveP hx, bind_assoc]
      simp only [pure_bind]
      rcases moveP_cases hx ts r h us with hs | ⟨h', st, hg⟩
      · obtain ⟨q, hq⟩ := skelWith_stops_pure (f := fun _ => execL (σss, ts) ms) hs
        rw [hq]
        trivial
      · rw [skelWith_goes_eq hg]
        exact qc_map _ _ (ih σss ts _ h' _ hfit' hmay')

/-! ## The run with unopened digests uniform -/

/-- A tree whose leaves not opened get the rates of uniform states as digests, then its levels. -/
noncomputable def commitH (rows : List (List F)) (k n height : ℕ) (bs : List Bool)
    (σs : List (List F)) : Comp (List (Half × Option (List F)) × List (List (List F))) :=
  hiddenThen (startState (8 * (n + 1))) pure ((rows.map (saltedRow k n)).zip bs) σs >>= fun ds =>
    levelsC height (ds.map fun d => List.ofFn d.1) >>= fun levels => pure (ds, levels)

/-- The tree, with the salts its digests give away. -/
def treeOf (rows : List (List F)) (ds : List (Half × Option (List F)))
    (levels : List (List (List F))) : Tree :=
  ⟨rows, ds.map fun d => d.2.getD [], levels⟩

/-- A move, a tree's unopened digests uniform. -/
noncomputable def stepH (ms : List Move) : Move → Store → Pr Store
  | .commit rows k n height, (σss, ts) =>
      liftT (commitH rows k n height (opened ts.length rows.length ms) (σss.headD [])) >>= fun p =>
        absorbT (treeOf rows p.1 p.2).root >>= fun _ => pure (σss.tail, ts ++ [treeOf rows p.1 p.2])
  | x, s => stepM x s

/-- The script of moves in a line, every tree's unopened digests uniform. -/
noncomputable def execH : Store → List Move → Pr Unit
  | _, [] => pure ()
  | s, x :: ms => stepH ms x s >>= fun s' => execH s' ms

theorem stepH_stepM {x : Move} (hx : ¬ x.IsTree) (ms : List Move) (s : Store) :
    stepH ms x s = stepM x s := by
  cases x <;> first | rfl | exact absurd trivial hx

/-- After a tree: its root absorbed, then the rest from the store `s'`. -/
def afterTree (go : Store → Pr Unit) (s' : Store) (root : List F) (h : List Event)
    (us : List PoseidonState) : Comp (List Event × List Step) :=
  match us with
  | [] => pure (h, [])
  | v :: us' =>
    skelWith ((go s').run (rateS v)) (h ++ [.sent (toHalf (pad8 root)) (rateS v)]) us'
      >>= fun q => pure (q.1, [(toHalf (pad8 root), rateS v, true)] ++ q.2)

/-- A tree's levels on its digests, then its root absorbed and the rest. -/
def treeThen (go : Store → Pr Unit) (σss : List (List (List F))) (ts : List Tree)
    (rows : List (List F)) (height : ℕ) (h : List Event) (us : List PoseidonState)
    (ds : List (Half × Option (List F))) : Comp (List Event × List Step) :=
  levelsC height (ds.map fun d => List.ofFn d.1) >>= fun levels =>
    afterTree go (σss, ts ++ [treeOf rows ds levels]) (treeOf rows ds levels).root h us

theorem getD_salts {rows σs : List (List F)} {bs : List Bool} {ds : List (Half × Option (List F))}
    (hσ : σs.length = rows.length) (hb : bs.length = rows.length) (hd : Gives bs σs ds) {j : ℕ}
    (hj : j < rows.length → bs.getD j false = true) :
    σs.getD j [] = (ds.map fun d => d.2.getD []).getD j [] := by
  by_cases hjl : j < rows.length
  · have hdj : j < ds.length := by rw [hd.1, hb]; exact hjl
    have e := hd.2 j hdj (hj hjl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hdj, Option.map_some,
      Option.getD_some]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdj, Option.getD_some,
      List.getElem?_eq_getElem (by omega)] at e
    rw [e]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; rw [hd.1, hb]; omega)]

/-- The real tree, its stored salts those the digests give away. -/
theorem execL_commit {rows : List (List F)} {k n height : ℕ} {ms : List Move}
    {σs : List (List F)} (σss : List (List (List F))) (ts : List Tree) (r : Half) (h : List Event)
    (us : List PoseidonState) (hr : ∀ r ∈ rows, r.length + k = 8 * (n + 1))
    (hσ : May (saltsC (rows.map (saltedRow k n))) σs) :
    skelWith ((execL (σs :: σss, ts) (.commit rows k n height :: ms)).run r) h us
      = shownThen (startState (8 * (n + 1))) (treeThen (execL · ms) σss ts rows height h us)
        ((rows.map (saltedRow k n)).zip (opened ts.length rows.length ms)) σs := by
  have hf2 := may_saltsC_rows rows σs hσ
  have hσl : σs.length = rows.length := by have := hf2.length_eq; simpa using this.symm
  show skelWith ((stepM _ _ >>= fun s' => execL s' ms).run r) h us = _
  rw [skelWith_commit, leavesThen_bind, fitted_cons hσ]
  simp only [List.tail_cons]
  rw [leavesThen_shown _ hr hσ _ (length_opened _ _ _)]
  refine shownThen_congr _ _ _ _ _ _ (by simp [length_opened]) (by simp [hσl]) fun ds hds => ?_
  congr 1
  funext levels
  cases us with
  | nil => rfl
  | cons v us =>
    show skelWith _ _ _ >>= _ = skelWith _ _ _ >>= _
    rw [skelWith_execL_congr ms σss _ (ts ++ [treeOf rows ds levels]) _ _ _ (by simp)]
    · rfl
    intro ij hij
    rw [getD_append_singleton, getD_append_singleton]
    split
    · rfl
    · split
      · next _ hi =>
        simp only [Tree.opening, treeOf, Tree.path]
        rw [getD_salts hσl (length_opened _ _ _) hds]
        intro hj
        simp only [opened, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
          Option.map_some, Option.getD_some, decide_eq_true_eq]
        rw [← hi]
        exact hij
      · rfl

/-- The hidden tree. -/
theorem execH_commit {rows : List (List F)} {k n height : ℕ} {ms : List Move}
    {σs : List (List F)} (σss : List (List (List F))) (ts : List Tree) (r : Half) (h : List Event)
    (us : List PoseidonState) :
    skelWith ((execH (σs :: σss, ts) (.commit rows k n height :: ms)).run r) h us
      = hiddenThen (startState (8 * (n + 1))) pure
          ((rows.map (saltedRow k n)).zip (opened ts.length rows.length ms)) σs
        >>= treeThen (execH · ms) σss ts rows height h us := by
  show skelWith ((stepH ms _ _ >>= fun s' => execH s' ms).run r) h us = _
  simp only [stepH, List.headD_cons, List.tail_cons]
  rw [skelWith_lift_absorb]
  simp only [commitH, bind_assoc, pure_bind]
  rfl

theorem ex_run_bind (c : Comp α) (g : α → Comp β) (E : Edges) (f : β × Edges → ℚ) :
    Ex (((c >>= g).interp lazyPermutation).run E) f
      = Ex ((c.interp lazyPermutation).run E) (fun p => Ex (((g p.1).interp lazyPermutation).run p.2) f) := by
  rw [run_bind_eq, ex_bind]

theorem ex_runs_congr {γ δ : Type} (c : Coins γ) {A B : γ → Comp δ} (hAB : ∀ σ, A σ = B σ)
    (E : Edges) (f : δ × Edges → ℚ) :
    Ex c (fun σ => Ex (((A σ).interp lazyPermutation).run E) f)
      = Ex c (fun σ => Ex (((B σ).interp lazyPermutation).run E) f) := by
  congr 1
  funext σ
  rw [hAB]

theorem ex_allSalts_commit (rows : List (List F)) (k n height : ℕ) (ms : List Move)
    (F : List (List (List F)) → ℚ) :
    Ex (allSalts (.commit rows k n height :: ms)) F
      = Ex (saltsC (rows.map (saltedRow k n))) fun σs => Ex (allSalts ms) fun σss => F (σs :: σss) := by
  simp only [allSalts, ex_bind, ex_pure']

theorem qc_levelsC (height : ℕ) (ds : List (List F)) :
    (levelsC height ds).QueryCostAtMost permutationCallCost (2 ^ height) := by
  have := qc_levelsC_bind height ds pure (B := 0) fun _ => trivial
  rwa [bind_pure, Nat.add_zero] at this

variable {β : Type}

theorem ex_afterTree {ms : List Move} {N QK : ℕ} {b : ℚ} (hb : 0 ≤ b) {f : β → ℚ}
    (ih : ∀ (ts : List Tree) (r : Half) (h : List Event) (us : List PoseidonState) (E : Edges)
      (K : List Event × List Step → Comp β), (∀ p, (K p).QueryCostAtMost permutationCallCost QK) →
      Inj E → E.length + costL ms + QK ≤ N →
      |Ex (allSalts ms) (fun σss => Ex (((skelWith ((execL (σss, ts) ms).run r) h us >>= K).interp
          lazyPermutation).run E) (fun p => f p.1))
        - Ex (allSalts ms) (fun σss => Ex (((skelWith ((execH (σss, ts) ms).run r) h us >>= K).interp
          lazyPermutation).run E) (fun p => f p.1))| ≤ b)
    (ts : List Tree) (root : List F) (h : List Event) (us : List PoseidonState) (E : Edges)
    (K : List Event × List Step → Comp β) (hK : ∀ p, (K p).QueryCostAtMost permutationCallCost QK)
    (hi : Inj E) (hE : E.length + costL ms + QK ≤ N) :
    |Ex (allSalts ms) (fun σss => Ex (((afterTree (execL · ms) (σss, ts) root h us >>= K).interp
        lazyPermutation).run E) (fun p => f p.1))
      - Ex (allSalts ms) (fun σss => Ex (((afterTree (execH · ms) (σss, ts) root h us >>= K).interp
        lazyPermutation).run E) (fun p => f p.1))| ≤ b := by
  cases us with
  | nil =>
    simp only [afterTree, pure_bind, sub_self, abs_zero]
    exact hb
  | cons v us =>
    simp only [afterTree, bind_assoc, pure_bind]
    exact ih ts (rateS v) _ us E (fun q => K (q.1, [(toHalf (pad8 root), rateS v, true)] ++ q.2))
      (fun _ => hK _) hi hE

/-- **Unopened leaves may have uniform digests.** On a line of moves whose trees are salted by at
least four elements, the run followed by any computation `K`, after drawing the salts, and the run
whose unopened digests are the rates of uniform states differ by at most `shownBound` per leaf. -/
theorem ex_unopened {M Qmax N QK : ℕ} (hN : N + (M + 1) < stateCount) {f : β → ℚ}
    (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) :
    ∀ (ms : List Move) (ts : List Tree) (r : Half) (h : List Event) (us : List PoseidonState)
      (E : Edges) (K : List Event × List Step → Comp β),
      (∀ p, (K p).QueryCostAtMost permutationCallCost QK) → Fits M ms →
      costL ms + QK ≤ Qmax → Inj E → E.length + costL ms + QK ≤ N →
      |Ex (allSalts ms) (fun σss => Ex (((skelWith ((execL (σss, ts) ms).run r) h us >>= K).interp
          lazyPermutation).run E) (fun p => f p.1))
        - Ex (allSalts ms) (fun σss => Ex (((skelWith ((execH (σss, ts) ms).run r) h us >>= K).interp
          lazyPermutation).run E) (fun p => f p.1))|
        ≤ leavesOf ms * shownBound ((1 / (P : ℚ)) ^ 4) M Qmax N := by
  have hε : (0 : ℚ) ≤ (1 / (P : ℚ)) ^ 4 := by positivity
  have hB : 0 ≤ shownBound ((1 / (P : ℚ)) ^ 4) M Qmax N := shownBound_nonneg hε M Qmax (by omega)
  intro ms
  induction ms with
  | nil =>
    intro ts r h us E K _ _ _ _ _
    rw [ex_runs_congr _ (A := fun σss => skelWith ((execH (σss, ts) []).run r) h us >>= K)
      (B := fun σss => skelWith ((execL (σss, ts) []).run r) h us >>= K) (fun _ => rfl)]
    simp only [sub_self, abs_zero, leavesOf, Nat.cast_zero, zero_mul, le_refl]
  | cons x ms ih =>
    intro ts r h us E K hK hfit hQ hi hE
    by_cases hx : x.IsTree
    · cases x with
      | commit rows k n height =>
        obtain ⟨⟨hk, hnM, hr⟩, hfit'⟩ := hfit
        have hls : ((rows.map (saltedRow k n)).zip (opened ts.length rows.length ms)).length
            = rows.length := by simp [length_opened]
        have hfst : ((rows.map (saltedRow k n)).zip (opened ts.length rows.length ms)).map Prod.fst
            = rows.map (saltedRow k n) := List.map_fst_zip (by simp [length_opened])
        have hcost : costL (.commit rows k n height :: ms)
            = rows.length * (n + 1) + 2 ^ height + costL ms := rfl
        rw [hcost] at hQ hE
        generalize hL : rows.length * (n + 1) = L at hQ hE
        generalize hT : 2 ^ height = T at hQ hE
        have hm : ∀ l ∈ (rows.map (saltedRow k n)).zip (opened ts.length rows.length ms),
            ∀ θ, (l.1.rest θ).length = n := by
          intro l hl θ
          obtain ⟨r', hr'⟩ := List.mem_map.mp (List.of_mem_zip hl).1
          rw [← hr'.2]
          exact saltedRow_rest_length r' (hr r' hr'.1) θ
        have hsalt : ∀ l ∈ (rows.map (saltedRow k n)).zip (opened ts.length rows.length ms),
            ∀ z, Ex l.1.T (fun θ => ind (z = stepInput (startState (8 * (n + 1))) (l.1.c θ)))
              ≤ (1 / (P : ℚ)) ^ 4 := by
          intro l hl z
          obtain ⟨r', hr'⟩ := List.mem_map.mp (List.of_mem_zip hl).1
          rw [← hr'.2]
          exact ex_saltedRow_first hk r' (hr r' hr'.1) _ z
        set ls := (rows.map (saltedRow k n)).zip (opened ts.length rows.length ms)
        set s₀ := startState (8 * (n + 1))
        set TL := fun σss ds => treeThen (execL · ms) σss ts rows height h us ds >>= K
        rw [ex_allSalts_commit, ex_allSalts_commit]
        have hA : ∀ σs, May (saltsC (rows.map (saltedRow k n))) σs →
            (Ex (allSalts ms) fun σss => Ex (((skelWith ((execL (σs :: σss, ts)
              (.commit rows k n height :: ms)).run r) h us >>= K).interp lazyPermutation).run E)
                (fun p => f p.1))
            = Ex (allSalts ms) fun σss =>
                Ex (((shownThen s₀ (TL σss) ls σs).interp lazyPermutation).run E) (fun p => f p.1) :=
          fun σs hσs => ex_runs_congr _ (fun σss => by
            rw [execL_commit σss ts r h us hr hσs, shownThen_bind]) E _
        rw [ex_congr_may _ hA]
        simp only [execH_commit, bind_assoc]
        refine (abs_sub_le _ (Ex (saltsC (rows.map (saltedRow k n))) fun σs =>
          Ex (allSalts ms) fun σss =>
            Ex (((hiddenThen s₀ (TL σss) ls σs).interp lazyPermutation).run E) (fun p => f p.1))
          _).trans ?_
        have hKt : ∀ σss, May (allSalts ms) σss → ∀ ds,
            (TL σss ds).QueryCostAtMost permutationCallCost (2 ^ height + costL ms + QK) := by
          intro σss hσss ds
          refine qc_bind _ _ (qc_levelsC_bind height _ _ fun lv => ?_) hK
          cases us with
          | nil => exact True.intro
          | cons v us => exact qc_map _ _ (qc_execL ms σss _ _ _ _ hfit' hσss)
        have h1 : |(Ex (saltsC (rows.map (saltedRow k n))) fun σs => Ex (allSalts ms) fun σss =>
              Ex (((shownThen s₀ (TL σss) ls σs).interp lazyPermutation).run E) (fun p => f p.1))
            - (Ex (saltsC (rows.map (saltedRow k n))) fun σs => Ex (allSalts ms) fun σss =>
              Ex (((hiddenThen s₀ (TL σss) ls σs).interp lazyPermutation).run E) (fun p => f p.1))|
            ≤ rows.length * shownBound ((1 / (P : ℚ)) ^ 4) M Qmax N := by
          rw [ex_comm (saltsC _), ex_comm (saltsC _)]
          refine abs_ex_sub_le_may _ fun σss hσss => ?_
          have e := ex_shown s₀ (m := n) (Q := 2 ^ height + costL ms + QK) (N := N) hε hf ls
            (TL σss) E hm hsalt (hKt σss hσss) hi (by rw [hls]; omega) (by omega)
          rw [hfst, hls] at e
          refine e.trans (mul_le_mul_of_nonneg_left (shownBound_mono hε hnM ?_ (by omega))
            (Nat.cast_nonneg _))
          omega
        have h2 : |(Ex (saltsC (rows.map (saltedRow k n))) fun σs => Ex (allSalts ms) fun σss =>
              Ex (((hiddenThen s₀ (TL σss) ls σs).interp lazyPermutation).run E) (fun p => f p.1))
            - (Ex (saltsC (rows.map (saltedRow k n))) fun σs => Ex (allSalts ms) fun σss =>
              Ex (((hiddenThen s₀ pure ls σs >>= fun ds =>
                treeThen (execH · ms) σss ts rows height h us ds >>= K).interp
                  lazyPermutation).run E) (fun p => f p.1))|
            ≤ leavesOf ms * shownBound ((1 / (P : ℚ)) ^ 4) M Qmax N := by
          refine abs_ex_sub_le_of _ fun σs => ?_
          rw [ex_runs_congr _ (fun σss => hiddenThen_bind s₀ (TL σss) ls σs)]
          simp only [ex_run_bind]
          rw [ex_comm (allSalts ms), ex_comm (allSalts ms)]
          refine abs_ex_sub_le_may _ fun p hp => ?_
          have hq1 := qc_hiddenThen s₀ ls σs pure hm (Q := 0) (fun _ => trivial)
          rw [hls, Nat.add_zero, hL] at hq1
          have hl1 := runs_length _ hq1 hp
          have hi1 := runs_inj _ hq1 hp hi (by omega)
          simp only [TL, treeThen, bind_assoc, ex_run_bind]
          rw [ex_comm (allSalts ms), ex_comm (allSalts ms)]
          refine abs_ex_sub_le_may _ fun p2 hp2 => ?_
          have hq2 := qc_levelsC height (p.1.map fun d => List.ofFn d.1)
          rw [hT] at hq2
          have hl2 := runs_length _ hq2 hp2
          have hi2 := runs_inj _ hq2 hp2 hi1 (by omega)
          simp only [← ex_run_bind]
          exact ex_afterTree (mul_nonneg (Nat.cast_nonneg _) hB)
            (fun ts r h us E K hK hi hE => ih ts r h us E K hK hfit' (by omega) hi hE)
            _ _ h us p2.2 K hK hi2 (by omega)
        refine (add_le_add h1 h2).trans (le_of_eq ?_)
        simp only [leavesOf, Nat.cast_add]
        ring
      | _ => exact absurd hx id
    · have hfit' : Fits M ms := by cases x <;> first | exact hfit | exact absurd trivial hx
      have hsalts : allSalts (x :: ms) = allSalts ms := by
        cases x <;> first | rfl | exact absurd trivial hx
      have hc : costL (x :: ms) = costL ms := by cases x <;> first | rfl | exact absurd trivial hx
      have hl : leavesOf (x :: ms) = leavesOf ms := by
        cases x <;> first | rfl | exact absurd trivial hx
      rw [hsalts, hl]
      rw [hc] at hQ hE
      have eL : ∀ σss, skelWith ((execL (σss, ts) (x :: ms)).run r) h us
          = skelWith ((moveP ts x >>= fun _ => execL (σss, ts) ms).run r) h us := by
        intro σss
        show skelWith ((stepM _ _ >>= fun s' => execL s' ms).run r) h us = _
        rw [stepM_moveP hx, bind_assoc]
        simp only [pure_bind]
      have eH : ∀ σss, skelWith ((execH (σss, ts) (x :: ms)).run r) h us
          = skelWith ((moveP ts x >>= fun _ => execH (σss, ts) ms).run r) h us := by
        intro σss
        show skelWith ((stepH ms _ _ >>= fun s' => execH s' ms).run r) h us = _
        rw [stepH_stepM hx, stepM_moveP hx, bind_assoc]
        simp only [pure_bind]
      simp only [eL, eH]
      rcases moveP_cases hx ts r h us with hs | ⟨h', st, hg⟩
      · obtain ⟨q, hq⟩ := skelWith_stops_eq hs
        have e1 : ∀ σss, skelWith ((moveP ts x >>= fun _ => execL (σss, ts) ms).run r) h us >>= K
            = K q := fun σss => by rw [hq, pure_bind]
        have e2 : ∀ σss, skelWith ((moveP ts x >>= fun _ => execH (σss, ts) ms).run r) h us >>= K
            = K q := fun σss => by rw [hq, pure_bind]
        rw [ex_runs_congr _ e1, ex_runs_congr _ e2, sub_self, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hB
      · simp only [skelWith_goes_eq hg, bind_assoc, pure_bind]
        exact ih ts (after x r us).1 h' (after x r us).2 E (fun q => K (q.1, st ++ q.2))
          (fun _ => hK _) hfit' hQ hi hE

end LeanVM.Hiding
