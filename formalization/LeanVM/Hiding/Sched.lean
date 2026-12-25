module

public import LeanVM.Hiding.Unopened

@[expose] public section

/-!
# A prover on a fixed schedule

The proof's shape is public: where the challenges are drawn and how many sponge steps each move
takes. A prover on such a schedule is a tree of moves that draws where the schedule draws, so its
challenges are the rates at fixed positions of the states, whatever it sends.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

/-- A place of the schedule: a move taking `cost` sponge steps, or a challenge drawn. -/
inductive Slot
  | act (cost : ℕ)
  | draw

/-- The sponge steps of a move. -/
def Move.cost : Move → ℕ
  | .send m => (chunks8 m).length
  | .dup => 1
  | .grind bits => if bits = 0 then 0 else P + 1
  | .commit .. => 1
  | .reveal .. => 0

theorem after_cost (x : Move) (r : Half) (us : List PoseidonState) (h : x.cost ≤ us.length) :
    after x r us = (lastRate r (us.take x.cost), us.drop x.cost) := by
  cases x with
  | send m => rfl
  | dup =>
    obtain ⟨v, us, rfl⟩ := List.exists_cons_of_length_pos (show 0 < us.length by simp only [Move.cost] at h; omega)
    rfl
  | grind bits =>
    by_cases hb : bits = 0
    · simp [after, Move.cost, hb, lastRate]
    · simp only [Move.cost, hb, ↓reduceIte] at h ⊢
      obtain ⟨v, us', hv⟩ := List.exists_cons_of_length_pos
        (show 0 < (us.drop P).length by rw [List.length_drop]; omega)
      have hP : us.take (P + 1) = us.take P ++ [v] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        have : us[P]'(by omega) = v := by
          have := congrArg List.head? hv
          rwa [List.head?_drop, List.getElem?_eq_getElem (by omega), List.head?_cons,
            Option.some.injEq] at this
        rw [this]
        rfl
      simp only [after, hb, ↓reduceIte, hv, hP, lastRate_append]
      rw [← List.drop_drop, hv, List.drop_one, List.tail_cons]
  | commit rows k n height =>
    obtain ⟨v, us, rfl⟩ := List.exists_cons_of_length_pos (show 0 < us.length by simp only [Move.cost] at h; omega)
    rfl
  | reveal i j => simp [after, Move.cost, lastRate]

def Slot.cost : Slot → ℕ
  | .act c => c
  | .draw => 0

/-- The sponge steps of a schedule. -/
def costS (pat : List Slot) : ℕ := (pat.map Slot.cost).sum

/-- The challenges drawn on the states `us`, from the rate `r`: at each draw, the current rate. -/
def reads : List Slot → Half → List PoseidonState → List Half
  | [], _, _ => []
  | .draw :: pat, r, us => r :: reads pat r us
  | .act c :: pat, r, us => reads pat (lastRate r (us.take c)) (us.drop c)

/-- A tree of moves follows a schedule: its moves take the steps of their slots, and it draws where
the schedule draws, whatever it is given; it may stop early. -/
def Follows : Tr → List Slot → Prop
  | .done, _ => True
  | .move x k, .act c :: pat => x.cost = c ∧ Follows k pat
  | .draw k, .draw :: pat => ∀ r, Follows (k r) pat
  | _, _ => False

/-- Its moves, the challenges `R` given in order. -/
def flat : Tr → List Half → List Move
  | .done, _ => []
  | .move x k, R => x :: flat k R
  | .draw k, R => flat (k (R.headD default)) R.tail

/-- **A tree on a schedule draws the rates at fixed positions.** -/
theorem straight_follows : ∀ (tr : Tr) (pat : List Slot) (r : Half) (us : List PoseidonState),
    Follows tr pat → costS pat ≤ us.length → straight tr r us = flat tr (reads pat r us)
  | .done, _, _, _, _, _ => rfl
  | .move x k, .act c :: pat, r, us, ⟨hx, hk⟩, hl => by
    simp only [costS, List.map_cons, Slot.cost, List.sum_cons] at hl
    simp only [straight, flat, reads, after_cost x r us (by omega), hx]
    exact congrArg (x :: ·) (straight_follows k pat _ _ hk
      (by rw [List.length_drop]; simp only [costS]; omega))
  | .draw k, .draw :: pat, r, us, hk, hl => by
    simp only [straight, flat, reads, List.headD_cons, List.tail_cons]
    exact straight_follows (k r) pat r us (hk r) (by simpa [costS, Slot.cost] using hl)
  | .move _ _, [], _, _, h, _ => absurd h id
  | .move _ _, .draw :: _, _, _, h, _ => absurd h id
  | .draw _, [], _, _, h, _ => absurd h id
  | .draw _, .act _ :: _, _, _, h, _ => absurd h id

/-! ## A prover given by its moves on all the challenges -/

/-- The draws of a schedule. -/
def draws : List Slot → ℕ
  | [] => 0
  | .draw :: pat => draws pat + 1
  | .act _ :: pat => draws pat

theorem reads_length : ∀ (pat : List Slot) (r : Half) (us : List PoseidonState),
    (reads pat r us).length = draws pat
  | [], _, _ => rfl
  | .draw :: pat, r, us => by simp [reads, draws, reads_length pat r us]
  | .act c :: pat, r, us => by simp [reads, draws, reads_length pat _ _]

/-- Moves on all the challenges that sit on a schedule: each move is fixed by the challenges
drawn before it, takes the steps of its slot, and the moves may stop at a slot only as those
challenges decide. -/
def Causal : List Slot → (List Half → List Move) → Prop
  | [], mv => ∀ R, mv R = []
  | .draw :: pat, mv => ∀ r, Causal pat fun R => mv (r :: R)
  | .act c :: pat, mv => (∀ R, mv R = []) ∨
      ∃ x, x.cost = c ∧ (∀ R, (mv R).head? = some x) ∧ Causal pat fun R => (mv R).tail

/-- The tree that plays such moves, each read from the challenges drawn so far. -/
def build : List Slot → (List Half → List Move) → Tr
  | [], _ => .done
  | .draw :: pat, mv => .draw fun r => build pat fun R => mv (r :: R)
  | .act _ :: pat, mv => match (mv []).head? with
    | none => .done
    | some x => .move x (build pat fun R => (mv R).tail)

/-- **The tree follows the schedule and plays the moves.** -/
theorem build_spec : ∀ (pat : List Slot) (mv : List Half → List Move), Causal pat mv →
    Follows (build pat mv) pat ∧ ∀ R, R.length = draws pat → flat (build pat mv) R = mv R
  | [], mv, h => ⟨trivial, fun R _ => by rw [h R]; rfl⟩
  | .draw :: pat, mv, h => by
    refine ⟨fun r => (build_spec pat _ (h r)).1, fun R hR => ?_⟩
    obtain ⟨r, R, rfl⟩ := List.exists_cons_of_length_pos (show 0 < R.length by rw [hR, draws]; omega)
    exact (build_spec pat _ (h r)).2 R (by simpa [draws] using hR)
  | .act c :: pat, mv, .inl h => by
    simp only [build, h, List.head?_nil]
    exact ⟨trivial, fun R _ => rfl⟩
  | .act c :: pat, mv, .inr ⟨x, hx, hh, hk⟩ => by
    simp only [build, hh]
    refine ⟨⟨hx, (build_spec pat _ hk).1⟩, fun R hR => ?_⟩
    rw [flat, (build_spec pat _ hk).2 R (by simpa [draws] using hR)]
    have := hh R
    cases e : mv R with
    | nil => rw [e] at this; cases this
    | cons y ys => rw [e] at this; cases this; rfl

/-- The moves of a schedule. -/
def acts : List Slot → ℕ
  | [] => 0
  | .draw :: pat => acts pat
  | .act _ :: pat => acts pat + 1

/-- No moves sit on any schedule. -/
theorem causal_nil : ∀ pat : List Slot, Causal pat fun _ => []
  | [] => fun _ => rfl
  | .draw :: pat => fun _ => causal_nil pat
  | .act _ :: _ => .inl fun _ => rfl

/-- **Moves on two schedules in turn**: all the first's moves, then moves that may read the
first's challenges. -/
theorem causal_append {p₂ : List Slot} : ∀ (p₁ : List Slot) (m₁ : List Half → List Move)
    (m₂ : List Half → List Half → List Move), Causal p₁ m₁ → (∀ R, (m₁ R).length = acts p₁) →
    (∀ R₁, Causal p₂ (m₂ R₁)) →
    Causal (p₁ ++ p₂) fun R => m₁ (R.take (draws p₁)) ++ m₂ (R.take (draws p₁)) (R.drop (draws p₁))
  | [], m₁, m₂, h₁, _, h₂ => by
    simp only [draws, List.take_zero, List.drop_zero, List.nil_append, h₁ []]
    exact h₂ []
  | .draw :: p₁, m₁, m₂, h₁, hl, h₂ => fun r => by
    simpa [draws] using causal_append p₁ (fun R => m₁ (r :: R)) (fun R₁ => m₂ (r :: R₁)) (h₁ r)
      (fun R => hl (r :: R)) fun R₁ => h₂ (r :: R₁)
  | .act c :: p₁, m₁, m₂, .inl h, hl, _ => absurd (hl []) (by simp [h, acts])
  | .act c :: p₁, m₁, m₂, .inr ⟨x, hx, hh, hk⟩, hl, h₂ => by
    refine .inr ⟨x, hx, fun R => ?_, ?_⟩
    · cases e : m₁ (R.take (draws p₁)) with
      | nil => simpa [e, acts] using hl (R.take (draws p₁))
      | cons y ys => have := hh (R.take (draws p₁)); simp_all [draws]
    · have := causal_append p₁ (fun R => (m₁ R).tail) m₂ hk
        (fun R => by simp [hl R, acts]) h₂
      refine (congrArg (Causal _) (funext fun R => ?_)).mp this
      cases e : m₁ (R.take (draws p₁)) with
      | nil => simpa [e, acts] using hl (R.take (draws p₁))
      | cons y ys => simp [e, draws]

/-! ## Lines of moves that differ only where nothing is opened -/

/-- Two lines of moves, the same but for the rows of trees at leaves not opened; `c` trees
before them. -/
def Agree : ℕ → List Move → List Move → Prop
  | _, [], [] => True
  | c, .commit rows k n height :: ms, .commit rows' k' n' height' :: ms' =>
    k = k' ∧ n = n' ∧ height = height' ∧ rows.length = rows'.length ∧
      (∀ j, (opened c rows.length ms).getD j false = true → rows.getD j [] = rows'.getD j []) ∧
      Agree (c + 1) ms ms'
  | c, x :: ms, x' :: ms' => x = x' ∧ ¬ x.IsTree ∧ Agree c ms ms'
  | _, _, _ => False

theorem reveals_agree : ∀ (c : ℕ) (ms ms' : List Move), Agree c ms ms' → reveals ms = reveals ms'
  | _, [], [], _ => rfl
  | c, .commit .. :: ms, .commit .. :: ms', h => reveals_agree (c + 1) ms ms' h.2.2.2.2.2
  | c, .commit .. :: _, .send _ :: _, h => absurd trivial h.2.1
  | c, .commit .. :: _, .dup :: _, h => absurd trivial h.2.1
  | c, .commit .. :: _, .grind _ :: _, h => absurd trivial h.2.1
  | c, .commit .. :: _, .reveal _ _ :: _, h => absurd trivial h.2.1
  | c, .send _ :: ms, _ :: ms', h => by
    obtain ⟨rfl, -, h⟩ := h
    exact reveals_agree c ms ms' h
  | c, .dup :: ms, _ :: ms', h => by
    obtain ⟨rfl, -, h⟩ := h
    exact reveals_agree c ms ms' h
  | c, .grind _ :: ms, _ :: ms', h => by
    obtain ⟨rfl, -, h⟩ := h
    exact reveals_agree c ms ms' h
  | c, .reveal i j :: ms, _ :: ms', h => by
    obtain ⟨rfl, -, h⟩ := h
    exact congrArg ((i, j) :: ·) (reveals_agree c ms ms' h)
  | _, [], _ :: _, h => absurd h id
  | _, _ :: _, [], h => by cases ‹Move› <;> exact absurd h id

theorem saltsC_rows (k n : ℕ) : ∀ rows rows' : List (List F), rows.length = rows'.length →
    saltsC (rows.map (saltedRow k n)) = saltsC (rows'.map (saltedRow k n))
  | [], [], _ => rfl
  | _ :: rs, _ :: rs', h => by
    simp only [List.map_cons, saltsC]
    rw [saltsC_rows k n rs rs' (by simpa using h)]
    rfl

theorem allSalts_agree : ∀ (c : ℕ) (ms ms' : List Move), Agree c ms ms' → allSalts ms = allSalts ms'
  | _, [], [], _ => rfl
  | c, .commit rows k n _ :: ms, .commit rows' _ _ _ :: ms', h => by
    obtain ⟨rfl, rfl, rfl, hl, -, h⟩ := h
    simp only [allSalts]
    rw [saltsC_rows k n rows rows' hl, allSalts_agree (c + 1) ms ms' h]
  | c, .commit .. :: _, .send _ :: _, h => absurd trivial h.2.1
  | c, .commit .. :: _, .dup :: _, h => absurd trivial h.2.1
  | c, .commit .. :: _, .grind _ :: _, h => absurd trivial h.2.1
  | c, .commit .. :: _, .reveal _ _ :: _, h => absurd trivial h.2.1
  | c, .send _ :: ms, _ :: ms', h => by
    obtain ⟨rfl, -, h⟩ := h
    exact allSalts_agree c ms ms' h
  | c, .dup :: ms, _ :: ms', h => by
    obtain ⟨rfl, -, h⟩ := h
    exact allSalts_agree c ms ms' h
  | c, .grind _ :: ms, _ :: ms', h => by
    obtain ⟨rfl, -, h⟩ := h
    exact allSalts_agree c ms ms' h
  | c, .reveal _ _ :: ms, _ :: ms', h => by
    obtain ⟨rfl, -, h⟩ := h
    exact allSalts_agree c ms ms' h
  | _, [], _ :: _, h => absurd h id
  | _, _ :: _, [], h => by cases ‹Move› <;> exact absurd h id

theorem hiddenThen_rows {α : Type} (s₀ : PoseidonState) (k n : ℕ) :
    ∀ (rows rows' : List (List F)) (bs : List Bool) (σs : List (List F))
      (K : List (Half × Option (List F)) → Comp α), rows.length = rows'.length →
      (∀ j, bs.getD j false = true → rows.getD j [] = rows'.getD j []) →
      hiddenThen s₀ K ((rows.map (saltedRow k n)).zip bs) σs
        = hiddenThen s₀ K ((rows'.map (saltedRow k n)).zip bs) σs
  | r :: rs, r' :: rs', true :: bs, σ :: σs, K, hl, hj => by
    have h0 : r = r' := hj 0 rfl
    subst h0
    simp only [List.map_cons, List.zip_cons_cons, hiddenThen]
    congr 1
    funext y
    exact hiddenThen_rows s₀ k n rs rs' bs σs _ (by simpa using hl) fun j hb => hj (j + 1) hb
  | r :: rs, r' :: rs', false :: bs, σ :: σs, K, hl, hj => by
    simp only [List.map_cons, List.zip_cons_cons, hiddenThen]
    congr 1
    funext y
    exact hiddenThen_rows s₀ k n rs rs' bs σs _ (by simpa using hl) fun j hb => hj (j + 1) hb
  | [], [], _, _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, [], _, _, _ => by cases ‹Bool› <;> rfl
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl

theorem execH_commit' {rows : List (List F)} {k n height : ℕ} {ms : List Move}
    (σss : List (List (List F))) (ts : List Tree) (r : Half) (h : List Event)
    (us : List PoseidonState) :
    skelWith ((execH (σss, ts) (.commit rows k n height :: ms)).run r) h us
      = hiddenThen (startState (8 * (n + 1))) pure
          ((rows.map (saltedRow k n)).zip (opened ts.length rows.length ms)) (σss.headD [])
        >>= treeThen (execH · ms) σss.tail ts rows height h us := by
  show skelWith ((stepH ms _ _ >>= fun s' => execH s' ms).run r) h us = _
  simp only [stepH]
  rw [skelWith_lift_absorb]
  simp only [commitH, bind_assoc, pure_bind]
  rfl

theorem execH_other {x : Move} (hx : ¬ x.IsTree) {ms : List Move} {σss : List (List (List F))}
    {ts ts' : List Tree} {ms' : List Move} {r : Half} {h : List Event} {us : List PoseidonState}
    (hm : moveP ts x = moveP ts' x)
    (ih : ∀ h', skelWith ((execH (σss, ts) ms).run (after x r us).1) h' (after x r us).2
      = skelWith ((execH (σss, ts') ms').run (after x r us).1) h' (after x r us).2) :
    skelWith ((execH (σss, ts) (x :: ms)).run r) h us
      = skelWith ((execH (σss, ts') (x :: ms')).run r) h us := by
  show skelWith ((stepH ms _ _ >>= fun s' => execH s' ms).run r) h us
    = skelWith ((stepH ms' _ _ >>= fun s' => execH s' ms').run r) h us
  rw [stepH_stepM hx, stepH_stepM hx, stepM_moveP hx, stepM_moveP hx, bind_assoc, bind_assoc]
  simp only [pure_bind]
  exact skelWith_moveP_congr hx hm ih

/-- **The hidden run reads a tree's rows only where it is opened.** -/
theorem skelWith_execH_agree : ∀ (ms ms' : List Move) (σss : List (List (List F)))
    (ts ts' : List Tree) (r : Half) (h : List Event) (us : List PoseidonState),
    Agree ts.length ms ms' → ts.length = ts'.length →
    (∀ ij ∈ reveals ms, (ts.getD ij.1 default).opening ij.2 = (ts'.getD ij.1 default).opening ij.2) →
    skelWith ((execH (σss, ts) ms).run r) h us = skelWith ((execH (σss, ts') ms').run r) h us
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | .commit rows k n height :: ms, .commit rows' k' n' height' :: ms', σss, ts, ts', r, h, us,
      ha, hl, ho => by
    obtain ⟨rfl, rfl, rfl, hrl, hrows, ha⟩ := ha
    have hop : opened ts.length rows.length ms = opened ts.length rows'.length ms' := by
      simp only [opened, hrl, reveals_agree _ ms ms' ha]
    rw [execH_commit', execH_commit', ← hl, ← hop, hiddenThen_rows _ k n rows rows' _ _ _ hrl hrows]
    congr 1
    funext ds
    simp only [treeThen]
    congr 1
    funext levels
    cases us with
    | nil => rfl
    | cons v us =>
      simp only [afterTree, treeOf, Tree.root]
      congr 1
      refine skelWith_execH_agree ms ms' σss.tail _ _ _ _ us (by simpa using ha) (by simp [hl])
        fun ij hij => ?_
      rw [getD_append_singleton, getD_append_singleton, ← hl]
      split
      · exact ho ij hij
      · split
        · next _ hi =>
          simp only [Tree.opening, Tree.path]
          congr 2
          by_cases hj : ij.2 < rows.length
          · refine hrows _ ?_
            simp only [opened, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
              Option.map_some, Option.getD_some, decide_eq_true_eq]
            rw [← hi]
            exact hij
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        · rfl
  | .reveal i j :: ms, x' :: ms', σss, ts, ts', r, h, us, ha, hl, ho => by
    obtain ⟨rfl, hx, ha⟩ := ha
    have e := ho (i, j) (List.mem_cons_self ..)
    refine execH_other hx (by
        show cmdT (.note ((ts.getD i default).opening j)) = cmdT (.note ((ts'.getD i default).opening j))
        rw [e])
      fun h' => skelWith_execH_agree ms ms' σss ts ts' _ h' _ ha hl fun ij hij => ?_
    exact ho ij (List.mem_cons_of_mem _ hij)
  | .send m :: ms, x' :: ms', σss, ts, ts', r, h, us, ha, hl, ho => by
    obtain ⟨rfl, hx, ha⟩ := ha
    exact execH_other hx rfl fun h' => skelWith_execH_agree ms ms' σss ts ts' _ h' _ ha hl ho
  | .dup :: ms, x' :: ms', σss, ts, ts', r, h, us, ha, hl, ho => by
    obtain ⟨rfl, hx, ha⟩ := ha
    exact execH_other hx rfl fun h' => skelWith_execH_agree ms ms' σss ts ts' _ h' _ ha hl ho
  | .grind b :: ms, x' :: ms', σss, ts, ts', r, h, us, ha, hl, ho => by
    obtain ⟨rfl, hx, ha⟩ := ha
    exact execH_other hx rfl fun h' => skelWith_execH_agree ms ms' σss ts ts' _ h' _ ha hl ho
  | .commit .. :: _, .send _ :: _, _, _, _, _, _, _, ha, _, _ => absurd trivial ha.2.1
  | .commit .. :: _, .dup :: _, _, _, _, _, _, _, ha, _, _ => absurd trivial ha.2.1
  | .commit .. :: _, .grind _ :: _, _, _, _, _, _, _, ha, _, _ => absurd trivial ha.2.1
  | .commit .. :: _, .reveal _ _ :: _, _, _, _, _, _, _, ha, _, _ => absurd trivial ha.2.1
  | [], _ :: _, _, _, _, _, _, _, ha, _, _ => absurd ha id
  | _ :: _, [], _, _, _, _, _, _, ha, _, _ => by cases ‹Move› <;> exact absurd ha id

end LeanVM.Hiding
