module

public import LeanVM.Hiding.Unopened

@[expose] public section

/-!
# A prover on a fixed schedule

The proof's shape is public: where the challenges are drawn and how many sponge steps each move
takes. A prover on such a schedule chooses each move from the challenges drawn so far, so its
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

variable (A : List Half → ℕ → Option Move)

/-- The prover on the schedule: at its `i`-th move, `A Rs i`, given the challenges `Rs` drawn so
far; none stops it. -/
def sched : List Slot → List Half → ℕ → Tr
  | [], _, _ => .done
  | .draw :: pat, Rs, i => .draw fun r => sched pat (Rs ++ [r]) i
  | .act _ :: pat, Rs, i =>
    match A Rs i with
    | none => .done
    | some x => .move x (sched pat Rs (i + 1))

/-- Its moves, the challenges `R` given. -/
def schedD : List Slot → List Half → List Half → ℕ → List Move
  | [], _, _, _ => []
  | .draw :: pat, Rs, R, i => schedD pat (Rs ++ [R.headD default]) R.tail i
  | .act _ :: pat, Rs, R, i =>
    match A Rs i with
    | none => []
    | some x => x :: schedD pat Rs R (i + 1)

/-- Each move takes the steps of its slot. -/
def Costs : List Slot → List Half → ℕ → Prop
  | [], _, _ => True
  | .draw :: pat, Rs, i => ∀ r, Costs pat (Rs ++ [r]) i
  | .act c :: pat, Rs, i => (∀ x, A Rs i = some x → x.cost = c) ∧ Costs pat Rs (i + 1)

/-- **A prover on a schedule draws the rates at fixed positions.** -/
theorem straight_sched : ∀ (pat : List Slot) (Rs : List Half) (i : ℕ) (r : Half)
    (us : List PoseidonState), Costs A pat Rs i → costS pat ≤ us.length →
    straight (sched A pat Rs i) r us = schedD A pat Rs (reads pat r us) i
  | [], _, _, _, _, _, _ => rfl
  | .draw :: pat, Rs, i, r, us, hc, hl => by
    simp only [sched, straight, reads, schedD, List.headD_cons, List.tail_cons]
    exact straight_sched pat _ i r us (hc r) (by simpa [costS, Slot.cost] using hl)
  | .act c :: pat, Rs, i, r, us, hc, hl => by
    simp only [sched, reads, schedD]
    cases hA : A Rs i with
    | none => rfl
    | some x =>
      have hx := hc.1 x hA
      simp only [costS, List.map_cons, Slot.cost, List.sum_cons] at hl
      simp only [straight, after_cost x r us (by omega), hx]
      exact congrArg (x :: ·) (straight_sched pat Rs (i + 1) _ _ hc.2
        (by rw [List.length_drop]; simp only [costS]; omega))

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
