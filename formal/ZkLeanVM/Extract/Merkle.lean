module

public import ZkLeanVM.Fs.Experiment
public import ZkLeanVM.Whir.ZkSteps

@[expose] public section

/-!
# Recovering Merkle openings from the prover's log

Search fresh edges in chronological order. A later inverse call may repeat an earlier
output half, but cannot hide the original chain when we take the first match.
-/

namespace ZkLeanVM.Extract.Merkle

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM.Fs

variable {L E : Edges} {iv c v : List F} {steps : List Step} {e : Edge} {s : Sel}

/-- A later inverse call can repeat an earlier output. The first matching edge is decisive. -/
abbrev Index := Sel → List F → Option Edge

def first (L : Edges) : Index := fun s v =>
  L.find? (fun e => decide (s.get e = v))

private theorem indexed (good : NoFail E) (init : IVform iv) (path : Chain E iv c steps e) :
    ∀ s : Sel, first E.reverse s (s.get e) = some e := by
  induction E generalizing steps e with
  | nil => exact absurd path.mem (by simp)
  | cons x es ih =>
    rw [List.reverse_cons]
    rcases chain_cons good init path with old | ⟨rfl, _, fresh, _⟩
    · intro s
      have found := ih good.2.2 old s
      unfold first at *
      rw [List.find?_append, found]
      rfl
    · intro s
      have missed : first es.reverse s (s.get e) = none := by
        apply List.find?_eq_none.mpr
        intro y hy same
        have eq : s.get y = s.get e := of_decide_eq_true same
        exact fresh.2 _ (List.mem_reverse.mp hy) _ (s.get_mem_news e)
          (eq ▸ news_sub_vals (s.get_mem_news y))
      unfold first at *
      rw [List.find?_append, missed]
      simp

abbrev Turn := Sel × Bool

def branchTurn (step : Step) : Turn := (step.sel, step.left)

def plan : Bool → ℕ → ℕ → List Turn
  | _, _, 0 => []
  | start, idx, n + 1 =>
    (if start then .rateY else .dig, decide (idx % 2 = 0)) :: plan false (idx / 2) n

private theorem turns (start : Bool) (idx : ℕ) (sibs : List (List F)) :
    (nodeSteps start idx sibs).map branchTurn = plan start idx sibs.length := by
  induction sibs generalizing start idx with
  | nil => rfl
  | cons s sibs ih => simp [nodeSteps, branchTurn, plan, ih]

private theorem rebuild (start : Bool) (idx n : ℕ) (st : List Step)
    (h : st.map branchTurn = plan start idx n) :
    (st.map Step.chunk).length = n ∧ nodeSteps start idx (st.map Step.chunk) = st := by
  induction n generalizing start idx st with
  | zero =>
    have : st = [] := List.map_eq_nil_iff.mp h
    subst st
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    rcases st with _ | ⟨⟨sel, left, sibling⟩, st⟩
    · simp [plan] at h
    simp only [List.map_cons, plan, List.cons.injEq, branchTurn, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rest⟩ := h
    obtain ⟨length, steps⟩ := ih false (idx / 2) _ rest
    simp [length, nodeSteps, steps]

def side (left : Bool) (e : Edge) : List F :=
  if left then capX e else rateX e

def isInitial (v : List F) : Bool :=
  decide (v = v.headD 0 :: List.replicate 7 0)

private theorem isInitial_iff : isInitial v = true ↔ IVform v := by
  simp only [isInitial, decide_eq_true_eq]
  exact ⟨fun h => ⟨_, h⟩, by rintro ⟨a, rfl⟩; rfl⟩

/-- The sponge absorbs the rightmost block first. -/
structure LeafChunks where
  iv : List F
  last : List F
  preceding : List (List F)

def prepend (e : Edge) (x : LeafChunks) : LeafChunks :=
  { x with preceding := rateX e :: x.preceding }

/-- Follow the path and then the sponge backwards. Each step is one indexed lookup. -/
def walk (get : Index) : ℕ → List Turn → Sel → List F → ℕ × Option LeafChunks
  | 0, _, _, _ => (0, none)
  | n + 1, path, sel, root =>
    match get sel root with
    | none => (1, none)
    | some e =>
      match path with
      | d :: ds =>
        let rest := walk get n ds d.1 (side d.2 e)
        (rest.1 + 1, rest.2)
      | [] =>
        if isInitial (capX e) then (1, some ⟨capX e, rateX e, []⟩)
        else
          let rest := walk get n [] .capY (capX e)
          (rest.1 + 1, rest.2.map (prepend e))

private theorem cost (get : Index) (n : ℕ) (ds : List Turn) :
    (walk get n ds s v).1 ≤ n := by
  induction n generalizing ds s v with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk]
    cases get s v with
    | none => exact Nat.succ_le_succ (Nat.zero_le _)
    | some e =>
      cases ds with
      | cons d ds => exact Nat.succ_le_succ (ih ds)
      | nil =>
        dsimp only
        split
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · exact Nat.succ_le_succ (ih [])

private theorem halves (e : Edge) : e.1.toList = capX e ++ rateX e :=
  (List.take_append_drop 8 e.1.toList).symm

private theorem next_input (e prev : Edge) (d : Turn) (h : d.1.get prev = side d.2 e) :
    e.1.toList = (Step.mk d.1 d.2 (side (!d.2) e)).input prev := by
  rw [halves, Step.input]
  cases dir : d.2 <;> simp [h, dir, side]

private theorem trace {n : ℕ} {ds : List Turn} {rr : List (List F)}
    (ok : (walk (first L) n ds s v).2 = some ⟨iv, c, rr⟩) :
    ∃ e st, s.get e = v ∧ List.map branchTurn st = ds ∧ Chain L iv c (st ++ rr.map absStep) e := by
  induction n generalizing iv c rr ds s v with
  | zero => simp [walk] at ok
  | succ n ih =>
    rw [walk] at ok
    cases found : first L s v with
    | none => simp [found] at ok
    | some e =>
      have entry := List.mem_of_find?_eq_some found
      have eq := of_decide_eq_true (List.find?_some (p := fun x => decide (s.get x = v)) found)
      rw [found] at ok
      cases ds with
      | cons d ds =>
        dsimp only at ok
        obtain ⟨prev, st, link, route, before⟩ := ih ok
        refine ⟨e, ⟨d.1, d.2, side (!d.2) e⟩ :: st, eq, ?_, ?_⟩
        · rw [List.map_cons, route]; rfl
        · exact .step before entry (next_input _ _ d link)
      | nil =>
        dsimp only at ok
        split at ok
        · cases ok
          exact ⟨e, [], eq, rfl, .first entry (halves e)⟩
        · obtain ⟨⟨a, b, rest⟩, accepted, shape⟩ := Option.map_eq_some_iff.mp ok
          simp only [prepend, LeafChunks.mk.injEq] at shape
          obtain ⟨rfl, rfl, rfl⟩ := shape
          obtain ⟨prev, st, link, route, before⟩ := ih accepted
          have : st = [] := List.map_eq_nil_iff.mp route
          subst st
          refine ⟨e, [], eq, rfl, .step before entry ?_⟩
          change e.1.toList = Sel.capY.get prev ++ rateX e
          rw [link, halves e]

private theorem follow {st : Step} {p e : Edge} (h : e.1.toList = st.input p) :
    side st.left e = st.sel.get p := by
  cases b : st.left
  · exact ((input_halves h).2 b).2
  · exact ((input_halves h).1 b).1

private theorem complete (good : NoFail E)
    {n : ℕ} {rr : List (List F)} (init : IVform iv)
    (path : Chain E iv c (steps ++ rr.map absStep) e)
    (len : steps.length + rr.length < n) (s : Sel) :
    (walk (first E.reverse) n (steps.map branchTurn) s (s.get e)).2 = some ⟨iv, c, rr⟩ := by
  induction n generalizing steps e rr s with
  | zero => omega
  | succ n ih =>
    have found := indexed good init path s
    rw [walk, found]
    cases steps with
    | cons st steps =>
      rw [List.cons_append] at path
      cases path with
      | @step _ p _ _ prior _ link =>
        have h := follow link
        simp only [List.map_cons, branchTurn, h]
        exact ih prior (by simp only [List.length_cons] at len; omega) _
    | nil =>
      cases rr with
      | nil =>
        cases path with
        | first _ link =>
          obtain ⟨cap, rate⟩ := capX_of_append link init.length
          simp [cap, rate, isInitial_iff.mpr init]
      | cons x rr =>
        simp only [List.nil_append, List.map_cons] at path
        cases path with
        | @step _ p _ _ prior _ link =>
          obtain ⟨cap, rate⟩ := (input_halves link).1 rfl
          have no : ¬ IVform (capX e) := by
            rw [cap]
            exact ((chain_sane good init prior).1 _ (Sel.get_mem_news _ _)).1
          have rest := ih (steps := []) (rr := rr) prior (by simpa using len) Sel.capY
          have hcap : capX e = Sel.capY.get p := cap
          have hrate : rateX e = x := rate
          have empty : isInitial (capX e) = false := Bool.eq_false_iff.mpr (mt isInitial_iff.mp no)
          simp only [List.map_nil, empty, Bool.false_eq_true, ↓reduceIte] at rest ⊢
          rw [hcap, rest]
          simp [prepend, hrate]

private theorem widths (init : IVform iv) (ch : Chain E iv c steps e) :
    c.length = 8 ∧ ∀ t ∈ steps, t.chunk.length = 8 := by
  induction ch with
  | first _ h =>
    have len := congrArg List.length h
    simp only [Vector.length_toList, List.length_append, init.length] at len
    exact ⟨by omega, by simp⟩
  | @step xs p e st _ _ h ih =>
    refine ⟨ih.1, List.forall_mem_cons.mpr ⟨?_, ih.2⟩⟩
    have len := congrArg List.length h
    unfold Step.input at len
    split at len <;> simp only [Vector.length_toList, List.length_append, Sel.get_length] at len <;>
      omega

private theorem unchunk (chunks : List (List F)) (h : ∀ x ∈ chunks, x.length = 8) :
    chunks8 chunks.flatten = chunks := by
  induction chunks with
  | nil => rw [chunks8]; rfl
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp h
    rw [List.flatten_cons, chunks8]
    cases xs with
    | nil => simp [hx, rate, List.isEmpty_iff, show x ≠ [] from by intro eq; simp [eq] at hx]
    | cons y ys =>
      have hy := hs y List.mem_cons_self
      have long : ¬ (x ++ (y :: ys).flatten).length ≤ rate := by
        simp [List.flatten_cons, hx, hy, rate]
      rw [dite_eq_right long, rate, List.take_left' hx, List.drop_left' hx, ih hs]

def finish (x : LeafChunks) : Option (List F) :=
  if x.iv = leafIv (x.last :: x.preceding.reverse) then
    some (x.preceding ++ [x.last]).flatten
  else none

def rootSelector (height : ℕ) : Sel :=
  if height = 0 then .rateY else .dig

private theorem rootSelector_eq (height : ℕ) (e : Edge) :
    (rootSelector height).get e = if height = 0 then rateY e else dig e := by
  unfold rootSelector
  split <;> rfl

/-- Ignore paths which cannot contain even one leaf block within the supplied fuel. -/
def read (get : Index) (fuel : ℕ) (root : List F) (height idx : ℕ) : ℕ × Option (List F) :=
  if height < fuel then
    let x := walk get fuel (plan true idx height).reverse (rootSelector height) root
    (x.1, x.2.bind finish)
  else (0, none)

theorem lookups (get : Index) (fuel : ℕ) (root : List F) (height idx : ℕ) :
    (read get fuel root height idx).1 ≤ fuel := by
  unfold read
  split
  · exact cost _ _ _
  · exact Nat.zero_le _

variable {height idx fuel : ℕ} {root leaf : List F}

theorem sound (found : (read (first L) fuel root height idx).2 = some leaf) :
    PathIn L root height idx leaf := by
  unfold read at found
  split at found
  swap
  · contradiction
  obtain ⟨⟨iv, c, rr⟩, ok, done⟩ := Option.bind_eq_some_iff.mp found
  unfold finish at done
  split at done
  swap
  · contradiction
  next init =>
    dsimp only at init
    subst iv
    cases done
    obtain ⟨e, st, val, route, path⟩ := trace ok
    obtain ⟨len, node⟩ := rebuild true idx height st.reverse (by rw [List.map_reverse, route,
      List.reverse_reverse])
    obtain ⟨hc, rest⟩ := widths (leafIv_form _) path
    have shape : (chunks8 (rr ++ [c]).flatten).reverse = c :: rr.reverse := by
      rw [unchunk]
      · simp
      · intro x hx
        rcases List.mem_append.mp hx with present | last
        · exact rest (absStep x) (List.mem_append_right _ (List.mem_map_of_mem present))
        · obtain rfl := List.mem_singleton.mp last
          exact hc
    refine ⟨c, rr.reverse, _, e, shape, len, ?_, ?_⟩
    · rw [shape, leafSteps, node, List.reverse_reverse, List.reverse_reverse]
      exact path
    · rw [← rootSelector_eq]; exact val.symm

private theorem found (good : NoFail E) (path : PathIn E root height idx leaf)
    (fits : height + leaf.length / 8 ≤ fuel) :
    (read (first E.reverse) fuel root height idx).2 = some leaf := by
  obtain ⟨c, rest, sibs, e, chunks, len, chain, val⟩ := path
  have init := leafIv_form (chunks8 leaf).reverse
  obtain ⟨hc, hr⟩ := widths init chain
  have size : leaf.length = (rest.length + 1) * 8 := by
    have h := congrArg List.reverse chunks
    simp only [List.reverse_reverse, List.reverse_cons] at h
    have all : ∀ x ∈ chunks8 leaf, x.length = 8 := by
      rw [h]
      intro x hx
      rcases List.mem_append.mp hx with mem | last
      · exact hr (absStep x) (List.mem_append_right _ (List.mem_map_of_mem mem))
      · obtain rfl := List.mem_singleton.mp last
        exact hc
    conv => lhs; rw [← chunks8_flatten leaf, List.length_flatten,
      List.map_eq_replicate_iff.mpr all, List.sum_replicate, smul_eq_mul, h]
    simp
  have walk_ok := complete good (n := fuel) init chain
    (by simp only [List.length_reverse, nodeSteps_length, len]; omega) (rootSelector height)
  rw [List.map_reverse, turns, len, rootSelector_eq, ← val] at walk_ok
  have short : height < fuel := by omega
  have shape := congrArg List.reverse chunks
  simp only [List.reverse_reverse, List.reverse_cons] at shape
  rw [read, ite_eq_left short]
  dsimp only
  rw [walk_ok]
  simp only [Option.bind_some, finish, List.reverse_reverse, chunks, ↓reduceIte]
  rw [← shape, chunks8_flatten]

def wordAtWidth (get : Index) (root : List F) (cells : ℕ) : Word :=
  fun h i => (read get (h + cells / 8) root h i).2

def word (get : Index) (root : List F) (width : ℕ) : Word :=
  wordAtWidth get root (leafWidth width)

private theorem at_width {α : Type} (good : NoFail E) (root : List F) (h j cells : ℕ)
    (consume : Option (List F) → α)
    (wrong : ∀ l : List F, l.length ≠ cells → consume (some l) = consume none) :
    consume (wordAtWidth (first E.reverse) root cells h j) = consume (wordIn E root h j) := by
  unfold wordAtWidth
  cases hit : (read (first E.reverse) (h + cells / 8) root h j).2 with
  | some leaf =>
    rw [wordIn_eq_some good ((sound hit).mono fun _ h => List.mem_reverse.mp h)]
  | none =>
    cases eq : wordIn E root h j with
    | none => rfl
    | some leaf =>
      refine (wrong leaf fun len => ?_).symm
      have path : PathIn E root h j leaf := by
        unfold wordIn at eq
        split at eq
        · next existsPath => cases eq; exact Classical.epsilon_spec existsPath
        · contradiction
      have ok := found good path (fuel := h + cells / 8) (by rw [len])
      rw [ok] at hit
      contradiction

open ZkLeanVM.Whir

theorem table_eq (good : NoFail E) (root : List F) (h width : ℕ) :
    zkTable (word (first E.reverse) root width) h width true =
      zkTable (wordIn E root) h width true := by
  funext j
  exact at_width good root h j (leafWidth width)
    (fun xs => zkTable (fun _ _ => xs) h width true j)
    (fun l ne => by simp [zkTable, zkRow, ne])

theorem plain_table_eq (good : NoFail E) (root : List F) (h s : ℕ) :
    tableOf (wordAtWidth (first E.reverse) root (2 ^ s)) h true s =
      tableOf (wordIn E root) h true s := by
  funext j
  exact at_width good root h j (2 ^ s)
    (fun xs => tableOf (fun _ _ => xs) h true s j)
    (fun l ne => by simp [tableOf, leafOf, ne])

end ZkLeanVM.Extract.Merkle
