module

public import LeanVM.Hiding.Seg

@[expose] public section

/-!
# The shapes of the trees of a line of moves

With the rows put in apart (`withRows`), what the salts, the calls and the leaves of a line of
moves are depends only on its trees' shapes: each tree's salt length, leaf length and height.
-/

namespace LeanVM.Hiding

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

/-- A tree's shape: salt length `k`, leaves of `8 (n + 1)` elements, height. -/
abbrev Shape := ℕ × ℕ × ℕ

/-- The shapes of the trees of the moves. -/
def trees : List Move → List Shape
  | [] => []
  | .commit _ k n h :: ms => (k, n, h) :: trees ms
  | _ :: ms => trees ms

theorem trees_append : ∀ ms ms' : List Move, trees (ms ++ ms') = trees ms ++ trees ms'
  | [], _ => rfl
  | .commit .. :: ms, ms' => by simp [trees, trees_append ms ms']
  | .send _ :: ms, ms' => by simp [trees, trees_append ms ms']
  | .dup :: ms, ms' => by simp [trees, trees_append ms ms']
  | .grind _ :: ms, ms' => by simp [trees, trees_append ms ms']
  | .reveal .. :: ms, ms' => by simp [trees, trees_append ms ms']

/-- The salts of trees of these shapes. -/
noncomputable def saltsOf : List Shape → Coins (List (List (List F)))
  | [] => pure []
  | (k, n, h) :: ts => saltsC ((List.replicate (2 ^ h) []).map (saltedRow k n)) >>= fun σs =>
      saltsOf ts >>= fun σss => pure (σs :: σss)

theorem saltsC_saltedRow (k n : ℕ) : ∀ rows rows' : List (List F), rows.length = rows'.length →
    saltsC (rows.map (saltedRow k n)) = saltsC (rows'.map (saltedRow k n))
  | [], [], _ => rfl
  | _ :: rows, _ :: rows', h => by
    simp only [List.map_cons, saltsC, saltsC_saltedRow k n rows rows' (by simpa using h)]
    rfl

theorem allSalts_withRows (A : ℕ → List (List F)) :
    ∀ (c : ℕ) (ms : List Move), allSalts (withRows A c ms) = saltsOf (trees ms)
  | _, [] => rfl
  | c, .commit _ k n h :: ms => by
    simp only [withRows, allSalts, trees, saltsOf, allSalts_withRows A (c + 1) ms]
    rw [saltsC_saltedRow k n _ (List.replicate (2 ^ h) []) (by simp [fitRows])]
  | c, .send _ :: ms => allSalts_withRows A c ms
  | c, .dup :: ms => allSalts_withRows A c ms
  | c, .grind _ :: ms => allSalts_withRows A c ms
  | c, .reveal .. :: ms => allSalts_withRows A c ms

theorem saltsOf_append : ∀ ts ts' : List Shape,
    saltsOf (ts ++ ts') = saltsOf ts >>= fun a => saltsOf ts' >>= fun b => pure (a ++ b)
  | [], ts' => by simp [saltsOf]
  | (k, n, h) :: ts, ts' => by
    simp only [List.cons_append, saltsOf, saltsOf_append ts ts', bind_assoc, pure_bind,
      List.cons_append]

/-- The leaves of trees of these shapes. -/
def leavesOfShapes (ts : List Shape) : ℕ := (ts.map fun t => 2 ^ t.2.2).sum

/-- The calls of trees of these shapes. -/
def costOfShapes (ts : List Shape) : ℕ := (ts.map fun t => 2 ^ t.2.2 * (t.2.1 + 1) + 2 ^ t.2.2).sum

theorem leavesOf_withRows (A : ℕ → List (List F)) :
    ∀ (c : ℕ) (ms : List Move), leavesOf (withRows A c ms) = leavesOfShapes (trees ms)
  | _, [] => rfl
  | c, .commit _ k n h :: ms => by
    simp [withRows, leavesOf, trees, leavesOfShapes, fitRows, leavesOf_withRows A (c + 1) ms]
  | c, .send _ :: ms => by simpa [withRows, leavesOf, trees] using leavesOf_withRows A c ms
  | c, .dup :: ms => by simpa [withRows, leavesOf, trees] using leavesOf_withRows A c ms
  | c, .grind _ :: ms => by simpa [withRows, leavesOf, trees] using leavesOf_withRows A c ms
  | c, .reveal .. :: ms => by simpa [withRows, leavesOf, trees] using leavesOf_withRows A c ms

theorem costL_withRows (A : ℕ → List (List F)) :
    ∀ (c : ℕ) (ms : List Move), costL (withRows A c ms) = costOfShapes (trees ms)
  | _, [] => rfl
  | c, .commit _ k n h :: ms => by
    simp [withRows, costL, trees, costOfShapes, fitRows, costL_withRows A (c + 1) ms]
  | c, .send _ :: ms => by simpa [withRows, costL, trees] using costL_withRows A c ms
  | c, .dup :: ms => by simpa [withRows, costL, trees] using costL_withRows A c ms
  | c, .grind _ :: ms => by simpa [withRows, costL, trees] using costL_withRows A c ms
  | c, .reveal .. :: ms => by simpa [withRows, costL, trees] using costL_withRows A c ms

/-- Trees salted by at least four elements, their leaves at most `8 (M + 1)` long. -/
def ShapesFit (M : ℕ) (ts : List Shape) : Prop := ∀ t ∈ ts, 4 ≤ t.1 ∧ t.2.1 ≤ M ∧ t.1 ≤ 8 * (t.2.1 + 1)

theorem fits_withRows (A : ℕ → List (List F)) {M : ℕ} :
    ∀ (c : ℕ) (ms : List Move), ShapesFit M (trees ms) → Fits M (withRows A c ms)
  | _, [], _ => trivial
  | c, .commit _ k n h :: ms, hf => by
    have ht := hf (k, n, h) (by simp [trees])
    refine ⟨⟨ht.1, ht.2.1, fun r hr => ?_⟩, fits_withRows A (c + 1) ms fun t h => hf t (by simp [trees, h])⟩
    simp only [fitRows, List.mem_map, List.mem_range] at hr
    obtain ⟨j, -, rfl⟩ := hr
    rw [fitTo_length]; have := ht.2.2; simp only at this; omega
  | c, .send _ :: ms, hf => fits_withRows A c ms hf
  | c, .dup :: ms, hf => fits_withRows A c ms hf
  | c, .grind _ :: ms, hf => fits_withRows A c ms hf
  | c, .reveal .. :: ms, hf => fits_withRows A c ms hf

/-- A segment whose moves have the trees `ts`, whatever the challenges. -/
def HasTrees {α : Type} (s : Seg α) (ts : List Shape) : Prop := ∀ R, trees (s.mv R) = ts

theorem HasTrees.bind {α β : Type} {s : Seg α} {f : α → Seg β} {ts ts' : List Shape}
    (hs : HasTrees s ts) (hf : ∀ a, HasTrees (f a) ts') : HasTrees (s.bind f) (ts ++ ts') :=
  fun R => by simp only [Seg.bind, trees_append]; rw [hs, hf]

/-- `HasTrees.bind`, the trees written as wanted. -/
theorem HasTrees.then {α β : Type} {s : Seg α} {f : α → Seg β} {ts ts' us : List Shape}
    (hs : HasTrees s ts) (hf : ∀ a, HasTrees (f a) ts') (e : ts ++ ts' = us := by simp) :
    HasTrees (s.bind f) us := e ▸ hs.bind hf

/-- `HasTrees.bind` after a segment with no trees. -/
theorem HasTrees.skip {α β : Type} {s : Seg α} {f : α → Seg β} {ts : List Shape}
    (hs : HasTrees s []) (hf : ∀ a, HasTrees (f a) ts) : HasTrees (s.bind f) ts := hs.bind hf

/-- `HasTrees.bind` after a segment of one tree. -/
theorem HasTrees.cons {α β : Type} {s : Seg α} {f : α → Seg β} {t : Shape} {ts : List Shape}
    (hs : HasTrees s [t]) (hf : ∀ a, HasTrees (f a) ts) : HasTrees (s.bind f) (t :: ts) := hs.bind hf

theorem hasTrees_ret {α : Type} (a : α) : HasTrees (Seg.ret a) [] := fun _ => rfl

theorem hasTrees_act {x : Move} (hx : ¬ x.IsTree) : HasTrees (Seg.act x) [] := fun _ => by
  cases x <;> first | rfl | exact absurd trivial hx

theorem hasTrees_send (n : ℕ) (m : List F) : HasTrees (Seg.send n m) [] := fun _ => rfl

end LeanVM.Hiding
