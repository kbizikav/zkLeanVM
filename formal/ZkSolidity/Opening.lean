module

public import ZkSolidity.MerkleProof
public import ZkLeanVM.Terminal.Whir

@[expose] public section

/-!
# One compressed batch refines the Lean verifier's `openLeaves`

All paths are produced by the batch walk. The reference verifier checks them
one at a time and uses exactly the same leaves for the folding evaluation.
-/

namespace ZkSolidity.Merkle

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

private def climbStep (hash : Hash) (acc : List F × Nat) (sibling : List F) :
    KM Id (List F × Nat) := do
  let (current, index) := acc
  let next ← if index % 2 = 0 then nodeDigest (hashK hash) current sibling
    else nodeDigest (hashK hash) sibling current
  pure (next, index / 2)

private theorem run_parent (hash : Hash) {l r : List F} (hl : canonical l) (hr : canonical r)
    (s : KState) : runK (nodeDigest (hashK hash) l r) s = some (parentHash hash l r, s) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hr
  rw [nodeDigest, ha, hb, parentHash, ha, hb]
  rfl

private theorem run_climb (hash : Hash) (path : List (List F)) (pos : List F × Nat)
    (hp : path.all canonical) (hc : canonical pos.1) (s : KState) :
    runK (path.foldlM (climbStep hash) pos) s = some (path.foldl (step hash) pos, s) := by
  induction path generalizing pos with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hp
    have good : canonical (step hash pos x).1 := by
      simp only [step]
      split <;> exact canonical_encode _
    have e : runK (climbStep hash pos x) s = some (step hash pos x, s) := by
      unfold climbStep step
      cases pos with
      | mk l i =>
        by_cases even : i % 2 = 0
        · simp only [runK_bind, even, ↓reduceIte, run_parent hash hc hp.1, Option.bind_some,
            runK_pure]
        · simp only [runK_bind, even, ↓reduceIte, run_parent hash hp.1 hc, Option.bind_some,
            runK_pure]
    rw [List.foldlM_cons, runK_bind, e, List.foldl_cons]
    exact ih _ hp.2 good

theorem Reaches.verify {hash : Hash} {w h i : Nat} {p : MerkleOpening} {root : List F}
    (path : Reaches hash w h ⟨i, p⟩ (root, 0)) (hi : i < 2 ^ h)
    (hr : canonical root) (s : KState) :
    runK (verifyPath (hashK hash) root h i p) s = some ((), s) := by
  have len : p.path.length = h := path.steps
  have ds : p.path.all fun x => (decode240 x).isSome := path.digests
  have c : (decode240 root).isSome := hr
  have leaf : runK (leafDigest (hashK hash) p.leafData) s =
      some (leafHash hash p.leafData, s) := rfl
  have walk := run_climb hash p.path (leafHash hash p.leafData, i) path.digests
    (canonical_encode _) s
  have top : p.path.foldl (step hash) (leafHash hash p.leafData, i) = (root, 0) := path.endPoint
  rw [top] at walk
  unfold climbStep at walk
  simp only [verifyPath, runK_bind, len, hi, c, ds, beq_self_eq_true, decide_true,
    Bool.and_true, runK_need, ↓reduceIte, Option.bind_some, leaf, walk]

def foldLeaf (base : Bool) (point : List EF) (p : MerkleOpening) : EF :=
  let leaf := if base then p.leafData.map EF.ofBase else embedEF p.leafData
  evalMultilinearByEvals leaf point

def openBatch (hash : Hash) (root : List F) (height : Nat) (indices : List Nat) (base : Bool)
    (factor : Nat) (point : List EF) : Action (List EF) := fun s => do
  let width := (if base then 1 else 5) * 2 ^ factor
  let (paths, rest) ← (batch hash root width height indices).run s.bytes
  let tr := { s.tr with openings := s.tr.openings ++ paths }
  pure (paths.map (foldLeaf base point), ⟨tr, rest⟩)

theorem next_path (s : KState) (p : MerkleOpening) (tail : List MerkleOpening) :
    runK nextOpening {s with openings := p :: tail} = some (p, {s with openings := tail}) := rfl

private theorem replay {hash : Hash} {root : List F} {height factor : Nat} {base : Bool}
    {paths : List MerkleOpening} {rows : List Row} {indices : List Nat}
    (point : List EF) (s : KState) (tail : List MerkleOpening)
    (pathOrder : indices.mapM (atIndex rows) = some paths)
    (ok : ∀ i ∈ indices, ∀ p, atIndex rows i = some p → i < 2 ^ height ∧
      Reaches hash ((if base then 1 else 5) * 2 ^ factor) height ⟨i,p⟩ (root, 0) ∧ canonical root) :
    runK (openLeaves (hashK hash) root height indices base factor point)
      {s with openings := paths ++ tail} =
      some (paths.map (foldLeaf base point), {s with openings := tail}) := by
  induction indices generalizing paths with
  | nil =>
    rw [List.mapM_nil] at pathOrder
    cases pathOrder
    rfl
  | cons i is ih =>
    rw [List.mapM_cons] at pathOrder
    obtain ⟨p, idx, pathOrder⟩ := Option.bind_eq_some_iff.mp pathOrder
    obtain ⟨ps, rest, pathOrder⟩ := Option.bind_eq_some_iff.mp pathOrder
    cases pathOrder
    obtain ⟨hi, hit, hr⟩ := ok i (by simp) _ idx
    have size : p.leafData.length = (if base then 1 else 5) * 2 ^ factor := hit.size
    have other := ih rest fun j hj => ok j (List.mem_cons_of_mem _ hj)
    unfold openLeaves at other ⊢
    rw [List.mapM_cons]
    simp only [List.cons_append, runK_bind, next_path, Option.bind_some, size,
      beq_self_eq_true, runK_need, ↓reduceIte, hit.verify hi hr, runK_pure, other,
      List.map_cons, foldLeaf]

theorem openBatch_replays (hash : Hash) (root : List F) (height : Nat) (indices : List Nat)
    (base : Bool) (factor : Nat) (point : List EF) :
    Replays (openBatch hash root height indices base factor point)
      (openLeaves (hashK hash) root height indices base factor point) := by
  intro s values t run
  change Option.bind _ _ = _ at run
  obtain ⟨⟨paths, rest⟩, h, ret⟩ := Option.bind_eq_some_iff.mp run
  cases ret
  obtain ⟨_, order, cert⟩ := batch_paths h
  exact ⟨paths, rfl, fun tail => replay point s.tr tail order cert⟩

end ZkSolidity.Merkle
