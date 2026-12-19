module

public import ZkSolidity.Merkle

@[expose] public section

/-!
# Paths certified by the frontier walk

The invariant refers to every descendant of a frontier entry. It does not
require sorting or a one-to-one correspondence between queries and leaves.
-/

namespace ZkSolidity.Merkle

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

def canonical (d : List F) : Bool := (decode240 d).isSome

theorem canonical_encode (bytes : Bytes) : canonical (encode240 bytes) = true := by
  have len : (encode240 bytes).length = 8 := by
    rw [encode240, show List.range 2 = [0, 1] from rfl]
    simp
  have bounds : (encode240 bytes).all fun x => x.val < 2 ^ 30 := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide)))
  unfold canonical decode240
  rw [ite_eq_left (by simp [len, bounds])]
  rfl

structure Reaches (hash : Hash) (width depth : Nat) (r : Row) (top : List F × Nat) : Prop where
  size : r.opening.leafData.length = width
  steps : r.opening.path.length = depth
  digests : r.opening.path.all canonical = true
  endPoint : r.opening.path.foldl (step hash)
    (leafHash hash r.opening.leafData, r.index) = top

structure Valid (hash : Hash) (width depth : Nat) (n : Node) : Prop where
  root : canonical n.digest = true
  descendants : ∀ r ∈ n.rows, Reaches hash width depth r (n.digest, n.key)

variable {hash : Hash} {w d : Nat} {a b : Node}

theorem Reaches.extend {r : Row} {p : List F × Nat} {s : List F}
    (h : Reaches hash w d r p) (hs : canonical s = true) :
    Reaches hash w (d + 1) (Merkle.extend s r) (step hash p s) := by
  refine ⟨h.size, ?_, ?_, ?_⟩
  · simp [Merkle.extend, h.steps]
  · simp [Merkle.extend, h.digests, hs]
  · simp [Merkle.extend, List.foldl_append, h.endPoint]

theorem Valid.pair (ha : Valid hash w d a) (hb : Valid hash w d b)
    (adjacent : siblings a b) : Valid hash w (d + 1) (Merkle.pair hash a b) := by
  simp only [siblings, Merkle.adjacent, Bool.and_eq_true, beq_iff_eq] at adjacent
  have right : b.key % 2 ≠ 0 := by omega
  have same : b.key / 2 = a.key / 2 := by omega
  refine ⟨canonical_encode _, fun r hr => ?_⟩
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨r, hr₀, rfl⟩ := List.mem_map.mp h
    simpa only [step, Merkle.pair, adjacent.1, ↓reduceIte] using
      (ha.descendants r hr₀).extend hb.root
  · obtain ⟨r, hr₀, rfl⟩ := List.mem_map.mp h
    simpa only [step, Merkle.pair, right, same, ↓reduceIte] using
      (hb.descendants r hr₀).extend ha.root

theorem Valid.alone {sib : List F} (ha : Valid hash w d a) (hs : canonical sib) :
    Valid hash w (d + 1) (Merkle.alone hash a sib) := by
  constructor
  · simp only [Merkle.alone, step]
    split <;> exact canonical_encode _
  · intro r hr
    obtain ⟨r, hr₀, rfl⟩ := List.mem_map.mp hr
    exact (ha.descendants r hr₀).extend hs

theorem readSibling_canonical {s t : Bytes} {sib : List F}
    (h : readSibling.run s = some (sib, t)) : canonical sib := by
  change (if _ then _ else _) = _ at h
  split at h
  · cases h
    exact canonical_encode _
  · cases h

theorem read_bind {α β : Type} {x : Reader α} {f : α → Reader β}
    {s t : Bytes} {y : β} (h : (x >>= f).run s = some (y, t)) :
    ∃ v u, x.run s = some (v, u) ∧ (f v).run u = some (y, t) := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨v, u⟩, hx, hf⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨v, u, hx, hf⟩

theorem read_map {α β : Type} {x : α → Reader β} {xs : List α} {ys : List β} {s t : Bytes}
    (h : (xs.mapM x).run s = some (ys, t)) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ a ∈ xs, ∃ r r', (x a).run r = some (y, r') := by
  induction xs generalizing ys s with
  | nil =>
    rw [List.mapM_nil, StateT.run_pure] at h
    cases h
    simp
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, u, hv, h⟩ := read_bind h
    obtain ⟨vs, u', hvs, h⟩ := read_bind h
    rw [StateT.run_pure] at h
    cases h
    obtain ⟨len, mem⟩ := ih hvs
    refine ⟨by simp [len], fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, by simp, s, u, hv⟩
    obtain ⟨a', ha', he⟩ := mem _ hy
    exact ⟨a', List.mem_cons_of_mem _ ha', he⟩

theorem validRows {ks : List Nat} {ns : List Node} {s t : Bytes}
    (run : (ks.mapM (readRow hash w)).run s = some (ns, t)) :
    ∀ n ∈ ns, Valid hash w 0 n := by
  intro n hn
  obtain ⟨i, _, x, y, h⟩ := (read_map run).2 n hn
  unfold readRow at h
  obtain ⟨xs, z, rd, ret⟩ := read_bind h
  rw [StateT.run_pure] at ret
  cases ret
  refine ⟨canonical_encode _, fun r hr => ?_⟩
  rw [show (node hash i xs).rows = [⟨i, ⟨xs, []⟩⟩] from rfl] at hr
  cases List.mem_singleton.mp hr
  exact ⟨(read_map rd).1.trans List.length_range, rfl, rfl, rfl⟩

theorem validLevel {ns ms : List Node} {s t : Bytes}
    (all : ∀ n ∈ ns, Valid hash w d n)
    (run : (level hash ns).run s = some (ms, t)) :
    ∀ n ∈ ms, Valid hash w (d + 1) n := by
  induction ns using level.induct generalizing ms s with
  | case1 =>
    rw [level, StateT.run_pure] at run
    cases run
    simp
  | case2 a =>
    rw [level] at run
    obtain ⟨sib, r, rd, ret⟩ := read_bind run
    rw [StateT.run_pure] at ret
    cases ret
    intro n hn
    cases List.mem_singleton.mp hn
    exact (all a (by simp)).alone (readSibling_canonical rd)
  | case3 a b ns together ih =>
    rw [level, ite_eq_left together] at run
    obtain ⟨rest, r, rd, ret⟩ := read_bind run
    rw [StateT.run_pure] at ret
    cases ret
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact (all a (by simp)).pair (all b (by simp)) together
    exact ih (fun n h => all n (by simp [h])) rd n hn
  | case4 a b ns separate ih =>
    rw [level, ite_eq_right separate] at run
    obtain ⟨sib, u, hs, run⟩ := read_bind run
    obtain ⟨rest, r, rd, ret⟩ := read_bind run
    rw [StateT.run_pure] at ret
    cases ret
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact (all a (by simp)).alone (readSibling_canonical hs)
    exact ih (fun n h => all n (List.mem_cons_of_mem _ h)) rd n hn

theorem validWalk {ns ms : List Node} {height : Nat} {s t : Bytes}
    (all : ∀ n ∈ ns, Valid hash w d n)
    (run : (walk hash height ns).run s = some (ms, t)) :
    ∀ n ∈ ms, Valid hash w (d + height) n := by
  induction height generalizing ns d s with
  | zero =>
    rw [walk, StateT.run_pure] at run
    cases run
    exact all
  | succ h ih =>
    rw [walk] at run
    obtain ⟨mid, u, rd, run⟩ := read_bind run
    rw [show d + (h + 1) = d + 1 + h by omega]
    exact ih (validLevel all rd) run

theorem read_guard {c : Bool} {α : Type} {p : Reader α} {s t : Bytes} {v : α}
    (h : (do guard c; p).run s = some (v,t)) : c = true ∧ p.run s = some (v,t) := by
  cases c
  · obtain ⟨_, _, bad, _⟩ := read_bind h
    simp only [guard, Bool.false_eq_true, ↓reduceIte, StateT.run_failure] at bad
    cases bad
  · exact ⟨rfl, h⟩

/-- A successful call gives every requested path, in request order. -/
theorem batch_paths {root : List F} {queries : List Nat} {paths : List MerkleOpening}
    {height : Nat} {s t : Bytes} (run : (batch hash root w height queries).run s = some (paths,t)) :
    ∃ rows, queries.mapM (atIndex rows) = some paths ∧
      ∀ i ∈ queries, ∀ p, atIndex rows i = some p →
        i < 2 ^ height ∧ Reaches hash w height ⟨i, p⟩ (root, 0) ∧ canonical root := by
  unfold batch at run
  obtain ⟨rows, _, verified, last⟩ := read_bind run
  unfold rooted at verified
  obtain ⟨pre, run⟩ := read_guard verified
  obtain ⟨ns, r, rd, run⟩ := read_bind run
  obtain ⟨tops, u, hw, run⟩ := read_bind run
  have valid := validWalk (validRows rd) hw
  split at run
  · next top =>
    obtain ⟨ok, run⟩ := read_guard run
    have ht := valid top (by simp)
    simp only [Nat.zero_add] at ht
    rw [StateT.run_pure] at run
    cases run
    split at last
    · next paths' hp =>
      rw [StateT.run_pure] at last
      cases last
      refine ⟨top.rows, hp, ?_⟩
      intro i hi p h
      obtain ⟨r, mem, rfl⟩ := Option.map_eq_some_iff.mp h
      have same := List.find?_some mem
      change (r.index == i) = true at same
      rw [beq_iff_eq] at same
      obtain ⟨h₀, h₁⟩ := Bool.and_eq_true _ _ |>.mp ok
      rw [← Digest.eq_of_same h₁, ← beq_iff_eq.mp h₀]
      refine ⟨of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp pre).2 _ hi),
        ?_, ht.root⟩
      rw [← same]
      exact ht.descendants r (List.mem_of_find?_eq_some mem)
    · rw [StateT.run_failure] at last
      cases last
  · rw [StateT.run_failure] at run
    cases run

end ZkSolidity.Merkle
