module

public import ZkSolidity.MerkleProof

@[expose] public section

/-!
# The common cursor of the three Merkle frontiers

The sequence of paired and unpaired entries depends only on the keys.  The
hashes in the three columns can be unrelated.  Every projection reads the
same number of bytes and preserves exactly the list of descendant indices.
-/

namespace ZkSolidity.Merkle

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal

structure Consumed (s t : Bytes) (n : Nat) : Prop where
  room : n ≤ s.length
  rest : t = s.drop n

theorem Consumed.trans {s t u : Bytes} {m n : Nat}
    (h : Consumed s t m) (g : Consumed t u n) : Consumed s u (m+n) := by
  have hn := g.room
  rw [h.rest, List.length_drop] at hn
  exact ⟨by have := h.room; omega, by rw [g.rest, h.rest, List.drop_drop]⟩

theorem Consumed.length {s t : Bytes} {m : Nat} (h : Consumed s t m) :
    t.length + m = s.length := by rw [h.rest, List.length_drop, Nat.sub_add_cancel h.room]

private theorem consumed_zero (s : Bytes) : Consumed s s 0 := ⟨Nat.zero_le _, rfl⟩

private theorem read_four {s t : Bytes} {x : F} (run : readField.run s = some (x,t)) :
    Consumed s t 4 := by
  match s with
  | _ :: _ :: _ :: _ :: _ =>
    simp only [StateT.run, readField] at run
    split at run
    · cases run
      exact ⟨by simp, rfl⟩
    · cases run
  | [] | [_] | [_,_] | [_,_,_] => cases run

private theorem read_thirty {s t : Bytes} {h : List F} (run : readSibling.run s = some (h,t)) :
    Consumed s t 30 := by
  simp only [StateT.run, readSibling] at run
  split at run
  · rename_i hl
    rw [List.length_take] at hl
    cases run
    exact ⟨Nat.le_trans (Nat.le_of_eq (beq_iff_eq.mp hl).symm) (Nat.min_le_right _ _), rfl⟩
  · cases run

private theorem field_bytes {ks : List Nat} {s t : Bytes} {xs : List F}
    (run : (ks.mapM (fun _ => readField)).run s = some (xs,t)) : Consumed s t (ks.length * 4) := by
  induction ks generalizing s xs with
  | nil =>
    rw [List.mapM_nil, StateT.run_pure] at run
    cases run
    exact consumed_zero _
  | cons k ks ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_, u, step, run⟩ := read_bind run
    obtain ⟨_, _, rest, ret⟩ := read_bind run
    rw [StateT.run_pure] at ret
    cases ret
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (read_four step).trans (ih rest)

def descendants (ns : List Node) : List Nat :=
  ns.flatMap fun n => n.rows.map Row.index

variable {hash : Hash} {w h : Nat} {s t : Bytes} {ns ms : List Node}

theorem row_bytes {ks : List Nat} (run : (ks.mapM (readRow hash w)).run s = some (ns,t)) :
    Consumed s t (ks.length * (w*4)) ∧ ns.map Node.key = ks ∧ descendants ns = ks := by
  induction ks generalizing s ns with
  | nil =>
    rw [List.mapM_nil, StateT.run_pure] at run
    cases run
    rw [List.length_nil, Nat.zero_mul]
    exact ⟨consumed_zero _, rfl, rfl⟩
  | cons k ks ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_, u, row, run⟩ := read_bind run
    obtain ⟨_, _, rest, ret⟩ := read_bind run
    rw [StateT.run_pure] at ret
    cases ret
    rw [readRow] at row
    obtain ⟨_, _, fields, ret⟩ := read_bind row
    rw [StateT.run_pure] at ret
    cases ret
    have rd := field_bytes fields
    rw [List.length_range] at rd
    obtain ⟨used, keys, ids⟩ := ih rest
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ⟨rd.trans used, congrArg (k :: ·) keys, congrArg (k :: ·) ids⟩

def nextKeys : List Nat → Nat × List Nat
  | [] => (0, [])
  | [a] => (30, [a / 2])
  | a :: b :: ks =>
    if adjacent a b then
      let (bytes, rest) := nextKeys ks
      (bytes, a / 2 :: rest)
    else
      let (bytes, rest) := nextKeys (b :: ks)
      (30 + bytes, a / 2 :: rest)

def siblingBytes : Nat → List Nat → Nat
  | 0, _ => 0
  | h+1, ks =>
    let (n, next) := nextKeys ks
    n + siblingBytes h next


theorem level_bytes (run : (level hash ns).run s = some (ms,t)) :
    Consumed s t (nextKeys (ns.map Node.key)).1 ∧
    ms.map Node.key = (nextKeys (ns.map Node.key)).2 ∧ descendants ms = descendants ns := by
  induction ns using level.induct generalizing ms s with
  | case1 =>
    rw [level, StateT.run_pure] at run
    cases run
    exact ⟨consumed_zero _, rfl, rfl⟩
  | case2 a =>
    rw [level] at run
    obtain ⟨sib, _, rd, ret⟩ := read_bind run
    rw [StateT.run_pure] at ret
    cases ret
    refine ⟨read_thirty rd, rfl, ?_⟩
    simp [descendants, alone, List.map_map, Function.comp_def, extend]
  | case3 a b ns together ih =>
    rw [level, ite_eq_left together] at run
    obtain ⟨_, _, rest, ret⟩ := read_bind run
    rw [StateT.run_pure] at ret
    cases ret
    obtain ⟨used, keys, ids⟩ := ih rest
    unfold siblings at together
    rw [List.map_cons, List.map_cons (a := b), nextKeys, ite_eq_left together]
    refine ⟨used, congrArg (a.key / 2 :: ·) keys, ?_⟩
    simp only [descendants, List.flatMap_cons, pair, List.map_append, List.map_map,
      Function.comp_def, extend, List.append_assoc] at ids ⊢
    rw [ids]
  | case4 a b ns separate ih =>
    rw [level, ite_eq_right separate] at run
    obtain ⟨_, _, rd, run⟩ := read_bind run
    obtain ⟨_, _, rest, ret⟩ := read_bind run
    rw [StateT.run_pure] at ret
    cases ret
    obtain ⟨used, keys, ids⟩ := ih rest
    unfold siblings at separate
    rw [List.map_cons, List.map_cons (a := b), nextKeys, ite_eq_right separate]
    refine ⟨(read_thirty rd).trans used, congrArg (a.key / 2 :: ·) keys, ?_⟩
    simp only [descendants, List.flatMap_cons, alone, List.map_map, Function.comp_def,
      extend] at ids ⊢
    rw [ids]

theorem walk_bytes (run : (walk hash h ns).run s = some (ms,t)) :
    Consumed s t (siblingBytes h (ns.map Node.key)) ∧ descendants ms = descendants ns := by
  induction h generalizing s ns with
  | zero =>
    rw [walk, StateT.run_pure] at run
    cases run
    exact ⟨consumed_zero _, rfl⟩
  | succ h ih =>
    rw [walk] at run
    obtain ⟨_, _, levelRun, walkRun⟩ := read_bind run
    obtain ⟨used, keys, ids⟩ := level_bytes levelRun
    obtain ⟨rest, after⟩ := ih walkRun
    rw [keys] at rest
    exact ⟨used.trans rest, after.trans ids⟩


def cost (width height : Nat) (queries : List Nat) : Nat :=
  let ks := distinct queries
  ks.length * (width * 4) + siblingBytes height ks

variable {queries : List Nat} {root : List F}

theorem rooted_bytes {rows : List Row}
    (run : (rooted hash root w h queries).run s = some (rows,t)) :
    Consumed s t (cost w h queries) ∧ rows.map Row.index = distinct queries ∧
      queries.length < 65536 := by
  unfold rooted at run
  obtain ⟨pre, run⟩ := read_guard run
  obtain ⟨_, _, rd, run⟩ := read_bind run
  obtain ⟨tops, _, hw, run⟩ := read_bind run
  obtain ⟨used, keys, ids⟩ := row_bytes rd
  obtain ⟨rest, keep⟩ := walk_bytes hw
  rw [keys] at rest
  split at run
  · obtain ⟨_, run⟩ := read_guard run
    rw [StateT.run_pure] at run
    cases run
    have count := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp pre).1).2
    exact ⟨used.trans rest, by simpa [descendants] using keep.trans ids, of_decide_eq_true count⟩
  · rw [StateT.run_failure] at run
    cases run

/-- Any row number chosen by the contract that holds the requested
index gives the same opening. There is only one row for that index. -/
theorem ordinal {rows : List Row} (run : (rooted hash root w h queries).run s = some (rows,t))
    {r : Row} (hr : r ∈ rows) : atIndex rows r.index = some r.opening := by
  have sorted : (rows.map Row.index).Pairwise (· < ·) := by
    rw [(rooted_bytes run).2.1]
    exact distinct_sorted _
  replace sorted := List.pairwise_map.mp sorted
  suffices found : rows.find? (fun x => x.index == r.index) = some r by rw [atIndex, found]; rfl
  clear run
  induction rows with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    have neq : a.index ≠ r.index := Nat.ne_of_lt (head _ hr)
    simpa [List.find?_cons, neq] using ih hr tail



private theorem allFound (rows : List Row) (qs : List Nat)
    (haveRow : ∀ i ∈ qs, i ∈ rows.map Row.index) :
    ∃ paths, qs.mapM (atIndex rows) = some paths := by
  induction qs with
  | nil => exact ⟨[], rfl⟩
  | cons i qs ih =>
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp (haveRow i List.mem_cons_self)
    have located : (rows.find? (fun x => x.index == i)).isSome :=
      List.find?_isSome.mpr ⟨r, hr, beq_iff_eq.mpr eq⟩
    obtain ⟨rest, ok⟩ := ih fun x hx => haveRow x (List.mem_cons_of_mem _ hx)
    obtain ⟨r', found⟩ := Option.isSome_iff_exists.mp located
    refine ⟨r'.opening :: rest, ?_⟩
    rw [List.mapM_cons, show atIndex rows i = some r'.opening by rw [atIndex, found]; rfl, ok]
    rfl

/-- Recording paths never adds a rejection after the root checks, even
when a leaf is queried more than once. -/
theorem record_total {rows : List Row}
    (run : (rooted hash root w h queries).run s = some (rows,t)) :
    ∃ paths, (batch hash root w h queries).run s = some (paths,t) := by
  obtain ⟨ids, bound⟩ := (rooted_bytes run).2
  obtain ⟨paths, found⟩ := allFound rows queries fun i hi => by
    rwa [ids, mem_distinct bound i]
  refine ⟨paths, ?_⟩
  simp only [batch, StateT.run_bind, run, Option.bind_eq_bind, Option.bind_some, found]
  rfl

theorem batch_bytes {paths : List MerkleOpening}
    (run : (batch hash root w h queries).run s = some (paths,t)) :
    Consumed s t (cost w h queries) := by
  unfold batch at run
  obtain ⟨_, _, verified, finish⟩ := read_bind run
  split at finish
  · rw [StateT.run_pure] at finish
    cases finish
    exact (rooted_bytes verified).1
  · rw [StateT.run_failure] at finish
    cases finish

end ZkSolidity.Merkle
