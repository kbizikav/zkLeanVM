module

public import ZkLeanVM.Extract.Merkle
public import Std.Data.TreeMap

@[expose] public section

/-!
# Recovering the prover's edge order

An edge can be asked for more than once, and in both directions. Only its first occurrence
advances the lazy permutation state.
-/

namespace ZkLeanVM.Extract

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Fs

/-- Preserve the order of first occurrences, including inverse queries. -/
def insertEdge (es : Edges) (e : Edge) : Edges := if e ∈ es then es else e :: es

def recorded (log : Log) : Edges := (edgesOf log).foldl insertEdge []

private theorem insert_fresh {es : Edges} {e : Edge} (ok : NoFail (e :: es)) :
    insertEdge es e = e :: es :=
  ite_eq_right fun h => ok.2.1 (List.mem_map_of_mem h)

private theorem keep {q : Query} {es next : Edges} {r : q.Answer}
    (step : StepTo q es r next) (ok : NoFail next) :
    NoFail es ∧ (edgeOf ⟨q, r⟩).foldl insertEdge es = next := by
  cases q with
  | coin n => cases stepTo_coin step; exact ⟨ok, rfl⟩
  | permutation pq =>
    cases pq with
    | forward x =>
      rcases stepTo_forward step with ⟨old, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨ok, by simp [edgeOf, insertEdge, mem_of_lookup old]⟩
      · exact ⟨ok.2.2, insert_fresh ok⟩
    | inverse y =>
      rcases stepTo_inverse step with ⟨old, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨ok, by simp [edgeOf, insertEdge, mem_of_lookup_swap old]⟩
      · exact ⟨ok.2.2, insert_fresh ok⟩

variable {α : Type}

theorem noFail_before (x : Comp α) {es endLog : Edges} {a : α} (r : Runs x es a endLog)
    (ok : NoFail endLog) : NoFail es := by
  induction x generalizing es with
  | pure a₀ => rw [((runs_pure _ _ _ _).mp r).2] at ok; exact ok
  | query q k ih =>
    obtain ⟨ans, next, step, tail⟩ := (runs_query _ _ _ _ _).mp r
    exact (keep step (ih ans tail)).1

theorem recorded_eq_edges (x : Comp α) {l l' : Log} {es endLog : Edges} {a : α}
    (r : Runs ((x.interp recordQuery).run l) es (a,l') endLog)
    (start : recorded l = es) (ok : NoFail endLog) : recorded l' = endLog := by
  induction x generalizing es l with
  | pure a₀ =>
    change Runs (Free.pure (a₀, l) : Comp (α × Log)) es (a, l') endLog at r
    obtain ⟨h, rfl⟩ := (runs_pure _ _ _ _).mp r
    cases h
    exact start
  | query q k ih =>
    change Runs (Free.query q fun ans => ((k ans).interp recordQuery).run (l ++ [⟨q,ans⟩]))
      es (a, l') endLog at r
    obtain ⟨ans, next, step, tail⟩ := (runs_query _ _ _ _ _).mp r
    refine ih ans tail ?_
    simp only [recorded, edgesOf, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.foldl_append] at start ⊢
    rw [start]
    exact (keep step (noFail_before _ tail ok)).2

/-- Coins are free in the security experiment. Even counting duplicate permutation
queries, the input to each ordered map has at most `Q` entries. -/
theorem edge_count (x : Comp α) {l l' : Log} {es endLog : Edges} {a : α} {Q : ℕ}
    (cost : x.QueryCostAtMost permutationCallCost Q)
    (run : Runs ((x.interp recordQuery).run l) es (a, l') endLog) :
    (edgesOf l').length ≤ (edgesOf l).length + Q := by
  induction x generalizing es l Q with
  | pure a₀ =>
    change Runs (Free.pure (a₀, l) : Comp (α × Log)) es (a, l') endLog at run
    obtain ⟨h, rfl⟩ := (runs_pure _ _ _ _).mp run
    cases h
    exact Nat.le_add_right _ _
  | query q k ih =>
    change Runs (Free.query q fun ans => ((k ans).interp recordQuery).run (l ++ [⟨q,ans⟩]))
      es (a, l') endLog at run
    obtain ⟨ans, next, _, tail⟩ := (runs_query _ _ _ _ _).mp run
    have le := ih ans (cost.2 ans) tail
    have len : (edgeOf ⟨q, ans⟩).length = permutationCallCost q := by
      cases q with
      | coin => rfl
      | permutation dir => cases dir <;> rfl
    simp only [edgesOf, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, len] at le ⊢
    have := cost.1
    omega

open Merkle

private theorem dedup_first (es acc : Edges) :
    first (es.foldl insertEdge acc).reverse = first (acc.reverse ++ es) := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih, insertEdge]
    split
    · next he =>
      funext s v
      unfold first
      rw [List.find?_append, List.find?_append]
      by_cases same : s.get e = v
      · have yes := (List.find?_isSome (p := fun f => decide (s.get f = v))).mpr
          ⟨e, List.mem_reverse.mpr he, decide_eq_true same⟩
        cases h : acc.reverse.find? (fun f => decide (s.get f = v)) with
        | none => rw [h] at yes; contradiction
        | some => rfl
      · simp [same]
    · simp

/-- A right fold makes the oldest entry win even for repeated or inverse queries. -/
def buildIndex (s : Sel) (es : Edges) : Std.TreeMap (List F) Edge :=
  es.foldr (fun e m => m.insert (s.get e) e) ∅

private theorem build_eq (s : Sel) (es : Edges) (v : List F) :
    (buildIndex s es)[v]? = first es s v := by
  induction es with
  | nil => simp [buildIndex, first]
  | cons e es ih =>
    simp only [buildIndex, first, List.foldr_cons, Std.TreeMap.getElem?_insert,
      Std.compare_eq_iff_eq, List.find?_cons] at ih ⊢
    rw [ih]
    by_cases h : s.get e = v <;> simp [h]

/-- Store the maps themselves. Returning a lookup function here lets the compiler
eta-expand the definition and rebuild a map on every lookup. -/
structure IndexData where
  cap : Std.TreeMap (List F) Edge
  rate : Std.TreeMap (List F) Edge
  digest : Std.TreeMap (List F) Edge

def indexEdges (es : Edges) : IndexData :=
  ⟨buildIndex .capY es, buildIndex .rateY es, buildIndex .dig es⟩

def index (log : Log) : IndexData := indexEdges (edgesOf log)

def IndexData.get (m : IndexData) : Index := fun s v =>
  match s with
  | .capY => m.cap[v]?
  | .rateY => m.rate[v]?
  | .dig => m.digest[v]?

theorem indexEdges_eq (edges : Edges) : (indexEdges edges).get = first edges := by
  funext s v
  cases s <;> exact build_eq _ _ _

theorem indexEdges_dedup (es : Edges) :
    (indexEdges es.dedup.reverse).get = (indexEdges es.reverse).get := by
  have eq : es.reverse.foldl insertEdge [] = es.dedup := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        insertEdge, List.dedup_cons']
      by_cases he : e ∈ es.dedup <;> simp only [he, ↓reduceIte]
  rw [indexEdges_eq, indexEdges_eq, ← eq, dedup_first, List.reverse_nil, List.nil_append]

theorem index_eq (log : Log) : (index log).get = first (recorded log).reverse := by
  rw [recorded, dedup_first, List.reverse_nil, List.nil_append, index, indexEdges_eq]

private theorem build_size (s : Sel) (es : Edges) : (buildIndex s es).size ≤ es.length := by
  induction es with
  | nil => simp [buildIndex]
  | cons e es ih =>
    change ((buildIndex s es).insert (s.get e) e).size ≤ es.length + 1
    exact Std.TreeMap.size_insert_le.trans (Nat.add_le_add_right ih 1)

theorem indexEdges_size {es : Edges} {Q : ℕ} (count : es.length ≤ Q) :
    let m := indexEdges es
    m.cap.size + m.rate.size + m.digest.size ≤ 3 * Q := by
  simp only [indexEdges]
  have hi (s : Sel) := (build_size s _).trans count
  rw [show 3 * Q = Q + Q + Q by omega]
  exact Nat.add_le_add (Nat.add_le_add (hi .capY) (hi .rateY)) (hi .dig)

/-- Size of the three maps, including logs with repeated queries and free coins. -/
theorem index_size_le (x : Comp α) {l : Log} {es endLog : Edges} {a : α} {Q : ℕ}
    (cost : x.QueryCostAtMost permutationCallCost Q)
    (run : Runs ((x.interp recordQuery).run []) es (a, l) endLog) :
    let m := index l
    m.cap.size + m.rate.size + m.digest.size ≤ 3 * Q := by
  have count : (edgesOf l).length ≤ Q := by simpa [edgesOf] using edge_count x cost run
  exact indexEdges_size count

end ZkLeanVM.Extract
