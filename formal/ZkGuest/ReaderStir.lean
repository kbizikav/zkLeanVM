module

public import ZkGuest.ReaderQuery
public import ZkGuest.ReaderSample
public import ZkGuest.Stir

@[expose] public section

/-! The query list is indexed by draw number, so repeated indices do not require a uniqueness hypothesis. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {root sampled leaves points folds eqs r w fp : F}
  {H k n nq : ℕ} {be : Bool}

def answers (m : Memory) (points folds : F) (vars nq : ℕ) :=
  (List.range nq).map fun j =>
    queryStatement vars (cell m (points + natToF j)) (ef m (folds + natToF (5 * j)))

def batchOpenings (m : Memory) (leaves : F) (height width count : ℕ) : List MerkleOpening :=
  (List.range count).map fun j => readOpening m (cell m (leaves + natToF j)) width height

def queryOpenings (m : Memory) (fp : F) (H k : ℕ) (be : Bool) (nq : ℕ) : List MerkleOpening :=
  batchOpenings m (cell m (fp + 49)) H ((if be then 1 else 5) * 2 ^ k) nq

theorem query_paths (positive : 0 < n) (gen : w = twoAdicGenerator H)
    (size : 8 * n = (if be then 1 else 5) * 2 ^ k) (small : k < 10)
    (eq : EqTable m k r eqs)
    (paths : ∀ j < nq, Opened Poseidon.permute m H n w (natToF (8 * n) :: List.replicate 7 0)
      root (cell m (sampled + natToF j)) (cell m (leaves + natToF j)) (cell m (points + natToF j)))
    (rows : ∀ j < nq, Fold.Folded m be folds leaves eqs (natToF (2 ^ k)) (natToF j))
    (vars : ℕ) :
    ReadsPaths (batchOpenings m leaves H (8 * n) nq) ((indices m sampled H nq).mapM
      (queryOne (cells m root 8) H be k vars (efs m r k))) (answers m points folds vars nq) := by
  rw [indices, List.mapM_map, answers]
  apply ReadsPaths.mapM
  intro j hj
  have bound := List.mem_range.mp hj
  obtain ⟨count, max, len, out⟩ := rows j bound
  have power : 2 ^ k ≤ 512 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ small)
  obtain rfl : 2 ^ k = count := natToF_inj (by unfold P; omega) (by unfold P; omega) len
  rw [natToF_mul, show natToF 5 = 5 from rfl, out]
  exact query_read positive gen size eq (paths j bound) vars

def HeightsOk (heights : List (ℕ × ℕ × ℕ × F)) : Prop :=
  ∀ H a c w, (H, a, c, w) ∈ heights →
    H ≤ 24 ∧ 0 < a ∧ a ≤ 512 ∧ 0 < c ∧ c ≤ 512 ∧ w = twoAdicGenerator H

structure QueryArgs (m : Memory) (fp : F) (params : WhirRound) (H k : ℕ) (be : Bool) : Prop where
  height : H ≤ 24
  small : k < 10
  bits : params.queryPowBits < 31
  count : 0 < params.numQueries ∧ params.numQueries < 512
  queries : cell m (fp + 3) = natToF params.numQueries
  base : cell m (fp + 4) = if be then 1 else 0
  factor : cell m (fp + 5) = natToF k
  width : cell m (fp + 6) = natToF (2 ^ k)
  domain : cell m (fp + 7) = natToF H + natToF k
  grind : cell m (fp + 10) = natToF params.queryPowBits

private theorem leaf_size (small : k < 10) (bound : n ≤ 512)
    (size : 8 * natToF n = (if be then 1 else 5) * natToF (2 ^ k)) :
    8 * n = (if be then 1 else 5) * 2 ^ k := by
  have power : 2 ^ k ≤ 512 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ small)
  refine natToF_inj (by unfold P; omega) (by unfold P; split <;> omega) ?_
  rw [natToF_mul, natToF_mul, show natToF 8 = 8 from rfl, size]
  cases be <;> rfl

theorem queries_span {heights : List (ℕ × ℕ × ℕ × F)} {params : WhirRound}
    (zero : cells m 8 8 = List.replicate 8 0) (table : HeightsOk heights)
    (args : QueryArgs m fp params H k be)
    (h : Stir.Spec Poseidon.permute m heights fp) (vars : ℕ) :
    WithOpenings m (cell m (fp + 2)) (cell m (fp + 11)) true false (workCells params.queryPowBits)
      (queryOpenings m fp H k be params.numQueries)
      (whirQueries Poseidon.permute (cells m (cell m (fp + 8)) 8) H params be k vars
        (efs m (cell m (fp + 9)) k))
      (answers m (cell m (fp + 12)) (cell m (fp + 13)) vars params.numQueries) := by
  obtain ⟨bits, num, fact, height, a, c, count, gen, fs, sampled, eqs, base,
    hb, hf, bitsEq, work, numEq, hn, draw, baseEq, mem, width, domain, chunks,
    paths, factEq, eq, rows⟩ := h
  obtain ⟨hh, pa, la, pc, lc, root⟩ := table _ _ _ _ mem
  have b := args.bits
  have n := args.count
  have f := args.small
  have ht := args.height
  obtain rfl : params.queryPowBits = bits :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (args.grind.symm.trans bitsEq)
  obtain rfl : params.numQueries = num :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (args.queries.symm.trans numEq)
  obtain rfl : k = fact :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (args.factor.symm.trans factEq)
  rw [args.domain, args.factor] at domain
  obtain rfl : H = height :=
    natToF_inj (by unfold P; omega) (by unfold P; omega) (add_right_cancel domain)
  rw [args.base] at baseEq
  obtain rfl : be = base := by
    cases base <;> cases be <;> simp at baseEq ⊢
  have lengths : 0 < count ∧ count ≤ 512 := by omega
  rw [args.width] at chunks rows
  have len := leaf_size f lengths.2 chunks
  have aux := query_paths lengths.1 root len f eq paths rows vars
  rw [len] at aux
  simp only [whirQueries, decide_eq_true ht, show (require true : VerifierM Id Unit) = pure () from rfl,
    pure_bind]
  refine (work_span zero work).noOpenings.bind (k := 0) ?_
  refine (indices_span zero n.1 draw H).noOpenings.bind (k := 0) ?_
  exact aux.withOpenings

end ZkGuest.Reader
