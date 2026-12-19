module

public import ZkLeanVM.Whir.ZkOpen

@[expose] public section

/-!
# Recovering a masked table

Check agreement before dropping the high masking coefficients. The join tree prunes each
intermediate list using the same column code bound as the final table.
-/

namespace ZkLeanVM.Extract.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Whir ZkLeanVM.Vm Polynomial

abbrev Scalar := List EF → List (List EF)
abbrev ColumnTable := ℕ → List EF

abbrev Block := List (List EF)

def Complete (N D : ℕ) (xs : ℕ → EF) (a : ℕ) (decode : Scalar) : Prop :=
  ∀ (ys : ℕ → EF) (p : EF[X]), (∀ i, IsBase (p.coeff i)) → p.natDegree ≤ D - 1 →
    a ≤ ((Finset.range N).filter fun j => ys j = p.eval (xs j)).card →
    ∃ c ∈ decode ((List.range N).map ys), c.length = D ∧ ofCoeffs c = p

variable {N D s a L exc : ℕ} {xs : ℕ → EF} {u : ColumnTable} {cs : Block} {decode : Scalar}
    {cols : List EF[X]}

def agrees (N D s : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ColumnTable) (cs : Block) : Bool :=
  decide (cs.length = 2 ^ s ∧ (∀ c ∈ cs, c.length = D) ∧
    a ≤ ((Finset.range N).filter fun j => u j = cs.map fun c => evalUnivariate c (xs j)).card)

private theorem agrees_iff : agrees N D s xs a u cs = true ↔
    cs.length = 2 ^ s ∧ (∀ c ∈ cs, c.length = D) ∧
      a ≤ (CAgr N xs u (cs.map ofCoeffs)).card := by
  simp only [agrees, decide_eq_true_eq, CAgr, colLeaf, List.map_map, Function.comp_def,
    eval_ofCoeffs]

/-- The counters track scalar decodes and calls to `agrees`, including failed joins. -/
structure Recovery where
  blocks : List Block
  decodes : ℕ
  tests : ℕ

def recover (decode : Scalar) (N D : ℕ) (xs : ℕ → EF) (a : ℕ) : ℕ → ColumnTable → Recovery
  | 0, u =>
    let coeffs := decode ((List.range N).map fun j => (u j).headD 0)
    ⟨((coeffs.map fun c => [c]).filter (agrees N D 0 xs a u)).dedup, 1, coeffs.length⟩
  | s + 1, u =>
    let left := recover decode N D xs a s (fun j => (u j).take (2 ^ s))
    let right := recover decode N D xs a s (fun j => (u j).drop (2 ^ s))
    let valid := left.blocks.flatMap fun p =>
      (right.blocks.map (p ++ ·)).filter (agrees N D (s + 1) xs a u)
    ⟨valid.dedup, left.decodes + right.decodes,
      left.tests + right.tests + left.blocks.length * right.blocks.length⟩

/-- Return the array itself so that eta expansion cannot repeat every Merkle read. -/
def cache (N : ℕ) (u : ColumnTable) : Array (List EF) :=
  Array.ofFn fun i : Fin N => u i.val

def row (values : Array (List EF)) : ColumnTable := fun j => values[j]?.getD []

theorem cache_eq (u : ColumnTable) (j : ℕ) (hj : j < N) : row (cache N u) j = u j := by
  simp [cache, row, hj]

theorem sound (pos : 0 < D) (mem : cs ∈ (recover decode N D xs a s u).blocks) :
    (∀ c ∈ cs, c.length = D) ∧ CClose N D (2 ^ s) xs a u (cs.map ofCoeffs) := by
  have good : agrees N D s xs a u cs = true := by
    cases s with
    | zero =>
      rw [recover] at mem
      exact (List.mem_filter.mp (List.mem_dedup.mp mem)).2
    | succ s =>
      rw [recover] at mem
      obtain ⟨_, _, pair⟩ := List.mem_flatMap.mp (List.mem_dedup.mp mem)
      exact (List.mem_filter.mp pair).2
  obtain ⟨len, sizes, close⟩ := agrees_iff.mp good
  refine ⟨sizes, (List.length_map ..).trans len, ?_, close⟩
  intro p h
  obtain ⟨c, mem, rfl⟩ := List.mem_map.mp h
  have degree := natDegree_ofCoeffs_le (coeffs := c) (d := D - 1) (by rw [sizes c mem]; omega)
  by_cases zero : ofCoeffs c = 0
  · simp [zero]
  exact (natDegree_lt_iff_degree_lt zero).mp (by omega)

private theorem split_close (close : CClose N D (2 ^ (s + 1)) xs a u cols) :
    ∃ left right, left ++ right = cols ∧
      CClose N D (2 ^ s) xs a (fun j => (u j).take (2 ^ s)) left ∧
      CClose N D (2 ^ s) xs a (fun j => (u j).drop (2 ^ s)) right := by
  have len : cols.length = 2 ^ s * 2 := by rw [close.1, pow_succ]
  let l := cols.take (2 ^ s)
  let r := cols.drop (2 ^ s)
  have eq : l ++ r = cols := List.take_append_drop _ _
  have hl : l.length = 2 ^ s := by unfold l; rw [List.length_take]; omega
  have hr : r.length = 2 ^ s := by unfold r; rw [List.length_drop]; omega
  refine ⟨l, r, eq, ⟨hl, fun p h => close.2.1 p (List.take_subset _ _ h),
    close.2.2.trans (Finset.card_le_card ?_)⟩, ⟨hr, fun p h => close.2.1 p (List.drop_subset _ _ h),
    close.2.2.trans (Finset.card_le_card ?_)⟩⟩
  · intro j hj
    obtain ⟨lt, same⟩ := mem_CAgr.mp hj
    rw [← eq, colLeaf_append] at same
    exact mem_CAgr.mpr ⟨lt, by rw [same, List.take_left' ((length_colLeaf _ _).trans hl)]⟩
  · intro j hj
    obtain ⟨lt, same⟩ := mem_CAgr.mp hj
    rw [← eq, colLeaf_append] at same
    exact mem_CAgr.mpr ⟨lt, by rw [same, List.drop_left' ((length_colLeaf _ _).trans hl)]⟩

theorem complete (ok : Complete N D xs a decode) (pos : 0 < D)
    (base : ∀ p ∈ cols, ∀ i, IsBase (p.coeff i))
    (close : CClose N D (2 ^ s) xs a u cols) :
    ∃ cs ∈ (recover decode N D xs a s u).blocks, cs.map ofCoeffs = cols := by
  induction s generalizing u cols with
  | zero =>
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp close.1
    have degree : p.natDegree ≤ D - 1 := by
      by_cases zero : p = 0
      · simp [zero]
      have := (natDegree_lt_iff_degree_lt zero).mpr (close.2.1 p (by simp))
      omega
    obtain ⟨c, mem, size, eq⟩ := ok (fun j => (u j).headD 0) p (base p (by simp)) degree
      (close.2.2.trans (Finset.card_le_card (by
        intro j hj
        obtain ⟨lt, row⟩ := mem_CAgr.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, by rw [row]; rfl⟩)))
    rw [recover]
    refine ⟨[c], List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨c, mem, rfl⟩, agrees_iff.mpr ⟨rfl, by simp [size], ?_⟩⟩), by simp [eq]⟩
    simpa only [List.map_singleton, eq] using close.2.2
  | succ s ih =>
    obtain ⟨left, right, eq, l, r⟩ := split_close close
    rw [← eq] at base
    obtain ⟨p, hp, ep⟩ := ih (fun c hc => base c (List.mem_append_left _ hc)) l
    obtain ⟨q, hq, eq'⟩ := ih (fun c hc => base c (List.mem_append_right _ hc)) r
    have map : (p ++ q).map ofCoeffs = cols := by rw [List.map_append, ep, eq', eq]
    rw [recover]
    refine ⟨p ++ q, List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨p, hp,
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, agrees_iff.mpr ⟨?_, ?_, ?_⟩⟩⟩), map⟩
    · rw [← close.1, ← map, List.length_map]
    · intro c hc
      exact (List.mem_append.mp hc).elim ((sound pos hp).1 c) ((sound pos hq).1 c)
    · rw [map]; exact close.2.2

private noncomputable def coefficients (D : ℕ) (p : EF[X]) : List EF := (List.range D).map p.coeff

theorem length_le (pos : 0 < D) (code : ColCode N D xs a L exc)
    (decode : Scalar) (s : ℕ) (u : ColumnTable) : (recover decode N D xs a s u).blocks.length ≤ L := by
  obtain ⟨cover, len, all⟩ := code.list (2 ^ s) u
  have unique : (recover decode N D xs a s u).blocks.Nodup := by
    cases s <;> rw [recover] <;> exact List.nodup_dedup _
  refine le_trans (unique.length_le_of_subset (l₂ := cover.map (List.map (coefficients D))) ?_)
    ((List.length_map ..).le.trans len)
  intro cs h
  obtain ⟨sizes, close⟩ := sound pos h
  refine List.mem_map.mpr ⟨_, all _ close, ?_⟩
  rw [List.map_map]
  refine List.map_congr_left (g := id) ?_ |>.trans (List.map_id _)
  intro c hc
  have size := sizes c hc
  simp only [Function.comp_apply, coefficients, id_eq]
  apply List.ext_getElem (by simp [size])
  intros i hi hj
  simp [coeff_ofCoeffs, List.getD_eq_getElem?_getD, hj]

theorem work (pos : 0 < D) (code : ColCode N D xs a L exc)
    (limit : ∀ ys : ℕ → EF, (decode ((List.range N).map ys)).length ≤ L)
    (s : ℕ) (u : ColumnTable) :
    (recover decode N D xs a s u).decodes = 2 ^ s ∧
    (recover decode N D xs a s u).tests ≤ 2 ^ s * L + (2 ^ s - 1) * L ^ 2 := by
  induction s generalizing u with
  | zero =>
    rw [recover]
    simp only [pow_zero, one_mul, Nat.sub_self, zero_mul, add_zero, true_and]
    exact limit _
  | succ s ih =>
    let l := fun j => (u j).take (2 ^ s)
    let r := fun j => (u j).drop (2 ^ s)
    obtain ⟨ld, lt⟩ := ih l
    obtain ⟨rd, rt⟩ := ih r
    have joins := Nat.mul_le_mul (length_le pos code decode s l) (length_le pos code decode s r)
    rw [recover]
    dsimp only
    rw [ld, rd, pow_succ, Nat.mul_two]
    refine ⟨rfl, (Nat.add_le_add (Nat.add_le_add lt rt) joins).trans ?_⟩
    rw [show 2 ^ s + 2 ^ s - 1 = 2 ^ s - 1 + (2 ^ s - 1) + 1 by
      have := Nat.two_pow_pos s
      omega]
    exact le_of_eq (by ring)

def tables (decode : Scalar) (N D m s : ℕ) (xs : ℕ → EF) (a : ℕ) (u : ColumnTable) : List (List EF) :=
  (recover decode N D xs a s u).blocks.map fun cs => cs.flatMap fun c => evalsOf m (c.take (2 ^ m))

theorem includes (ok : Complete N D xs a decode) {m : ℕ} (size : 2 ^ m ≤ D)
    (field : 2 ^ m ≤ Fintype.card EF) (base : ∀ p ∈ cols, ∀ i, IsBase (p.coeff i))
    (close : CClose N D (2 ^ s) xs a u cols) :
    colTable m cols ∈ tables decode N D m s xs a u := by
  have pos := lt_of_lt_of_le (Nat.two_pow_pos m) size
  obtain ⟨cs, mem, eq⟩ := complete ok pos base close
  rw [← eq]
  refine List.mem_map.mpr ⟨cs, mem, ?_⟩
  rw [colTable, List.flatMap_map]
  exact List.flatMap_congr (fun c h => (unInv_ofCoeffs field c
    (size.trans ((sound pos mem).1 c h).ge)).symm)

end ZkLeanVM.Extract.Masked
