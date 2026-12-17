module

public import ZkEvm.Single

@[expose] public section

/-! Selector ranges in the statement arrays, including the eight-element specialization. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


private structure SeqPrefix (m M N : Machine) (first n : Word) (i : ℕ) : Prop where
  frame : TabFr m M N n
  cells : ∀ j, j < i → N.load (m.load 64#256 + BitVec.ofNat 256 j <<< 5 + 32#256) =
    first + BitVec.ofNat 256 j

variable {M N : Machine} {first n : Word} {i : ℕ}

private theorem SeqPrefix.push (hf : 128 ≤ free m) (a : Fresh m M n)
    (lim : free M < 2 ^ 64) (p : SeqPrefix m M N first n i) (hi : i < n.toNat) :
    SeqPrefix m M (N.store (m.load 64#256 + BitVec.ofNat 256 i <<< 5 + 32#256)
      (first + BitVec.ofNat 256 i)) first n (i + 1) := by
  have := a.free
  have fm : free m = (m.load 64#256).toNat := rfl
  have addr : ∀ j, j < n.toNat → (m.load 64#256).toNat + 32 * j + 32 < 2 ^ 64 :=
    fun _ _ => by omega
  refine ⟨p.frame.store _ hf (by omega), fun j hj => ?_⟩
  by_cases e : j = i
  · subst j
    exact Machine.load_store _ _ _
  rw [load_store_elem _ _ (addr _ (by omega)) (addr _ (by omega)) (fun ne => e ne.symm)]
  exact p.cells j (by omega)

private theorem SeqPrefix.done (a : Fresh m M n) (lim : free M < 2 ^ 64)
    (p : SeqPrefix m M N first n n.toNat) :
    Arr N (m.load 64#256) ((List.range n.toNat).map fun j => first + BitVec.ofNat 256 j) ∧
    free N = free m + 32 + 32 * n.toNat ∧ free N < 2 ^ 64 ∧
    ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → N.byte i = m.byte i := by
  have fm : free m = (m.load 64#256).toNat := rfl
  have fn : free N = free M := congrArg BitVec.toNat p.frame.2.1
  have := a.free
  refine ⟨⟨?_, ?_, fun j hj => ?_⟩, fn.trans a.free, by omega, p.frame.2.2⟩
  · rw [p.frame.1, List.length_map, List.length_range]
  · rw [List.length_map, List.length_range]
    omega
  · rw [List.length_map, List.length_range] at hj
    rw [p.cells j hj, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hj),
      List.getElem_map, List.getElem_range]

private theorem range_check {start count : Word} {K : Flow → List Word → Machine → Prop}
    (henv : env.self.funs = funs) (ptr : Word)
    (h : ∀ flag, start.toNat + count.toNat ≤ 2 ^ 256 → K .next [start, count, ptr, flag, 0] m) :
    SExecs R env ((fun_consecutive.body.drop 1).take 2) [start, count, ptr, 0, 0] m K := by
  yul_run using henv
  all_goals yul_vars
  · refine checked_add_spec fun ok => ?_
    yul_run
    yul_vars
    rename_i last pos defn _ z hz
    subst z
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at pos
    have lt := (start + last).isLt
    have nz : count.toNat ≠ 0 := fun eq => pos (BitVec.eq_of_toNat_eq eq)
    have t : last.toNat = count.toNat - 1 := by
      rw [defn, BitVec.toNat_add, show (~~~0#256 : Word).toNat = 2 ^ 256 - 1 from rfl]
      omega
    exact h last (by omega)
  · rename_i z hz zero
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not] at zero
    subst z count
    exact h 0 (by rw [show (0 : Word).toNat = 0 from rfl]; omega)

theorem fun_consecutive_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {start count : Word} {Q : List Word → Machine → Prop}
    (h : start.toNat + count.toNat ≤ 2 ^ 256 → ∀ m',
      Arr m' (m.load 64#256) ((List.range count.toNat).map fun i => start + BitVec.ofNat 256 i) →
      free m' = free m + 32 + 32 * count.toNat → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_consecutive [start, count] m Q := by
  refine SCall.intro ?_
  simp only [fun_consecutive, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  refine SExecs.append (a := fun_consecutive.body.take 1) (b := fun_consecutive.body.drop 1) ?_
  generalize tail : fun_consecutive.body.drop 1 = rest
  yul_run using henv
  refine allocate_zero_spec henv hcd hf fun m0 a lim => ?_
  rw [one_one]
  intro p hp
  subst p
  yul_run
  yul_vars
  subst rest
  refine SExecs.append (a := (fun_consecutive.body.drop 1).take 2)
    (b := fun_consecutive.body.drop 3) ?_
  refine range_check henv _ fun flag bound => ?_
  rw [andThen_next]
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ i : ℕ,
    u = [start, count, m.load 64#256, flag, BitVec.ofNat 256 i] ∧
    i ≤ count.toNat ∧ SeqPrefix m m0 M start count i) ?_ ?_
  · exact ⟨0, rfl, Nat.zero_le _, ⟨⟨a.len, rfl, a.kept⟩, fun j hj => (Nat.not_lt_zero j hj).elim⟩⟩
  rintro u M ⟨i, rfl, hi, pre⟩
  yul_run
  all_goals yul_vars
  · rename_i stop
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega)] at stop
    have eq : i = count.toNat := by omega
    subst i
    obtain ⟨arr, fm, fit, kept⟩ := pre.done a lim
    exact h bound M arr fm fit kept
  · rename_i j more _ step
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega)] at more
    rw [← BitVec.ofNat_add] at step
    subst j
    exact fun _ => ⟨i + 1, rfl, more, pre.push hf a lim more⟩

theorem fun_consecutive_44566_spec (henv : env.self.funs = funs)
    (hcd : env.calldata.size < 2 ^ 256) (hf : 128 ≤ free m) {start : Word}
    {Q : List Word → Machine → Prop}
    (h : start.toNat + 8 ≤ 2 ^ 256 → ∀ m',
      Arr m' (m.load 64#256) ((List.range 8).map fun i => start + BitVec.ofNat 256 i) →
      free m' = free m + 288 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_consecutive_44566 [start] m Q := by
  refine SCall.intro ?_
  simp only [fun_consecutive_44566, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine finalize_allocation_44530_spec fun eq lim => ?_
  yul_run
  yul_vars
  subst_vars
  rename_i check
  have bound : start.toNat + 8 ≤ 2 ^ 256 := by
    have last := (start + 7#256).isLt
    rw [toNat_add_of_noOverflow check, show (7#256 : Word).toNat = 7 by rfl] at last
    omega
  have h1 : (m.load 64#256 + 288#256).toNat < 2 ^ 64 := by omega
  have h2 : (m.load 64#256).toNat ≤ (m.load 64#256 + 288#256).toNat := by omega
  obtain ⟨a, fit⟩ := alloc_fresh (n := 8#256) hcd hf (by decide) h1 h2
  change Fresh m (((m.store 64#256 (m.load 64#256 + 288#256)).store (m.load 64#256) 8#256).write
    (m.load 64#256 + 32#256).toNat
    (readBytes env.calldata (BitVec.ofNat 256 env.calldata.size).toNat (256#256).toNat)) 8#256 at a
  have lim := lt_of_eq_of_lt a.free fit
  generalize h0 : Machine.write _ _ _ = m0 at a lim ⊢
  refine SExecs.loop ?_
  refine STurns.inv (fun u M => ∃ i : ℕ, u = [start, m.load 64#256, m.load 64#256,
    BitVec.ofNat 256 i] ∧ i ≤ 8 ∧ SeqPrefix m m0 M start 8#256 i) ?_ ?_
  · exact ⟨0, rfl, Nat.zero_le _, ⟨⟨a.len, rfl, a.kept⟩, fun j hj => (Nat.not_lt_zero j hj).elim⟩⟩
  rintro u M ⟨i, rfl, hi, pre⟩
  yul_run
  all_goals yul_vars
  · rename_i stop
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 by rfl] at stop
    have ei : i = 8 := by omega
    subst i
    obtain ⟨arr, fm, fit', kept⟩ := SeqPrefix.done a lim pre
    exact h bound M arr (by rw [fm, show (8#256 : Word).toNat = 8 by rfl]) fit' kept
  · rename_i j more _ step
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (8#256 : Word).toNat = 8 by rfl] at more
    rw [← BitVec.ofNat_add] at step
    subst j
    exact fun _ => ⟨i + 1, rfl, more, pre.push hf a lim more⟩

end ZkEvm
