module

public import LeanVM.Vm.PoseidonSym

@[expose] public section

/-!
# The Poseidon table computes the permutation

A row over the base field on which the Poseidon table's constraints vanish holds the inputs and
the outputs of `Poseidon.permute` (`poseidonAirComputes`): the constraints, round by round
(`Pos.rounds_of`), are the permutation's rounds on the base field (`Pos.fullRound_cast`,
`Pos.dn_cast` with `Pos.sp_last`), and the outputs are gated by the flags.
-/

namespace LeanVM.Vm

open LeanVMStatement LeanVMStatement.Verifier LeanVMStatement.Verifier.PoseidonAir LeanVM.Logup

namespace Pos

/-! ## The constraints, as facts -/

theorem eq_of_zipWith_sub : ∀ {a b : List EF}, a.length = b.length →
    (∀ x ∈ List.zipWith (· - ·) a b, x = 0) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, hl, h => by
    have h0 : x - y = 0 := h _ (by simp)
    have := eq_of_zipWith_sub (a := a) (b := b) (by simpa using hl) fun z hz =>
      h z (by simp [hz])
    rw [sub_eq_zero.mp h0, this]

theorem fullRound_length (s : List EF) (r : ℕ) : (fullRound s r).length = 16 := by
  simp [fullRound, mds]

theorem slice_length (f : List EF) (s n : ℕ) : (slice f s n).length = n := by simp [slice]

theorem headD_eq (l : List EF) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

/-- What the constraints say, round by round. -/
structure Rounds (f : List EF) : Prop where
  full0 : fullRound (fullRound (slice f 10 16) 0) 1 = slice f 26 16
  full1 : fullRound (fullRound (slice f 26 16) 2) 3 = slice f 42 16
  cubes : ∀ r < 20, cube ((sp f r).getD 0 0) = f.getD (58 + r) 0
  full2 : fullRound (fullRound (sp f 20) 24) 25 = slice f 78 16
  outs : ∀ i < 8, ∀ x ∈ outs f i, x = 0

theorem rounds_of {f n b : List EF}
    (h : ∀ k, 2 ≤ k → k < 96 → (poseidonConstraints f n b).getD k 0 = 0) : Rounds f := by
  have hlen : (rest f).length = 94 := by
    have h1 := airDeg_poseidon.length f n b
    rw [show poseidonTable.constraints = poseidonConstraints from rfl, constraints_eq,
      List.length_append] at h1
    have hb : (busColumns (f.getD 0 0) (Pos.ds f) [Pos.nuA f, f.getD 1 0, f.getD 2 0] b).length
        = 2 := rfl
    have h96 : poseidonTable.nConstraints = 96 := rfl
    omega
  have hz : ∀ x ∈ rest f, x = 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h2 := h (i + 2) (by omega) (by omega)
    rw [constraints_eq] at h2
    have e : (busColumns (f.getD 0 0) (Pos.ds f) [Pos.nuA f, f.getD 1 0, f.getD 2 0] b
        ++ rest f).getD (i + 2) 0 = (rest f).getD i 0 := rfl
    rw [e, List.getD_eq_getElem _ _ hi] at h2
    exact h2
  have hC : ∀ r < 2, ∀ x ∈ List.zipWith (· - ·)
      (fullRound (fullRound (blk f r) (2 * r)) (2 * r + 1)) (slice f (26 + 16 * r) 16), x = 0 :=
    fun r hr x hx => hz x (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, hx⟩))))
  refine ⟨?_, ?_, fun r hr => ?_, ?_, fun i hi x hx => ?_⟩
  · exact eq_of_zipWith_sub (by rw [fullRound_length, slice_length]) (hC 0 (by norm_num))
  · exact eq_of_zipWith_sub (by rw [fullRound_length, slice_length]) (hC 1 (by norm_num))
  · have := hz (cube ((sp f r).headD 0) - f.getD (58 + r) 0) (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_singleton.mpr rfl⟩)))))
    rw [headD_eq] at this
    exact sub_eq_zero.mp this
  · exact eq_of_zipWith_sub (by rw [fullRound_length, slice_length]) fun x hx =>
      hz x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ hx)))))
  · exact hz x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hx⟩))))))

/-! ## The rounds on the base field -/

theorem getD_map_ofBase (s : List F) (i : ℕ) :
    (s.map EF.ofBase).getD i 0 = EF.ofBase (s.getD i 0) :=
  List.getD_map (l := s) (d := 0) (n := i) EF.ofBase

theorem ofBase_foldl (c x : ℕ → F) : ∀ n : ℕ,
    EF.ofBase ((List.range n).foldl (fun acc j => acc + c j * x j) 0)
      = ((List.range n).map fun j => EF.ofBase (c j) * EF.ofBase (x j)).sum
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.map_append, List.sum_append, List.foldl_cons,
      List.foldl_nil, ofBase_add, ofBase_mul, ofBase_foldl c x n]
    simp

theorem mds_cast (w : List F) : (Poseidon.mds w).map EF.ofBase = mds (w.map EF.ofBase) := by
  unfold Poseidon.mds mds
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  show EF.ofBase ((List.range 16).foldl (fun acc j =>
    acc + natToF (Poseidon.mdsColumn[(i + 16 - j) % 16]!) * w.getD j 0) 0) = _
  rw [ofBase_foldl (fun j => natToF (Poseidon.mdsColumn[(i + 16 - j) % 16]!))
    (fun j => w.getD j 0), sum_eq]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  rw [getD_map_ofBase]
  rfl

theorem cube_cast (x : F) : cube (EF.ofBase x) = EF.ofBase (Poseidon.cube x) := by
  rw [Poseidon.cube, ofBase_mul, ofBase_mul]
  rfl

theorem fullRound_cast (s : List F) (r : ℕ) :
    fullRound (s.map EF.ofBase) r = (Poseidon.fullRound s r).map EF.ofBase := by
  rw [Poseidon.fullRound, mds_cast, fullRound, Poseidon.addConstants, List.map_map, List.map_map]
  refine congrArg mds (List.map_congr_left fun i _ => ?_)
  show cube ((s.map EF.ofBase).getD i 0 + const (Poseidon.roundConstants[16 * r + i]!))
    = EF.ofBase (Poseidon.cube (s.getD i 0 + natToF (Poseidon.roundConstants[16 * r + i]!)))
  rw [getD_map_ofBase, ← cube_cast, ofBase_add]
  rfl

theorem range16 : List.range 16 = 0 :: (List.range 15).map (· + 1) := by decide

theorem partialRound_cast (s : List F) (round : ℕ) :
    (Poseidon.partialRound s round).map EF.ofBase
      = prE (s.map EF.ofBase) round
        (cube (EF.ofBase (s.getD 0 0) + const (Poseidon.roundConstants[16 * round]!))) := by
  have e : Poseidon.partialRound s round
      = Poseidon.mds (Poseidon.cube (s.getD 0 0 + natToF (Poseidon.roundConstants[16 * round]!))
        :: (List.range 15).map fun k =>
          s.getD (k + 1) 0 + natToF (Poseidon.roundConstants[16 * round + (k + 1)]!)) := by
    rw [Poseidon.partialRound, Poseidon.addConstants, range16]
    simp only [List.map_cons, List.map_map]
    rfl
  rw [e, mds_cast, prE, List.map_cons, List.map_map]
  refine congrArg mds (congrArg₂ List.cons ?_ (List.map_congr_left fun k _ => ?_))
  · rw [← cube_cast, ofBase_add]
    rfl
  · show EF.ofBase (s.getD (k + 1) 0 + natToF (Poseidon.roundConstants[16 * round + (k + 1)]!))
      = _
    rw [ofBase_add, getD_map_ofBase]
    rfl

/-- The permutation's state before partial round `r`. -/
def pr (a : List F) : ℕ → List F := iter (fun r s => Poseidon.partialRound s (r + 4)) a

/-- **The partial rounds, with the row's cubes, are the permutation's.** -/
theorem dn_cast {f : List EF} (R : Rounds f) {a : List F} (ha : blk f 2 = a.map EF.ofBase) :
    ∀ r ≤ 20, dn f r = (pr a r).map EF.ofBase
  | 0, _ => ha
  | r + 1, hr => by
    have ih := dn_cast R ha r (by omega)
    show prE (dn f r) (r + 4) (f.getD (58 + r) 0)
      = (Poseidon.partialRound (pr a r) (r + 4)).map EF.ofBase
    rw [partialRound_cast, ← ih, ← R.cubes r (by omega), sp_head f (by omega), ih,
      getD_map_ofBase]

theorem foldl_partial (s : List F) : ∀ n : ℕ,
    ((List.range n).map (· + 4)).foldl Poseidon.partialRound s = pr s n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_partial s n]
    rfl

theorem permute_eq (a : List F) : Poseidon.permute a
    = Poseidon.fullRound (Poseidon.fullRound (Poseidon.fullRound (Poseidon.fullRound
        (pr (Poseidon.fullRound (Poseidon.fullRound (Poseidon.fullRound (Poseidon.fullRound
          a 0) 1) 2) 3) 20) 24) 25) 26) 27 := by
  rw [Poseidon.permute, foldl_partial]
  rfl

theorem take_eq_take {α : Type} {a b : List α} {n : ℕ} (d : α) (ha : n ≤ a.length)
    (hb : n ≤ b.length) (h : ∀ i < n, a.getD i d = b.getD i d) : a.take n = b.take n := by
  refine List.ext_getElem (by simp [ha, hb]) fun i h1 h2 => ?_
  have hi : i < n := by
    rw [List.length_take] at h1
    omega
  have h3 := h i hi
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h3
  simpa using h3

end Pos

open Pos in
/-- **The Poseidon table's constraints compute the permutation.** -/
theorem poseidonAirComputes : PoseidonAirComputes Poseidon.permute := by
  intro g b hc
  dsimp only
  have A := Pos.air_of hc
  have R := rounds_of hc
  have fg : ∀ i < 110, (castRow 110 g).getD i 0 = EF.ofBase (g.getD i 0) := fun i hi =>
    getD_castRow g hi
  generalize castRow 110 g = f at A R fg
  obtain ⟨input, hin⟩ : ∃ x, x = (List.range 16).map fun i => g.getD (10 + i) 0 := ⟨_, rfl⟩
  obtain ⟨out, hout⟩ : ∃ x, x = (List.range 16).map fun i => g.getD (94 + i) 0 := ⟨_, rfl⟩
  rw [← hin, ← hout]
  -- the rounds
  have e0 : slice f 10 16 = input.map EF.ofBase := by
    rw [hin, List.map_map]
    exact List.map_congr_left fun i hi => fg _ (by have := List.mem_range.mp hi; omega)
  have e1 : slice f 26 16
      = (Poseidon.fullRound (Poseidon.fullRound input 0) 1).map EF.ofBase := by
    rw [← R.full0, e0, fullRound_cast, fullRound_cast]
  have e2 : blk f 2 = (Poseidon.fullRound (Poseidon.fullRound
      (Poseidon.fullRound (Poseidon.fullRound input 0) 1) 2) 3).map EF.ofBase := by
    show slice f 42 16 = _
    rw [← R.full1, e1, fullRound_cast, fullRound_cast]
  have e3 := (sp_last f).trans (dn_cast R e2 20 le_rfl)
  have e5 : last f = (Poseidon.permute input).map EF.ofBase := by
    rw [permute_eq, last, ← R.full2, e3, fullRound_cast, fullRound_cast, fullRound_cast,
      fullRound_cast]
  obtain ⟨s, hs⟩ : ∃ x, x = Poseidon.permute input := ⟨_, rfl⟩
  rw [← hs] at e5 ⊢
  have ls : s.length = 16 := by
    rw [hs, permute_eq]
    simp [Poseidon.fullRound, Poseidon.mds]
  have li : input.length = 16 := by simp [hin]
  have lo : out.length = 16 := by simp [hout]
  -- the outputs
  have low : ∀ i < 8, (last f).getD i 0 + (1 - f.getD 9 0) * (slice f 10 16).getD i 0
      - (slice f 94 8).getD i 0
      = EF.ofBase (s.getD i 0) + (1 - EF.ofBase (g.getD 9 0)) * EF.ofBase (input.getD i 0)
        - EF.ofBase (out.getD i 0) := fun i hi => by
    rw [e5, e0, getD_map_ofBase, getD_map_ofBase, fg 9 (by norm_num), slice,
      getD_map_range' _ _ hi, fg _ (by omega), hout, getD_map_range' _ _ (by omega)]
  have o1 : ∀ i < 8, (if i < 4 then
        EF.ofBase (s.getD i 0) + (1 - EF.ofBase (g.getD 9 0)) * EF.ofBase (input.getD i 0)
          - EF.ofBase (out.getD i 0)
      else (1 - EF.ofBase (g.getD 3 0)) * (EF.ofBase (s.getD i 0)
        + (1 - EF.ofBase (g.getD 9 0)) * EF.ofBase (input.getD i 0)
          - EF.ofBase (out.getD i 0))) = 0 := fun i hi => by
    have := R.outs i hi _ List.mem_cons_self
    rwa [low i hi, fg 3 (by norm_num)] at this
  have o2 : ∀ i < 8, (1 - EF.ofBase (g.getD 4 0) - EF.ofBase (g.getD 3 0))
      * (EF.ofBase (s.getD (i + 8) 0) - EF.ofBase (out.getD (i + 8) 0)) = 0 := fun i hi => by
    have := R.outs i hi _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [e5, getD_map_ofBase, fg 4 (by norm_num), fg 3 (by norm_num), slice,
      getD_map_range' _ _ hi, fg _ (by omega)] at this
    rw [hout, getD_map_range' _ _ (by omega),
      show 94 + (i + 8) = 102 + i by omega]
    exact this
  have k4 : ∀ i < 4, EF.ofBase (out.getD i 0)
      = EF.ofBase (s.getD i 0) + (1 - EF.ofBase (g.getD 9 0)) * EF.ofBase (input.getD i 0) :=
    fun i hi => by
      have := o1 i (by omega)
      rw [ite_eq_left hi] at this
      linear_combination -this
  have k8 : g.getD 3 0 = 0 → ∀ i < 8, EF.ofBase (out.getD i 0)
      = EF.ofBase (s.getD i 0) + (1 - EF.ofBase (g.getD 9 0)) * EF.ofBase (input.getD i 0) :=
    fun h3 i hi => by
      by_cases h4 : i < 4
      · exact k4 i h4
      · have := o1 i hi
        rw [ite_eq_right h4, h3, ofBase_zero', sub_zero, one_mul] at this
        linear_combination -this
  have hb : g.getD 9 0 = 0 ∨ g.getD 9 0 = 1 := by
    have := A.perm_bool
    rw [fg 9 (by norm_num)] at this
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (of_cast h)
    · exact Or.inr (of_cast (by rw [ofBase_one']; linear_combination -h))
  -- the first `n` outputs, the flags being what they are
  have key : ∀ n ≤ 16, (∀ i < n, EF.ofBase (out.getD i 0)
      = EF.ofBase (s.getD i 0) + (1 - EF.ofBase (g.getD 9 0)) * EF.ofBase (input.getD i 0)) →
      out.take n = (if g.getD 9 0 = 1 then s else List.zipWith (· + ·) s input).take n := by
    intro n hn h
    by_cases h9 : g.getD 9 0 = 1
    · rw [ite_eq_left h9]
      refine take_eq_take 0 (by omega) (by omega) fun i hi => of_cast ?_
      rw [h i hi, h9, ofBase_one']
      ring
    · have h0 := hb.resolve_right h9
      rw [ite_eq_right h9]
      refine take_eq_take 0 (by omega) (by simp [ls, li]; omega) fun i hi => of_cast ?_
      rw [zipWith_getD _ _ (by omega) (by omega), h i hi, h0, ofBase_add, ofBase_zero']
      ring
  refine ⟨key 4 (by norm_num) k4, fun h3 => key 8 (by norm_num) (k8 h3), fun h3 h4 => ?_⟩
  have h9 : EF.ofBase (g.getD 9 0) = 1 := by
    have := A.some_out
    rw [fg 9 (by norm_num), fg 4 (by norm_num), fg 3 (by norm_num), h3, h4, ofBase_zero',
      sub_zero, mul_one, mul_one] at this
    linear_combination -this
  have h16 : out.take 16 = s.take 16 := by
    refine take_eq_take 0 (by omega) (by omega) fun i hi => of_cast ?_
    by_cases h8 : i < 8
    · rw [k8 h3 i h8, h9]
      ring
    · have := o2 (i - 8) (by omega)
      rw [h3, h4, ofBase_zero', sub_zero, sub_zero, one_mul,
        show i - 8 + 8 = i by omega] at this
      linear_combination -this
  rwa [List.take_of_length_le (by omega)] at h16

end LeanVM.Vm
