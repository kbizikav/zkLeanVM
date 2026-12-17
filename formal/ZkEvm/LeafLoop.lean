module

public import ZkEvm.Leaf
public import ZkEvm.Merkle
public import ZkEvm.Array

@[expose] public section

/-! Folding arbitrary extension rows, including the fallback loop. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

theorem packed_one : packed 1 =
    26959946667150639794667015087019630673637144422540572481103610249216#256 := by
  decide

theorem foldPairs_append (r : EF) : ∀ (l l' : List EF), l.length % 2 = 0 →
    foldPairs r (l ++ l') = foldPairs r l ++ foldPairs r l'
  | [], _, _ => rfl
  | [_], _, h => absurd h (by simp)
  | a :: b :: rest, l', h => by
    show (a + (b - a) * r) :: foldPairs r (rest ++ l') =
      (a + (b - a) * r) :: (foldPairs r rest ++ foldPairs r l')
    rw [foldPairs_append r rest l' (by simp only [List.length_cons] at h; omega)]

theorem foldPairs_length (r : EF) : ∀ l : List EF, (foldPairs r l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [foldPairs]
  | a :: b :: rest => by
    show (foldPairs r rest).length + 1 = (rest.length + 1 + 1) / 2
    rw [foldPairs_length r rest]
    omega

theorem folds_append : ∀ (qs : List EF) (l l' : List EF), l.length = 2 ^ qs.length →
    l'.length = 2 ^ qs.length →
    qs.foldl (fun cur q => foldPairs q cur) (l ++ l') =
      qs.foldl (fun cur q => foldPairs q cur) l ++ qs.foldl (fun cur q => foldPairs q cur) l'
  | [], _, _, _, _ => rfl
  | q :: qs, l, l', h, h' => by
    rw [List.length_cons, pow_succ] at h h'
    simp only [List.foldl_cons]
    rw [foldPairs_append q l l' (by omega)]
    exact folds_append qs _ _ (by rw [foldPairs_length]; omega) (by rw [foldPairs_length]; omega)

theorem folds_length : ∀ (qs : List EF) (l : List EF), l.length = 2 ^ qs.length →
    (qs.foldl (fun cur q => foldPairs q cur) l).length = 1
  | [], _, h => h
  | q :: qs, l, h => by
    rw [List.length_cons, pow_succ] at h
    simp only [List.foldl_cons]
    exact folds_length qs _ (by rw [foldPairs_length]; omega)

/-- A table in two halves: the first coordinate goes between the halves' values. -/
theorem eval_append (l l' : List EF) (p : EF) (ps : List EF) (h : l.length = 2 ^ ps.length)
    (h' : l'.length = 2 ^ ps.length) :
    evalMultilinearByEvals (l ++ l') (p :: ps) =
      evalMultilinearByEvals l ps +
        (evalMultilinearByEvals l' ps - evalMultilinearByEvals l ps) * p := by
  unfold evalMultilinearByEvals
  rw [List.reverse_cons, List.foldl_append,
    folds_append ps.reverse l l' (by rw [List.length_reverse]; exact h)
      (by rw [List.length_reverse]; exact h')]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp
    (folds_length ps.reverse l (by rw [List.length_reverse]; exact h))
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp
    (folds_length ps.reverse l' (by rw [List.length_reverse]; exact h'))
  rw [ha, hb]
  rfl


variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


/-- A table folded by its first coordinate: each value of the first half goes toward its partner
in the second. -/
def foldTop (p : EF) (l : List EF) : List EF :=
  List.zipWith (fun x y => x + p * (y - x)) (l.take (l.length / 2)) (l.drop (l.length / 2))

/-- A table that goes from one table toward another evaluates to what goes from the one's value
toward the other's. -/
theorem eval_zip (p : EF) : ∀ (ps : List EF) (a b : List EF), a.length = 2 ^ ps.length →
    b.length = 2 ^ ps.length →
    evalMultilinearByEvals (List.zipWith (fun x y => x + p * (y - x)) a b) ps =
      evalMultilinearByEvals a ps + p * (evalMultilinearByEvals b ps - evalMultilinearByEvals a ps)
  | [], a, b, ha, hb => by
    match a, b, ha, hb with
    | [x], [y], _, _ => rfl
  | q :: qs, a, b, ha, hb => by
    have h2 : 2 ^ (q :: qs).length = 2 ^ qs.length + 2 ^ qs.length := by
      rw [List.length_cons, pow_succ]; omega
    rw [h2] at ha hb
    have ea := List.take_append_drop (2 ^ qs.length) a
    have eb := List.take_append_drop (2 ^ qs.length) b
    have la1 : (a.take (2 ^ qs.length)).length = 2 ^ qs.length := by rw [List.length_take]; omega
    have la2 : (a.drop (2 ^ qs.length)).length = 2 ^ qs.length := by rw [List.length_drop]; omega
    have lb1 : (b.take (2 ^ qs.length)).length = 2 ^ qs.length := by rw [List.length_take]; omega
    have lb2 : (b.drop (2 ^ qs.length)).length = 2 ^ qs.length := by rw [List.length_drop]; omega
    rw [← ea, ← eb, List.zipWith_append (by rw [la1, lb1]),
      eval_append _ _ _ _ (by rw [List.length_zipWith, la1, lb1, Nat.min_self])
        (by rw [List.length_zipWith, la2, lb2, Nat.min_self]),
      eval_append _ _ _ _ la1 la2, eval_append _ _ _ _ lb1 lb2,
      eval_zip p qs _ _ la1 lb1, eval_zip p qs _ _ la2 lb2]
    ring

/-- Folding by the first coordinate, then evaluating at the rest. -/
theorem eval_foldTop (l : List EF) (p : EF) (ps : List EF) (h : l.length = 2 ^ (ps.length + 1)) :
    evalMultilinearByEvals l (p :: ps) = evalMultilinearByEvals (foldTop p l) ps := by
  have h2 : l.length / 2 = 2 ^ ps.length := by rw [h, pow_succ]; omega
  have l1 : (l.take (2 ^ ps.length)).length = 2 ^ ps.length := by
    rw [List.length_take, h, pow_succ]; omega
  have l2 : (l.drop (2 ^ ps.length)).length = 2 ^ ps.length := by
    rw [List.length_drop, h, pow_succ]; omega
  unfold foldTop
  rw [h2, eval_zip p ps _ _ l1 l2]
  conv_lhs => rw [← List.take_append_drop (2 ^ ps.length) l]
  rw [eval_append _ _ _ _ l1 l2]
  ring

theorem foldTop_length (p : EF) (l : List EF) (h : l.length % 2 = 0) :
    (foldTop p l).length = l.length / 2 := by
  unfold foldTop
  rw [List.length_zipWith, List.length_take, List.length_drop]; omega

theorem foldTop_getD (p : EF) (l : List EF) (k : ℕ) (hk : k < l.length / 2)
    (h : l.length % 2 = 0) :
    (foldTop p l).getD k 0 = l.getD k 0 + p * (l.getD (k + l.length / 2) 0 - l.getD k 0) := by
  unfold foldTop
  have h1 : k < (l.take (l.length / 2)).length := by rw [List.length_take]; omega
  have h2 : k < (l.drop (l.length / 2)).length := by rw [List.length_drop]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_zipWith, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    List.getElem?_eq_getElem (show k < l.length by omega),
    List.getElem?_eq_getElem (show k + l.length / 2 < l.length by omega)]
  simp only [Option.getD_some, List.getElem_take, List.getElem_drop]
  congr 4
  exact Nat.add_comm _ _

set_option maxHeartbeats 3200000 in
/-- What `foldLeaf` does once the row is in the memory: it checks the width against the point,
folds the table coordinate by coordinate, and gives the free memory back. -/
theorem foldLeaf_tail (henv : env.self.funs = funs)
    {row len off width point ptr scr arr v14 : Word}
    {ps es : List EF} {Q : Flow → List Word → Machine → Prop}
    (hel : ∀ k, k < es.length → m.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (es.getD k 0))
    (hlen : m.load arr = width) (hes : es.length = width.toNat)
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hpa : point.toNat + 32 + 32 * ps.length ≤ arr.toNat)
    (ha : arr.toNat + 32 + 32 * width.toNat < 2 ^ 64)
    (h : ∀ l' m', l'.getD 6 0 = packed (evalMultilinearByEvals es ps) →
      width.toNat = 2 ^ ps.length → m'.load 64#256 = scr →
      (∀ i, i < arr.toNat → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q .next l' m') :
    SExecs R env (fun_foldLeaf.body.drop 6)
      [row, len, off, width, point, ptr, 0, 0, 0, 0, 0, 0, scr, arr, v14,
        0, 0, 0, 0, 0, 0, 0, 0] m Q := by
  simp only [fun_foldLeaf, List.drop_succ_cons, List.drop_zero]
  yul_run using henv
  · yul_vars
    rename_i w19 w20 w21 w20b w22 h22 ht1 h19 h20 hnz h21 hgt h20b hz ht2 heq
    subst h22 h19
    have hn : (m.load point).toNat = ps.length := by rw [hpt.1, List.length_map]
    have hw : width = 1#256 <<< ps.length := by
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
        not_not, hlen, hn] at heq
      exact heq
    have hw0 : width ≠ 0 := by
      intro h0
      rw [h20, hlen, h0] at hnz
      exact hnz (by decide)
    have hn256 : ps.length < 256 := by
      by_contra hc
      refine hw0 (BitVec.eq_of_toNat_eq ?_)
      rw [hw, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_zero_of_dvd (by
        rw [show (1#256 : Word).toNat = 1 from rfl, Nat.one_mul]
        exact Nat.pow_dvd_pow 2 (by omega))
    have hwn : width.toNat = 2 ^ ps.length := by
      rw [hw, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
        Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hn256)
    refine SExecs.loop ?_
    refine STurns.inv (fun l m2 => ∃ (j : ℕ) (es' : List EF) (a b c d e f : Word),
        l = [row, len, off, width, point, ptr, 0, 0, 0, 0, 0, 0, scr, arr, v14, BitVec.ofNat 256 (2 ^ (ps.length - j)), a, b, BitVec.ofNat 256 j, c, d, e, f] ∧
        j ≤ ps.length ∧ es'.length = 2 ^ (ps.length - j) ∧
        (∀ k, k < es'.length →
          m2.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (es'.getD k 0)) ∧
        evalMultilinearByEvals es' (ps.drop j) = evalMultilinearByEvals es ps ∧
        m2.load arr = width ∧ (∀ i, i < arr.toNat → m2.byte i = m.byte i)) ?_ ?_
    · refine ⟨0, es, w20b, w21, 0, 0, 0, 0, ?_, Nat.zero_le _, by rw [hes, hwn]; rfl, hel, rfl,
        hlen, fun _ _ => rfl⟩
      rw [hlen, Nat.sub_zero, ← hwn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rintro l m2 ⟨j, es', a, b, c, d, e, f, rfl, hj, hl', hel', hev, hlen', hk⟩
    have hpl : m2.load point = m.load point :=
      load_kept fun i h1 h2 => hk i (by omega)
    have hjn : (BitVec.ofNat 256 j : Word).toNat = j := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    yul_run using henv
    · yul_vars
      exact absurd ‹1#256 = 0› (by decide)
    · yul_vars
      rename_i _ _ hbrk
      rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
        hjn, hpl, hn] at hbrk
      have hjeq : j = ps.length := by omega
      subst hjeq
      rw [Nat.sub_self, pow_zero] at hl'
      refine memory_array_index_access_struct_Statement_dyn_44558_spec fun _ => ?_
      rw [one_one]
      intro _ w hw
      yul_run
      yul_vars
      have e0 := hel' 0 (by omega)
      rw [show (BitVec.ofNat 256 0 <<< 5 : Word) = 0#256 from rfl, BitVec.add_zero] at e0
      refine h _ _ ?_ hwn (Machine.load_store _ _ _) fun i hi hni => ?_
      · show w = _
        rw [hw, e0, ← hev, List.drop_length]
        match es', hl' with
        | [x], _ => rfl
      · rw [Machine.byte_store_ne _ _ (by have := c64; omega)]
        exact hk i hi
    · yul_vars
      rename_i _ w19 w23 h23 _ hlt h19
      subst h23
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
        BitVec.lt_def, hjn, hpl, hn] at hlt
      obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ (ps.length - j - 1) := ⟨_, rfl⟩
      have h2H : 2 ^ (ps.length - j) = 2 * H := by
        rw [hH, ← pow_succ']; congr 1; omega
      have hH255 : H < 2 ^ 255 := by
        rw [hH]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have e19 : w19 = BitVec.ofNat 256 H := by
        refine BitVec.eq_of_toNat_eq ?_
        rw [h19, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow, h2H]
        omega
      subst e19
      have h2Hw : 2 * H ≤ width.toNat := by
        rw [hwn, ← h2H]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h2H] at hl'
      refine SExecs.loop ?_
      refine STurns.inv (fun l m3 => ∃ (i : ℕ) (c' d' e' : Word),
          l = [row, len, off, width, point, ptr, 0, 0, 0, 0, 0, 0, scr, arr, v14, BitVec.ofNat 256 H, a, b, BitVec.ofNat 256 j, BitVec.ofNat 256 i, c', d',
            e'] ∧ i ≤ H ∧
          (∀ k, k < i → m3.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) =
            packed (es'.getD k 0 + ps.getD j 0 * (es'.getD (k + H) 0 - es'.getD k 0))) ∧
          (∀ k, i ≤ k → k < 2 * H →
            m3.load (arr + BitVec.ofNat 256 k <<< 5 + 32#256) = packed (es'.getD k 0)) ∧
          m3.load arr = width ∧ (∀ i, i < arr.toNat → m3.byte i = m.byte i)) ?_ ?_
      · exact ⟨0, d, e, f, rfl, Nat.zero_le _, fun k hk0 => absurd hk0 (Nat.not_lt_zero _),
          fun k _ hk2 => hel' k (by omega), hlen', hk⟩
      rintro l m3 ⟨i, c', d', e', rfl, hi, hnew, hold, hlen3, hk3⟩
      have hiN : (BitVec.ofNat 256 i : Word).toNat = i := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hHN : (BitVec.ofNat 256 H : Word).toNat = H := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      yul_run using henv
      · yul_vars
        rename_i w22 hc h22
        rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hiN, hHN] at hc
        have hiH : i = H := by omega
        subst hiH
        have hjlt : j < ps.length := hlt
        have hdrop : ps.drop j = ps.getD j 0 :: ps.drop (j + 1) := by
          rw [List.getD_eq_getElem _ _ hjlt]; exact List.drop_eq_getElem_cons hjlt
        have hmod : es'.length % 2 = 0 := by omega
        have hhalf : es'.length / 2 = i := by omega
        refine fun _ => ⟨j + 1, foldTop (ps.getD j 0) es', a, b, BitVec.ofNat 256 i, c', d', e',
          ?_, hjlt, ?_, fun k hk0 => ?_, ?_, hlen3, hk3⟩
        · rw [h22, BitVec.ofNat_add, hH]; rfl
        · rw [foldTop_length _ _ hmod, hhalf, hH]; rfl
        · rw [foldTop_length _ _ hmod, hhalf] at hk0
          rw [foldTop_getD _ _ _ (by omega) hmod, hhalf]
          exact hnew k hk0
        · rw [← hev, hdrop]
          refine (eval_foldTop _ _ _ ?_).symm
          rw [hl', List.length_drop, hH, pow_succ']
          rfl
      · yul_vars
        rename_i hc
        rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hiN, hHN] at hc
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w24 h24
        yul_run using henv
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w25 h25
        yul_run using henv
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        intro _ w26 h26
        yul_run using henv
        refine fun_sub_b_spec ?_
        rw [one_one]
        yul_run using henv
        refine fun_mulPacked_spec ?_
        rw [one_one]
        yul_run using henv
        refine fun_add_b_spec ?_
        rw [one_one]
        yul_run using henv
        refine index_dyn_spec fun _ => ?_
        rw [one_one]
        yul_run
        yul_vars
        rename_i w23 h23
        have e24 : w24 = packed (es'.getD i 0) := by rw [h24]; exact hold i (Nat.le_refl _) (by omega)
        have e25 : w25 = packed (es'.getD (i + H) 0) := by
          rw [h25, ← BitVec.ofNat_add]; exact hold (i + H) (by omega) (by omega)
        have e26 : w26 = packed (ps.getD j 0) := by
          have hq := elem_toNat (p := point) (j := j) (by omega)
          rw [h26, load_kept fun k h1 h2 => hk3 k (by omega), hpt.2.2 j (by rw [List.length_map]; exact hlt),
            List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map,
            List.getD_eq_getElem _ _ hlt]
        have hqi := elem_toNat (p := arr) (j := i) (by omega)
        refine fun _ => ⟨i + 1, w24, w25, w26, by rw [h23, BitVec.ofNat_add], hc, fun k hk0 => ?_,
          fun k hk1 hk2 => ?_, ?_, fun k hk0 => ?_⟩
        · by_cases hki : k = i
          · rw [hki, Machine.load_store, e24, e25, e26, subW_packed, mulW_packed, addW_packed]
          · have hqk := elem_toNat (p := arr) (j := k) (by omega)
            rw [Machine.load_store_ne _ _ (by omega)]
            exact hnew k (by omega)
        · have hqk := elem_toNat (p := arr) (j := k) (by omega)
          rw [Machine.load_store_ne _ _ (by omega)]
          exact hold k (by omega) hk2
        · rw [Machine.load_store_ne _ _ (by omega)]
          exact hlen3
        · rw [Machine.byte_store_ne _ _ (by omega)]
          exact hk3 k hk0
  · yul_vars
    rename_i _ _ _ _ _ h0 hc _ _
    rw [h0] at hc
    exact absurd hc (by decide)

/-- An array stays where the bytes below a bound stay. -/
theorem arr_kept {m m' : Machine} {p : Word} {ws : List Word} {B : ℕ} (h : Arr m p ws)
    (hp : 96 ≤ p.toNat) (hB : p.toNat + 32 + 32 * ws.length ≤ B)
    (hk : ∀ i, i < B → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) : Arr m' p ws := by
  refine ⟨?_, h.2.1, fun j hj => ?_⟩
  · rw [load_kept fun i h1 h2 => hk i (by omega) (by omega)]; exact h.1
  · have hq := elem_toNat (p := p) (j := j) (by have := h.2.1; omega)
    rw [load_kept fun i h1 h2 => hk i (by omega) (by omega)]
    exact h.2.2 j hj

theorem extRow_length (cd : Array UInt8) (p n : ℕ) : (extRow cd p n).length = n := by
  unfold extRow; rw [List.length_map, List.length_range]

theorem extRow_getD (cd : Array UInt8) (p n k : ℕ) (hk : k < n) :
    (extRow cd p n).getD k 0 = extAtBE cd (p + 20 * k) := by
  unfold extRow
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hk),
    List.getElem_map, List.getElem_range]

/-- A word's five lanes are the word, less its low 96 bits. -/
theorem top_lanes (v : Word) :
    (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256).toNat = lanes5 (ln v 0) (ln v 1) (ln v 2) (ln v 3) (ln v 4) := by
  have hv := v.isLt
  rw [BitVec.toNat_and, show (115792089237316195423570985008687907853269984665561335876943319670319585689600#256 : Word).toNat = (2 ^ 160 - 1) * 2 ^ 96 from by decide, and_field]
  unfold ln lanes5
  have e0 : v.toNat / 2 ^ (224 - 32 * 0) = v.toNat / 2 ^ 96 / 2 ^ 128 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have e1 : v.toNat / 2 ^ (224 - 32 * 1) = v.toNat / 2 ^ 96 / 2 ^ 96 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have e2 : v.toNat / 2 ^ (224 - 32 * 2) = v.toNat / 2 ^ 96 / 2 ^ 64 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have e3 : v.toNat / 2 ^ (224 - 32 * 3) = v.toNat / 2 ^ 96 / 2 ^ 32 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have e4 : v.toNat / 2 ^ (224 - 32 * 4) = v.toNat / 2 ^ 96 := rfl
  rw [e0, e1, e2, e3, e4]
  have ht : v.toNat / 2 ^ 96 < 2 ^ 160 := by omega
  generalize v.toNat / 2 ^ 96 = t at ht
  omega

/-- The word `foldLeaf` keeps of an extension element read from the call's data. -/
theorem ext_word (cd : Array UInt8) (q : ℕ) (h : ∀ i, i < 5 → u32be cd (q + 4 * i) < 2130706433) :
    wordOfBytes (readBytes cd q 32) &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256 = packed (extAtBE cd q) := by
  have hc : ∀ i, i < 5 → (((u32be cd (q + 4 * i) : ℕ) : F)).val = u32be cd (q + 4 * i) :=
    fun i hi => (val_of_cast rfl).symm.trans (Nat.mod_eq_of_lt (h i hi))
  apply BitVec.eq_of_toNat_eq
  rw [top_lanes, packed_lanes, ln_cd cd q 0 (by norm_num), ln_cd cd q 1 (by norm_num),
    ln_cd cd q 2 (by norm_num), ln_cd cd q 3 (by norm_num), ln_cd cd q 4 (by norm_num)]
  simp only [extAtBE]
  rw [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num),
    hc 4 (by norm_num)]

set_option maxHeartbeats 3200000 in
/-- `foldLeaf` of a row of extension elements of any other width, where the row's numbers are
elements (the Merkle decoder checks them): the Lean verifier's fold of the row at the point. -/
theorem fun_foldLeaf_ext (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {row len off width point ptr : Word} {ps : List EF}
    {Q : List Word → Machine → Prop}
    (h16 : width ≠ 16#256) (h32 : width ≠ 32#256)
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hpf : point.toNat + 32 + 32 * ps.length ≤ free m)
    (hrow : row.toNat + off.toNat + 20 * width.toNat ≤ 2 ^ 256)
    (hok : rowOk env.calldata (row.toNat + off.toNat) (5 * width.toNat))
    (h : ∀ m', width.toNat = 2 ^ ps.length → m'.load 64#256 = m.load 64#256 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [packed (evalMultilinearByEvals
        (extRow env.calldata (row.toNat + off.toNat) width.toNat) ps)] m') :
    SCall R env fun_foldLeaf [row, len, off, width, point, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_foldLeaf, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  all_goals yul_vars
  all_goals try
    first
    | exact absurd (decide_eq_true_iff.mp (bool_ne_zero.mp (by assumption))) h16
    | exact absurd (decide_eq_true_iff.mp (bool_ne_zero.mp (by assumption))) h32
  · rename_i scr hscr _ _
    subst hscr
    refine allocate_zero_d_spec henv hcd hf fun m0 hF hF64 => ?_
    rw [one_one]
    intro arr harr
    subst harr
    yul_run using henv
    yul_vars
    rename_i w14 h14
    subst h14
    have hfm : free m = (m.load 64#256).toNat := rfl
    have hFf := hF.free
    refine SExecs.loop ?_
    refine STurns.inv (fun l m1 => ∃ (i : ℕ),
        l = [row, len, off, width, point, ptr, 0, 0, 0, 0, 0, 0, m.load 64#256,
          m.load 64#256, BitVec.ofNat 256 i, 0, 0, 0, 0, 0, 0, 0, 0] ∧
        i ≤ width.toNat ∧
        (∀ k, k < i → m1.load (m.load 64#256 + BitVec.ofNat 256 k <<< 5 + 32#256) =
          packed (extAtBE env.calldata (row.toNat + off.toNat + 20 * k))) ∧
        m1.load (m.load 64#256) = width ∧
        (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m1.byte i = m.byte i)) ?_ ?_
    · exact ⟨0, rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _), hF.len, hF.kept⟩
    rintro l m1 ⟨i, rfl, hi, hel, hlen1, hk1⟩
    have hiN : (BitVec.ofNat 256 i : Word).toNat = i := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := width.isLt; omega)
    iterate 4 yul_step
    · rename_i hc
      yul_vars
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hiN] at hc
      have hiw : i = width.toNat := by omega
      subst hiw
      rw [andThen_next]
      refine foldLeaf_tail henv (ps := ps)
        (es := extRow env.calldata (row.toNat + off.toNat) width.toNat) (fun k hk => ?_) hlen1
        (extRow_length _ _ _)
        (arr_kept hpt hp96 (by rw [List.length_map]; exact hpf) hk1) hp96
        (by rw [← hfm]; exact hpf) (by omega) fun l' m' h7 hw h64 hkept => ?_
      · rw [extRow_length] at hk
        rw [extRow_getD _ _ _ _ hk]
        exact hel k hk
      · show Q [l'.getD 6 0] m'
        rw [h7]
        exact h m' hw h64 fun k hk hn => (hkept k (by omega) hn).trans (hk1 k hk hn)
    · yul_run using henv
      yul_vars
      rename_i hlt
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hiN] at hlt
      have haddr : (row + off + BitVec.ofNat 256 i * 20#256).toNat =
          row.toNat + off.toNat + 20 * i := by
        have e2 : (BitVec.ofNat 256 i * 20#256 : Word).toNat = 20 * i := by
          rw [BitVec.toNat_mul, hiN]
          show i * 20 % 2 ^ 256 = _
          omega
        rw [BitVec.toNat_add, BitVec.toNat_add, e2]; omega
      rw [haddr]
      refine index_dyn_spec fun _ => ?_
      rw [one_one]
      yul_run
      yul_vars
      rename_i w15 h15
      have hqi := elem_toNat (p := m.load 64#256) (j := i) (by omega)
      refine fun _ => ⟨i + 1, by rw [h15, BitVec.ofNat_add], hlt, fun k hk0 => ?_, ?_,
        fun k hk0 hn => ?_⟩
      · by_cases hki : k = i
        · rw [hki, Machine.load_store]
          refine ext_word _ _ fun t ht => ?_
          have hu := hok (5 * i + t) (by omega)
          rw [show row.toNat + off.toNat + 4 * (5 * i + t) =
            row.toNat + off.toNat + 20 * i + 4 * t from by omega] at hu
          exact hu
        · have hqk := elem_toNat (p := m.load 64#256) (j := k) (by omega)
          rw [Machine.load_store_ne _ _ (by omega)]
          exact hel k (by omega)
      · rw [Machine.load_store_ne _ _ (by omega)]
        exact hlen1
      · rw [Machine.byte_store_ne _ _ (by omega)]
        exact hk1 k hk0 hn


/-- Both halves include their factor for the leading coordinate. -/
def PrepRow (m : Machine) (ptr : Word) (ps : List EF) : Prop :=
  (ps.length = 4 → RowW m ptr (eqWeight ps)) ∧
    (ps.length = 5 → RowW m ptr (eqWeight ps) ∧
      RowW m (ptr + 1536#256) (fun j => eqWeight ps (16 + j)))

/-- `foldLeaf` of a row of extension elements, whatever the width: the Lean verifier's fold of
the row at the point. -/
theorem fun_foldLeaf_ext_any (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {row len off width point ptr : Word} {ps : List EF}
    {Q : List Word → Machine → Prop}
    (hpt : Arr m point (ps.map packed)) (hp96 : 96 ≤ point.toNat)
    (hpf : point.toNat + 32 + 32 * ps.length ≤ free m)
    (hw : width.toNat = 2 ^ ps.length) (hprep : PrepRow m ptr ps)
    (hrow : row.toNat + len.toNat < 2 ^ 256) (hoff : off.toNat + 20 * width.toNat ≤ len.toNat)
    (hok : rowOk env.calldata (row.toNat + off.toNat) (5 * width.toNat))
    (h : ∀ m', m'.load 64#256 = m.load 64#256 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [packed (evalMultilinearByEvals
        (extRow env.calldata (row.toNat + off.toNat) width.toNat) ps)] m') :
    SCall R env fun_foldLeaf [row, len, off, width, point, ptr] m Q := by
  by_cases h4 : ps.length = 4
  · have hw16 : width = 16#256 := BitVec.eq_of_toNat_eq (by rw [hw, h4]; rfl)
    subst hw16
    exact fun_foldLeaf_ext16 henv h4 (hprep.1 h4) hrow fun _ _ => h m rfl fun _ _ _ => rfl
  by_cases h5 : ps.length = 5
  · have hw32 : width = 32#256 := BitVec.eq_of_toNat_eq (by rw [hw, h5]; rfl)
    subst hw32
    exact fun_foldLeaf_ext32 henv h5 (hprep.2 h5).1 (hprep.2 h5).2 hrow
      fun _ _ => h m rfl fun _ _ _ => rfl
  · have h16 : width ≠ 16#256 := fun e => h4 (by
      rw [e] at hw
      exact (Nat.pow_right_injective (Nat.le_refl 2) (hw.symm.trans (by rfl : (16#256 : Word).toNat = 2 ^ 4))))
    have h32 : width ≠ 32#256 := fun e => h5 (by
      rw [e] at hw
      exact (Nat.pow_right_injective (Nat.le_refl 2) (hw.symm.trans (by rfl : (32#256 : Word).toNat = 2 ^ 5))))
    exact fun_foldLeaf_ext henv hcd hf h16 h32 hpt hp96 hpf (by omega) hok fun m' _ => h m'

end ZkEvm
