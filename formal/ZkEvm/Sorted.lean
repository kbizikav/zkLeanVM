module

public import ZkEvm.Merkle

@[expose] public section

/-!
# The contracts sort the indices they open

`_sortedUnique` sorts the query indices by insertion, each with the place it stood at in its
low sixteen bits, then writes the distinct indices over the keys and, for each query, which of
them is its own. What the opening needs of it is only that last: every index given is in the
new list at the place `rows` says (`fun_sortedUnique_spec`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-- An index and where it stood, in one word: what the contracts sort. -/
def keyOf (v : Word) (t : ℕ) : Word := v <<< 16 ||| BitVec.ofNat 256 t

/-- The key as a number. -/
theorem keyOf_toNat {v : Word} {t : ℕ} (hv : v.toNat < 2 ^ 240) (ht : t < 65536) :
    (keyOf v t).toNat = 2 ^ 16 * v.toNat + t := by
  rw [keyOf, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : t < 2 ^ 16), Nat.shiftLeft_eq]
  omega

/-- The index of a key. -/
theorem keyOf_shr {v : Word} {t : ℕ} (hv : v.toNat < 2 ^ 240) (ht : t < 65536) :
    keyOf v t >>> 16 = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, keyOf_toNat hv ht]
  omega

/-- Where a key's index stood, as an offset into `rows`. -/
theorem keyOf_low {v : Word} {t : ℕ} (hv : v.toNat < 2 ^ 240) (ht : t < 65536) :
    keyOf v t <<< 5 &&& 2097120#256 = BitVec.ofNat 256 t <<< 5 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, keyOf_toNat hv ht,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    show 2097120 % 2 ^ 256 = 2097120 from rfl, and_split 5,
    show 2097120 % 2 ^ 5 = 0 from rfl, Nat.and_zero,
    show 2097120 / 2 ^ 5 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Keys of different places differ. -/
theorem keyOf_inj {v v' : Word} {t t' : ℕ} (hv : v.toNat < 2 ^ 240) (ht : t < 65536)
    (hv' : v'.toNat < 2 ^ 240) (ht' : t' < 65536) (h : keyOf v t = keyOf v' t') : t = t' := by
  have := congrArg BitVec.toNat h
  rw [keyOf_toNat hv ht, keyOf_toNat hv' ht'] at this
  omega

/-- A flag kept through a check. -/
theorem and_bool {a : Word} {b : Bool} (h : a &&& Evm.bool b ≠ 0) : a ≠ 0 ∧ b = true := by
  cases b
  · exact absurd (show a &&& 0#256 = 0 from BitVec.and_zero) h
  · exact ⟨fun ha => h (by rw [ha]; exact BitVec.zero_and), rfl⟩

/-- A word less 32. -/
theorem sub32 {x : Word} (h : 32 ≤ x.toNat) :
    (x + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat =
      x.toNat - 32 := by
  have := x.isLt
  rw [BitVec.toNat_add, show (115792089237316195423570985008687907853269984665640564039457584007913129639904#256 : Word).toNat = 2 ^ 256 - 32 from rfl]
  omega

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

set_option maxHeartbeats 1600000 in
/-- `_sortedUnique`: a new array that begins with `unique` indices, and in `rows`, for each
index given, a place below `unique` at which the new array holds it. That the new array is in
order and without repeats is not said: nothing that follows needs it. -/
theorem fun_sortedUnique_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {height indices rows : Word} {Q : List Word → Machine → Prop}
    (hH : height.toNat ≤ 240)
    (hI : 96 ≤ indices.toNat ∧ indices.toNat + 32 + 32 * (m.load indices).toNat ≤ free m)
    (hR : 96 ≤ rows.toNat ∧ rows.toNat + 32 + 32 * (m.load indices).toNat ≤ free m)
    (h : ∀ m' unique, m'.load (m.load 64#256) = m.load indices →
      unique.toNat ≤ (m.load indices).toNat →
      (∀ t, t < (m.load indices).toNat →
        (m'.load (rows + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat < unique.toNat ∧
        m'.load (m.load 64#256 + m'.load (rows + BitVec.ofNat 256 t <<< 5 + 32#256) <<< 5 + 32#256) =
          m.load (indices + BitVec.ofNat 256 t <<< 5 + 32#256)) →
      free m' = free m + 32 + 32 * (m.load indices).toNat →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) →
        ¬(rows.toNat + 32 ≤ i ∧ i < rows.toNat + 32 + 32 * (m.load indices).toNat) →
        m'.byte i = m.byte i) →
      Q [m.load 64#256, unique] m') :
    SCall R env fun_sortedUnique [height, indices, rows] m Q := by
  refine SCall.intro ?_
  simp only [fun_sortedUnique, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  rename_i v4 h4 vc t1 hc hlt
  subst v4 vc
  replace hlt := bool_bool_zero.mp hlt
  rw [decide_eq_true_iff, BitVec.lt_def] at hlt
  refine allocate_zero_spec henv hcd hf fun m0 hF hF64 => ?_
  intro w hw
  subst hw
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hlen := hF.len
  have hfree := hF.free
  have hkept := hF.kept
  clear hF
  generalize m.load 64#256 = S at *
  generalize m.load indices = cnt at *
  replace hlt : cnt.toNat < 65536 := hlt
  have sA : ∀ t, t ≤ cnt.toNat → (S + BitVec.ofNat 256 t <<< 5 + 32#256).toNat = S.toNat + 32 * t + 32 := fun t ht =>
    elem_toNat (by omega)
  have iA : ∀ t, t ≤ cnt.toNat → (indices + BitVec.ofNat 256 t <<< 5 + 32#256).toNat = indices.toNat + 32 * t + 32 :=
    fun t ht => elem_toNat (by omega)
  have rA : ∀ t, t ≤ cnt.toNat → (rows + BitVec.ofNat 256 t <<< 5 + 32#256).toNat = rows.toNat + 32 * t + 32 :=
    fun t ht => elem_toNat (by omega)
  have nA : ∀ t, t ≤ cnt.toNat → (BitVec.ofNat 256 t : Word).toNat = t := fun t ht => by
    rw [BitVec.toNat_ofNat]
    omega
  have hlim : (1#256 <<< height.toNat : Word).toNat ≤ 2 ^ 240 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
      Nat.one_mul]
    exact le_trans (Nat.mod_le _ _) (Nat.pow_le_pow_right (by norm_num) hH)
  yul_run using henv
  yul_vars
  rename_i v6 h6 v7 v8 v9 h9 h7 h8
  subst v6 v7 v8 v9
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (i : ℕ) (kf : ℕ → Word)
      (inR w10 w11 w12 w13 w14 w15 w16 w17 w18 : Word),
      l = [height, indices, rows, S, 0#256, cnt, inR, 1#256 <<< height.toNat, S + 32#256,
        BitVec.ofNat 256 i, w10, w11, w12, w13, w14, w15, w16, w17, w18] ∧ i ≤ cnt.toNat ∧
      (∀ t, t < i → m1.load (S + BitVec.ofNat 256 t <<< 5 + 32#256) = kf t) ∧
      (∀ t, t < i → ∃ t', t' < i ∧ kf t = keyOf (m.load (indices + BitVec.ofNat 256 t' <<< 5 + 32#256)) t') ∧
      (∀ t', t' < i → ∃ t, t < i ∧ kf t = keyOf (m.load (indices + BitVec.ofNat 256 t' <<< 5 + 32#256)) t') ∧
      (inR ≠ 0#256 → ∀ t, t < i → (m.load (indices + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat < 2 ^ 240) ∧
      (∀ b, ¬(S.toNat + 32 ≤ b ∧ b < S.toNat + 32 + 32 * cnt.toNat) → m1.byte b = m0.byte b))
    ⟨0, fun _ => 0#256, 1#256, 0#256, 0#256, 0#256, 0#256, 0#256, 0#256, 0#256, 0#256, 0#256, rfl,
      Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero _),
      fun t ht => absurd ht (Nat.not_lt_zero _), fun t ht => absurd ht (Nat.not_lt_zero _),
      fun _ t ht => absurd ht (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?_
  rintro l m1 ⟨i, kf, inR, w10, w11, w12, w13, w14, w15, w16, w17, w18, rfl, hic, hkf, hk1, hk2,
    hin, hfr⟩
  yul_run using henv
  swap
  · -- an index is put among those before it
    yul_vars
    rename_i v10 v11 v6 v12 v13 hc h10 t1 h11 h6 h12 h13
    subst v10 v11 v6 v12 v13
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, nA i hic] at hc
    have hidx : m1.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) = m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) := by
      have a := iA i hic
      exact Machine.load_congr fun b hb => by rw [hfr _ (by omega), hkept _ (by omega) (by omega)]
    rw [hidx]
    have close : ∀ (s : ℕ) (m2 : Machine), s ≤ i →
        (∀ t, t < s → m2.load (S + BitVec.ofNat 256 t <<< 5 + 32#256) = kf t) →
        (∀ t, s ≤ t → t < i → m2.load (S + BitVec.ofNat 256 (t + 1) <<< 5 + 32#256) = kf t) →
        (∀ b, ¬(S.toNat + 32 ≤ b ∧ b < S.toNat + 32 + 32 * cnt.toNat) → m2.byte b = m0.byte b) →
        (∀ t, t < i + 1 → (m2.store (S + BitVec.ofNat 256 s <<< 5 + 32#256) (m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) <<< 16 ||| BitVec.ofNat 256 i)).load (S + BitVec.ofNat 256 t <<< 5 + 32#256) = (if t < s then kf t else if t = s then (m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) <<< 16 ||| BitVec.ofNat 256 i) else kf (t - 1))) ∧
        (∀ t, t < i + 1 → ∃ t', t' < i + 1 ∧ (if t < s then kf t else if t = s then (m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) <<< 16 ||| BitVec.ofNat 256 i) else kf (t - 1)) = keyOf (m.load (indices + BitVec.ofNat 256 t' <<< 5 + 32#256)) t') ∧
        (∀ t', t' < i + 1 → ∃ t, t < i + 1 ∧ (if t < s then kf t else if t = s then (m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) <<< 16 ||| BitVec.ofNat 256 i) else kf (t - 1)) = keyOf (m.load (indices + BitVec.ofNat 256 t' <<< 5 + 32#256)) t') ∧
        (∀ b, ¬(S.toNat + 32 ≤ b ∧ b < S.toNat + 32 + 32 * cnt.toNat) → (m2.store (S + BitVec.ofNat 256 s <<< 5 + 32#256) (m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) <<< 16 ||| BitVec.ofNat 256 i)).byte b = m0.byte b) := by
      intro s m2 hs h1 h2 h3
      have as := sA s (by omega)
      refine ⟨fun t ht => ?_, fun t ht => ?_, fun t' ht' => ?_, fun b hb => ?_⟩
      · have at_ := sA t (by omega)
        by_cases c1 : t < s
        · rw [ite_eq_left c1, Machine.load_store_ne _ _ (by omega)]
          exact h1 t c1
        · by_cases c2 : t = s
          · rw [ite_eq_right c1, ite_eq_left c2, c2, Machine.load_store]
          · rw [ite_eq_right c1, ite_eq_right c2, Machine.load_store_ne _ _ (by omega)]
            have := h2 (t - 1) (by omega) (by omega)
            rwa [show t - 1 + 1 = t from by omega] at this
      · by_cases c1 : t < s
        · obtain ⟨t', ht', e⟩ := hk1 t (by omega)
          exact ⟨t', by omega, by rw [ite_eq_left c1]; exact e⟩
        · by_cases c2 : t = s
          · exact ⟨i, by omega, by rw [ite_eq_right c1, ite_eq_left c2]; rfl⟩
          · obtain ⟨t', ht', e⟩ := hk1 (t - 1) (by omega)
            exact ⟨t', by omega, by rw [ite_eq_right c1, ite_eq_right c2]; exact e⟩
      · by_cases c : t' = i
        · exact ⟨s, by omega, by rw [ite_eq_right (Nat.lt_irrefl s), ite_eq_left rfl, c]; rfl⟩
        · obtain ⟨t, ht, e⟩ := hk2 t' (by omega)
          by_cases c1 : t < s
          · exact ⟨t, by omega, by rw [ite_eq_left c1]; exact e⟩
          · exact ⟨t + 1, by omega, by
              rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]; exact e⟩
      · rw [Machine.byte_store_ne _ _ (by omega)]
        exact h3 b hb
    have hinr : inR &&& Evm.bool (decide (m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) < 1#256 <<< height.toNat)) ≠ 0#256 →
        ∀ t, t < i + 1 → (m.load (indices + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat < 2 ^ 240 := by
      intro hne t ht
      obtain ⟨ha, hb⟩ := and_bool hne
      rw [decide_eq_true_iff, BitVec.lt_def] at hb
      by_cases c : t < i
      · exact hin ha t c
      · have e : t = i := by omega
        rw [e]
        exact lt_of_lt_of_le hb hlim
    refine SExecs.loop ?_
    refine STurns.inv (fun l m2 => ∃ (s : ℕ) (w14 : Word),
        l = [height, indices, rows, S, 0#256, cnt,
          inR &&& Evm.bool (decide (m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) < 1#256 <<< height.toNat)), 1#256 <<< height.toNat,
          S + 32#256, BitVec.ofNat 256 i, BitVec.ofNat 256 i <<< 5, m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256), m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) <<< 16 ||| BitVec.ofNat 256 i,
          S + BitVec.ofNat 256 s <<< 5 + 32#256, w14, w15, w16, w17, w18] ∧ s ≤ i ∧
        (∀ t, t < s → m2.load (S + BitVec.ofNat 256 t <<< 5 + 32#256) = kf t) ∧
        (∀ t, s ≤ t → t < i → m2.load (S + BitVec.ofNat 256 (t + 1) <<< 5 + 32#256) = kf t) ∧
        (∀ b, ¬(S.toNat + 32 ≤ b ∧ b < S.toNat + 32 + 32 * cnt.toNat) → m2.byte b = m0.byte b))
      ⟨i, w14, rfl, Nat.le_refl _, hkf, fun t h1 h2 => absurd h2 (Nat.not_lt_of_le h1), hfr⟩ ?_
    rintro l m2 ⟨s, w14', rfl, hsi, h1, h2, h3⟩
    have as := sA s (by omega)
    have e32 : (S + 32#256).toNat = S.toNat + 32 := toNat_addLit (by omega)
    yul_run using henv
    · -- the first place is reached
      yul_vars
      rename_i vi hc0 t2 hvi
      subst vi
      obtain ⟨c1, c2, c3, c4⟩ := close s m2 hsi h1 h2 h3
      exact fun _ => ⟨i + 1, fun t => (if t < s then kf t else if t = s then (m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) <<< 16 ||| BitVec.ofNat 256 i) else kf (t - 1)), _, _, _, _, _, _, _, _, _, _,
        by rw [BitVec.ofNat_add], hc, c1, c2, c3, hinr, c4⟩
    · -- a smaller one is before
      yul_vars
      rename_i v14 vi hc0 t2 h14 hlt2 t3 hvi
      subst v14 vi
      obtain ⟨c1, c2, c3, c4⟩ := close s m2 hsi h1 h2 h3
      exact fun _ => ⟨i + 1, fun t => (if t < s then kf t else if t = s then (m.load (indices + BitVec.ofNat 256 i <<< 5 + 32#256) <<< 16 ||| BitVec.ofNat 256 i) else kf (t - 1)), _, _, _, _, _, _, _, _, _, _,
        by rw [BitVec.ofNat_add], hc, c1, c2, c3, hinr, c4⟩
    · -- one moves up
      yul_vars
      rename_i v14 vs hc0 t2 h14 hlt2 t3 hvs
      subst v14 vs
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, e32, as] at hc0
      have as' := sA (s - 1) (by omega)
      have e : S + BitVec.ofNat 256 s <<< 5 + 32#256 + 115792089237316195423570985008687907853269984665640564039457584007913129639904#256 = S + BitVec.ofNat 256 (s - 1) <<< 5 + 32#256 :=
        BitVec.eq_of_toNat_eq (by rw [sub32 (by omega), as, as']; omega)
      rw [e, h1 (s - 1) (by omega)]
      refine fun _ => ⟨s - 1, _, rfl, by omega, fun t ht => ?_, fun t ht1 ht2 => ?_, fun b hb => ?_⟩
      · have at_ := sA t (by omega)
        rw [Machine.load_store_ne _ _ (by omega)]
        exact h1 t (by omega)
      · by_cases c : t = s - 1
        · rw [c, show s - 1 + 1 = s from by omega, Machine.load_store]
        · have at_ := sA (t + 1) (by omega)
          rw [Machine.load_store_ne _ _ (by omega)]
          exact h2 t (by omega) ht2
      · rw [Machine.byte_store_ne _ _ (by omega)]
        exact h3 b hb
  yul_vars
  rename_i v15 h15 v16 h16 hc
  subst v15 v16
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, nA i hic] at hc
  have hi : i = cnt.toNat := by omega
  subst i
  by_cases hz : inR = 0#256
  · -- an index out of range: the call reverts at the end
    subst hz
    refine SExecs.loop ?_
    refine STurns.inv (fun l _ => ∃ (u w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 : Word),
        l = [height, indices, rows, S, u, cnt, 0#256, 1#256 <<< height.toNat, S + 32#256, w9, w10,
          w11, w12, w13, w14, w15, w16, w17, w18]) ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ ?_
    rintro l m2 ⟨u, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, rfl⟩
    yul_run using henv
    · yul_vars
      rename_i hx
      exact absurd hx (by decide)
    · yul_vars
      exact fun _ => ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · yul_vars
      exact fun _ => ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
  have hv := hin hz
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (j u : ℕ) (vf : ℕ → Word) (last w17 w18 : Word),
      l = [height, indices, rows, S, BitVec.ofNat 256 u, cnt, inR, 1#256 <<< height.toNat,
        S + 32#256, BitVec.ofNat 256 cnt.toNat, w10, w11, w12, w13, w14, last, BitVec.ofNat 256 j,
        w17, w18] ∧ j ≤ cnt.toNat ∧ u ≤ j ∧
      (∀ t, j ≤ t → t < cnt.toNat → m2.load (S + BitVec.ofNat 256 t <<< 5 + 32#256) = kf t) ∧
      (∀ t, t < u → m2.load (S + BitVec.ofNat 256 t <<< 5 + 32#256) = vf t) ∧
      (u = 0 → last = ~~~0#256) ∧ (0 < u → vf (u - 1) = last) ∧
      (∀ t, t < cnt.toNat → (∃ j', j' < j ∧ kf j' = keyOf (m.load (indices + BitVec.ofNat 256 t <<< 5 + 32#256)) t) →
        (m2.load (rows + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat < u ∧
        vf (m2.load (rows + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat = m.load (indices + BitVec.ofNat 256 t <<< 5 + 32#256)) ∧
      (∀ b, ¬(S.toNat + 32 ≤ b ∧ b < S.toNat + 32 + 32 * cnt.toNat) →
        ¬(rows.toNat + 32 ≤ b ∧ b < rows.toNat + 32 + 32 * cnt.toNat) → m2.byte b = m1.byte b))
    ⟨0, 0, fun _ => 0#256, ~~~0#256, w17, w18, rfl, Nat.zero_le _, Nat.le_refl _,
      fun t _ ht => hkf t ht, fun t ht => absurd ht (Nat.not_lt_zero _), fun _ => rfl,
      fun h0 => absurd h0 (Nat.lt_irrefl 0),
      fun t _ hj => absurd hj.choose_spec.1 (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ ?_
  rintro l m2 ⟨j, u, vf, last, w17', w18', rfl, hjc, huj, hun, hvl, hl0, hl1, hrw, hfr2⟩
  have e64 : (64#256 : Word).toNat = 64 := rfl
  yul_run using henv
  · -- all are read
    yul_vars
    rename_i hcj hx
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, nA j hjc] at hcj
    have hj : j = cnt.toNat := by omega
    subst j
    refine h m2 (BitVec.ofNat 256 u) ?_ ?_ ?_ ?_ ?_
    · rw [← hlen]
      exact Machine.load_congr fun b hb => by rw [hfr2 _ (by omega) (by omega), hfr _ (by omega)]
    · rw [nA u (by omega)]
      omega
    · intro t ht
      obtain ⟨j', hj', e⟩ := hk2 t ht
      obtain ⟨p1, p2⟩ := hrw t ht ⟨j', hj', e⟩
      have e2 := hvl _ p1
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e2
      rw [nA u (by omega), e2, p2]
      exact ⟨p1, rfl⟩
    · rw [← hfree]
      exact congrArg BitVec.toNat (Machine.load_congr fun b hb => by
        rw [e64, hfr2 _ (by omega) (by omega), hfr _ (by omega)])
    · intro b hb1 hb2 hb3
      rw [hfr2 b (by omega) hb3, hfr b (by omega)]
      exact hkept b hb1 hb2
  · -- an index not yet seen: it is the next of the list
    yul_vars
    rename_i vk vv vl vu vj hcj t1 hk hvv hx hvl' t2 hvu t3 hvj
    subst vk vv vl vu vj
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, nA j hjc] at hcj
    obtain ⟨t0, ht0, ek⟩ := hk1 j hcj
    have hv0 := hv t0 ht0
    have ht0' : t0 < 65536 := by omega
    have aj := sA j hjc
    have au := sA u (by omega)
    have ar := rA t0 (by omega)
    rw [hun j (Nat.le_refl _) hcj, ek, keyOf_shr hv0 ht0'] at hx
    rw [hun j (Nat.le_refl _) hcj, ek, keyOf_shr hv0 ht0', keyOf_low hv0 ht0']
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hx
    rw [BitVec.add_assoc (BitVec.ofNat 256 u), show (1#256 : Word) + ~~~0#256 = 0#256 from by decide,
      BitVec.add_zero]
    refine fun _ => ⟨j + 1, u + 1, fun t => if t = u then m.load (indices + BitVec.ofNat 256 t0 <<< 5 + 32#256) else vf t, _, _, _,
      by rw [BitVec.ofNat_add, BitVec.ofNat_add], hcj, by omega, fun t h1 h2 => ?_, fun t ht => ?_,
      fun h0 => absurd h0 (Nat.succ_ne_zero u), fun _ => ?_, fun t ht hex => ?_, fun b hb1 hb2 => ?_⟩
    · have at_ := sA t (by omega)
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact hun t (by omega) h2
    · have at_ := sA t (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      show _ = if t = u then _ else vf t
      by_cases c : t = u
      · rw [ite_eq_left c, c, Machine.load_store]
      · rw [ite_eq_right c, Machine.load_store_ne _ _ (by omega)]
        exact hvl t (by omega)
    · show (if u + 1 - 1 = u then _ else _) = _
      rw [ite_eq_left (by omega)]
    · show ((_ : Machine).load _).toNat < u + 1 ∧ (if _ = u then _ else _) = _
      by_cases c : t = t0
      · rw [c, Machine.load_store, nA u (by omega)]
        exact ⟨Nat.lt_succ_self u, by rw [ite_eq_left rfl]⟩
      · obtain ⟨j', hj', e⟩ := hex
        have hne : j' ≠ j := by
          intro hjj
          rw [hjj, ek] at e
          exact c (keyOf_inj (hv t ht) (by omega) hv0 ht0' e.symm)
        obtain ⟨p1, p2⟩ := hrw t ht ⟨j', by omega, e⟩
        have at_ := rA t (by omega)
        rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
        exact ⟨by omega, by rw [ite_eq_right (by omega)]; exact p2⟩
    · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
      exact hfr2 b hb1 hb2
  · -- the index seen last, again
    yul_vars
    rename_i vk vv vj hcj t1 hk hvv hx t3 hvj
    subst vk vv vj
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, nA j hjc] at hcj
    obtain ⟨t0, ht0, ek⟩ := hk1 j hcj
    have hv0 := hv t0 ht0
    have ht0' : t0 < 65536 := by omega
    have aj := sA j hjc
    have au := sA u (by omega)
    have ar := rA t0 (by omega)
    rw [hun j (Nat.le_refl _) hcj, ek, keyOf_shr hv0 ht0'] at hx
    rw [hun j (Nat.le_refl _) hcj, ek, keyOf_shr hv0 ht0', keyOf_low hv0 ht0']
    replace hx := bool_bool_zero.mp hx
    rw [decide_eq_true_iff] at hx
    have hu : 0 < u := by
      by_contra h0
      have e := hx.trans (hl0 (by omega))
      rw [e] at hv0
      exact absurd hv0 (by decide)
    have ed : BitVec.ofNat 256 u + ~~~0#256 = BitVec.ofNat 256 (u - 1) := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, nA u (by omega), nA (u - 1) (by omega),
        show (~~~0#256 : Word).toNat = 2 ^ 256 - 1 from by decide]
      omega)
    rw [ed]
    refine fun _ => ⟨j + 1, u, vf, last, _, _, by rw [BitVec.ofNat_add], hcj, by omega,
      fun t h1 h2 => ?_, fun t ht => ?_, hl0, hl1, fun t ht hex => ?_, fun b hb1 hb2 => ?_⟩
    · have at_ := sA t (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact hun t (by omega) h2
    · have at_ := sA t (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact hvl t ht
    · show ((_ : Machine).load _).toNat < u ∧ _
      by_cases c : t = t0
      · rw [c, Machine.load_store, nA (u - 1) (by omega), hl1 hu]
        exact ⟨by omega, hx.symm⟩
      · obtain ⟨j', hj', e⟩ := hex
        have hne : j' ≠ j := by
          intro hjj
          rw [hjj, ek] at e
          exact c (keyOf_inj (hv t ht) (by omega) hv0 ht0' e.symm)
        obtain ⟨p1, p2⟩ := hrw t ht ⟨j', by omega, e⟩
        have at_ := rA t (by omega)
        rw [Machine.load_store_ne _ _ (by omega)]
        exact ⟨p1, p2⟩
    · rw [Machine.byte_store_ne _ _ (by omega)]
      exact hfr2 b hb1 hb2

end ZkEvm
