module

public import ZkEvm.Merkle

@[expose] public section

/-!
# The contracts' logarithm and powers of one base

`log2` reverts unless its argument is a power of two (`fun_log2_spec`). `powBaseMany` raises one
base to many exponents from a table of four-bit windows, sixteen powers a row, each row's base the
sixteenth power of the one before (`tbase`); what it gives is the power of the base in the field,
and an exponent the table does not reach is refused (`fun_powBaseMany_spec`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- A word with one bit set, by the test the contracts make of it. -/
theorem pow2_of_and {x : Word} {k : ℕ} (h1 : x.toNat / 2 ^ k = 1)
    (h : x &&& (x + ~~~0#256) = 0#256) : x.toNat = 2 ^ k := by
  have hk : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  have hlo : 2 ^ k ≤ x.toNat := by
    by_contra hlt
    rw [Nat.div_eq_of_lt (by omega)] at h1
    omega
  have hx : x ≠ 0 := fun e => by rw [e] at hlo; simp at hlo
  by_contra hne
  have hhi : x.toNat < 2 * 2 ^ k := by
    by_contra hge
    have := Nat.div_le_div_right (c := 2 ^ k) (Nat.not_lt.mp hge)
    rw [Nat.mul_div_cancel _ hk] at this
    omega
  have h2 : (x.toNat - 1) / 2 ^ k = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hb : (x.toNat &&& (x.toNat - 1)).testBit k = false := by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, pred_toNat hx] at this
    rw [this]
    simp
  rw [Nat.testBit_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1,
    h2] at hb
  simp at hb

/-- `log2` takes a power of two, and gives its exponent. -/
theorem fun_log2_spec {x : Word} {Q : List Word → Machine → Prop}
    (h : ∀ k, k < 256 → x.toNat = 2 ^ k → Q [BitVec.ofNat 256 k] m) :
    SCall R env fun_log2 [x] m Q := by
  refine SCall.intro ?_
  simp only [fun_log2, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  swap
  · yul_vars
    rename_i v1 h1 v2 h2 hv2 hz
    rw [hv2, bool_eq_zero, decide_eq_false_iff_not] at hz
    exact absurd rfl hz
  yul_vars
  rename_i v1 h1 v2 v3 v4 h2 hv2 h3 hgt h4 hz
  subst v1 v3
  rw [bool_eq_zero, decide_eq_false_iff_not] at hz
  have hand : x &&& (x + ~~~0#256) = 0#256 := by
    by_contra hn
    exact hz (by rw [h4]; exact bool_eq_zero.mpr (decide_eq_false hn))
  rw [h2, bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not] at hv2
  have hx1 : 1 ≤ x.toNat := Nat.pos_of_ne_zero fun e => hv2 (BitVec.eq_of_toNat_eq e)
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (k : ℕ) (xc w2 w3 w4 : Word),
      l = [xc, BitVec.ofNat 256 k, w2, w3, w4] ∧ m1 = m ∧ xc.toNat = x.toNat / 2 ^ k ∧
      1 ≤ xc.toNat) ⟨0, x, _, _, _, rfl, rfl, by simp, hx1⟩ ?_
  rintro l m1 ⟨k, xc, w2, w3, w4, rfl, hm, hxc, hpos⟩
  subst m1
  yul_run
  · yul_vars
    rename_i hle
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt,
      show (1#256 : Word).toNat = 1 from rfl] at hle
    have hk := pow2_of_and (k := k) (by omega) hand
    have hx := x.isLt
    rw [hk] at hx
    exact h k ((Nat.pow_lt_pow_iff_right (by decide)).mp hx) hk
  yul_vars
  rename_i v0 v4 v1 hgt hv0 hv4 hov hv1
  subst v0 v1 v4
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, show (1#256 : Word).toNat = 1 from rfl] at hgt
  have e : BitVec.ofNat 256 k + 1#256 = BitVec.ofNat 256 (k + 1) := by rw [BitVec.ofNat_add]
  rw [e]
  refine fun _ => ⟨k + 1, xc >>> 1, _, _, _, rfl, trivial, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hxc, Nat.div_div_eq_div_mul,
      ← Nat.pow_add]
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-! ## Powers of one base -/

/-- The bases of the table's rows: each the sixteenth power of the one before. -/
def tbase (b : ℕ) : ℕ → ℕ
  | 0 => b
  | w + 1 => tbase b w ^ 16 % 2130706433

theorem tbase_mod (b : ℕ) : ∀ w, tbase b w % 2130706433 = b ^ 16 ^ w % 2130706433
  | 0 => by rw [tbase, Nat.pow_zero, Nat.pow_one]
  | w + 1 => by
    rw [tbase, Nat.mod_mod, Nat.pow_mod, tbase_mod b w, ← Nat.pow_mod, ← Nat.pow_mul, Nat.pow_succ]

/-- One window more of the exponent. -/
theorem pow_window (b e w : ℕ) :
    b ^ (e % 16 ^ w) % 2130706433 * (tbase b w ^ (e / 16 ^ w % 16) % 2130706433) % 2130706433 =
      b ^ (e % 16 ^ (w + 1)) % 2130706433 := by
  rw [Nat.pow_mod (tbase b w), tbase_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add,
    Nat.mod_pow_succ]

/-- The table's size: a row of 512 bytes for every four bits. -/
theorem table_size {bits : Word} (h : bits.toNat < 256) :
    ((bits + 3#256) <<< 7 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639424#256).toNat = 512 * ((bits.toNat + 3) / 4) := by
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_addLit (by omega),
    Nat.mod_eq_of_lt (by omega),
    show (115792089237316195423570985008687907853269984665640564039457584007913129639424#256 : Word).toNat = 2 ^ 256 - 512 from rfl, and_split 9,
    show (2 ^ 256 - 512) % 2 ^ 9 = 0 from rfl, show (2 ^ 256 - 512) / 2 ^ 9 = 2 ^ 247 - 1 from rfl,
    Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The place in a row of a window's digit. -/
theorem digit_toNat (e : Word) : (e <<< 5 &&& 480#256).toNat = 32 * (e.toNat % 16) := by
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (480#256 : Word).toNat = 480 from rfl, and_split 5, show 480 % 2 ^ 5 = 0 from rfl,
    show 480 / 2 ^ 5 = 2 ^ 4 - 1 from rfl, Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod]
  have := e.isLt
  omega

/-- An element's place, counted in bytes. -/
theorem elem_eq (p : Word) (j : ℕ) :
    p + BitVec.ofNat 256 j <<< 5 + 32#256 = p + 32#256 + BitVec.ofNat 256 (32 * j) := by
  bv_omega

set_option maxHeartbeats 1600000 in
/-- `powBaseMany` gives a new array of the base's powers, one for each exponent, and every exponent
is within the table: below sixteen to the number of its rows. The table is written past the free
memory pointer, which is left after the new array. -/
theorem fun_powBaseMany_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {base bits exps : Word} {Q : List Word → Machine → Prop}
    (hbits : bits.toNat < 256)
    (hE : 96 ≤ exps.toNat ∧ exps.toNat + 32 + 32 * (m.load exps).toNat ≤ free m)
    (h : ∀ m', m'.load (m.load 64#256) = m.load exps →
      (∀ t, t < (m.load exps).toNat →
        (m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat < 16 ^ ((bits.toNat + 3) / 4) ∧
        (m'.load (m.load 64#256 + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat =
          base.toNat ^ (m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat % 2130706433) →
      free m' = free m + 32 + 32 * (m.load exps).toNat →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) →
      Q [m.load 64#256] m') :
    SCall R env fun_powBaseMany [base, bits, exps] m Q := by
  refine SCall.intro ?_
  simp only [fun_powBaseMany, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  refine allocate_zero_spec henv hcd hf fun m1 hfr hfree => ?_
  intro w hw
  subst hw
  yul_run using henv
  yul_vars
  rename_i t0 v4 t1 v5 v6 t2 h5 h6
  subst v4 v6
  have hTE : (bits + 3#256) <<< 7 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639424#256 = BitVec.ofNat 256 (512 * ((bits.toNat + 3) / 4)) := by
    apply BitVec.eq_of_toNat_eq
    rw [table_size hbits, BitVec.toNat_ofNat]
    omega
  rw [hTE] at h5
  subst v5
  have hT : (m1.load 64#256).toNat = free m1 := rfl
  have hfm : (m.load 64#256).toNat = free m := rfl
  have hn : free m1 = free m + 32 + 32 * (m.load exps).toNat := hfr.free
  have tA : ∀ k, k ≤ 512 * 64 → (m1.load 64#256 + BitVec.ofNat 256 k).toNat = free m1 + k :=
    fun k hk => by rw [toNat_addLit (by omega), hT]
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (w : ℕ) (bw w7 w8 w9 w10 w11 w12 w13 w14 : Word),
      l = [bw, bits, exps, m.load 64#256, m1.load 64#256, m1.load 64#256 + BitVec.ofNat 256 (512 * ((bits.toNat + 3) / 4)), m1.load 64#256 + BitVec.ofNat 256 (512 * w), w7, w8, w9, w10,
        w11, w12, w13, w14] ∧ w ≤ ((bits.toNat + 3) / 4) ∧ bw.toNat = tbase base.toNat w ∧
      (∀ w' d, w' < w → d < 16 → (m2.load (m1.load 64#256 + BitVec.ofNat 256 (512 * w' + 32 * d))).toNat =
        tbase base.toNat w' ^ d % 2130706433) ∧
      ∀ i, i < free m1 → m2.byte i = m1.byte i)
    ⟨0, base, 0#256, 0#256, 0#256, 0#256, 0#256, 0#256, 0#256, 0#256, by simp, Nat.zero_le _, rfl,
      fun w' d hw => absurd hw (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?_
  rintro l m2 ⟨w, bw, w7, w8, w9, w10, w11, w12, w13, w14, rfl, hwW, hbw, htab, hkept⟩
  yul_run using henv
  swap
  · yul_vars
    rename_i v7 h7 v8 hlt h8
    subst v7 v8
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, tA _ (by omega), tA _ (by omega)] at hlt
    have hw1 : w < ((bits.toNat + 3) / 4) := by omega
    refine SExecs.loop ?_
    refine STurns.inv (fun l m3 => ∃ (d : ℕ) (pw : Word),
        l = [bw, bits, exps, m.load 64#256, m1.load 64#256, m1.load 64#256 + BitVec.ofNat 256 (512 * ((bits.toNat + 3) / 4)), m1.load 64#256 + BitVec.ofNat 256 (512 * w + 32 * d), pw,
          m1.load 64#256 + BitVec.ofNat 256 (512 * w) + 512#256, w9, w10, w11, w12, w13, w14] ∧ d ≤ 16 ∧
        pw.toNat = bw.toNat ^ d % 2130706433 ∧
        (∀ w' d, w' < w → d < 16 → (m3.load (m1.load 64#256 + BitVec.ofNat 256 (512 * w' + 32 * d))).toNat =
          tbase base.toNat w' ^ d % 2130706433) ∧
        (∀ d', d' < d → (m3.load (m1.load 64#256 + BitVec.ofNat 256 (512 * w + 32 * d'))).toNat =
          bw.toNat ^ d' % 2130706433) ∧
        ∀ i, i < free m1 → m3.byte i = m1.byte i)
      ⟨0, 1#256, by simp, Nat.zero_le _, rfl, htab, fun d' hd => absurd hd (Nat.not_lt_zero _),
        hkept⟩ ?_
    rintro l m3 ⟨d, pw, rfl, hd16, hpw, htab3, hrow, hkept3⟩
    have hend : (m1.load 64#256 + BitVec.ofNat 256 (512 * w) + 512#256).toNat = free m1 + 512 * w + 512 := by
      rw [toNat_addLit (by rw [tA _ (by omega)]; omega), tA _ (by omega)]
    have hat := tA (512 * w + 32 * d) (by omega)
    yul_run using henv
    · yul_vars
      rename_i v0 hge h0
      subst v0
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hat, hend] at hge
      have hd : d = 16 := by omega
      subst hd
      rw [show 512 * w + 32 * 16 = 512 * (w + 1) from by omega]
      refine fun _ => ⟨w + 1, pw, _, _, _, _, _, _, _, _, rfl, hw1, ?_, ?_, hkept3⟩
      · rw [tbase, ← hbw]
        exact hpw
      · intro w' d' hw' hd'
        by_cases hlt' : w' < w
        · exact htab3 w' d' hlt' hd'
        · have e : w' = w := by omega
          rw [e, ← hbw]
          exact hrow d' hd'
    yul_vars
    rename_i v7 v6 hlt' hfar h7 h6
    subst v6
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hat, hend] at hlt'
    have hd : d < 16 := by omega
    rw [ite_eq_right (by decide), show (2130706433#256 : Word).toNat = 2130706433 from rfl] at h7
    have hpw' : v7.toNat = bw.toNat ^ (d + 1) % 2130706433 := by
      rw [h7, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hpw, Nat.pow_succ,
        Nat.mod_mul_mod]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 512 * w + 32 * d + 32 = 512 * w + 32 * (d + 1) from by omega]
    refine fun _ => ⟨d + 1, v7, rfl, hd, hpw', ?_, ?_, ?_⟩
    · intro w' d' hw' hd'
      have := tA (512 * w' + 32 * d') (by omega)
      rw [Machine.load_store_ne _ _ (by omega)]
      exact htab3 w' d' hw' hd'
    · intro d' hd'
      by_cases hlt2 : d' < d
      · have := tA (512 * w + 32 * d') (by omega)
        rw [Machine.load_store_ne _ _ (by omega)]
        exact hrow d' hlt2
      · have e : d' = d := by omega
        rw [e, Machine.load_store]
        exact hpw
    · intro i hi
      rw [Machine.byte_store_ne _ _ (by omega)]
      exact hkept3 i hi
  yul_vars
  rename_i v9 v10 v11 hge h9 t3 h10 h11
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, tA _ (by omega), tA _ (by omega)] at hge
  have hwW' : w = ((bits.toNat + 3) / 4) := by omega
  subst hwW'
  have hlenE : m2.load exps = m.load exps := by
    rw [load_kept fun i _ _ => hkept i (by omega)]
    exact load_kept fun i _ _ => hfr.kept i (by omega) (by omega)
  rw [hlenE] at h10
  subst v9 v10 v11
  have aA : ∀ t, t ≤ (m.load exps).toNat → (exps + 32#256 + BitVec.ofNat 256 (32 * t)).toNat = exps.toNat + 32 + 32 * t :=
    fun t ht => by rw [toNat_addLit (by rw [toNat_addLit (k := 32) (by omega)]; omega),
      toNat_addLit (k := 32) (by omega)]
  have oA : ∀ t, t ≤ (m.load exps).toNat → (m.load 64#256 + 32#256 + BitVec.ofNat 256 (32 * t)).toNat = free m + 32 + 32 * t :=
    fun t ht => by rw [toNat_addLit (by rw [toNat_addLit (k := 32) (by omega)]; omega),
      toNat_addLit (k := 32) (by omega)]; rfl
  have hendp : (exps + m.load exps <<< 5 + 32#256).toNat =
      exps.toNat + 32 + 32 * (m.load exps).toNat := by
    have e1 : (m.load exps <<< 5).toNat = 32 * (m.load exps).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    have e2 : (exps + m.load exps <<< 5).toNat = exps.toNat + 32 * (m.load exps).toNat := by
      rw [BitVec.toNat_add, e1]
      omega
    rw [toNat_addLit (k := 32) (by omega), e2]
    omega
  have hEt : ∀ t, t < (m.load exps).toNat → m2.load (exps + 32#256 + BitVec.ofNat 256 (32 * t)) = m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256) := by
    intro t ht
    have := aA t (by omega)
    rw [elem_eq, load_kept fun i _ _ => hkept i (by omega)]
    exact load_kept fun i _ _ => hfr.kept i (by omega) (by omega)
  refine SExecs.loop ?_
  refine STurns.inv (fun l m3 => ∃ (t : ℕ) (w12 w13 w14 : Word),
      l = [bw, bits, exps, m.load 64#256, m1.load 64#256, m1.load 64#256 + BitVec.ofNat 256 (512 * ((bits.toNat + 3) / 4)), m1.load 64#256 + BitVec.ofNat 256 (512 * ((bits.toNat + 3) / 4)), w7, w8, exps + 32#256 + BitVec.ofNat 256 (32 * t),
        exps + m.load exps <<< 5 + 32#256, m.load 64#256 - exps, w12, w13, w14] ∧
      t ≤ (m.load exps).toNat ∧
      (∀ i, (i < free m + 32 ∨ free m1 ≤ i) → m3.byte i = m2.byte i) ∧
      ∀ t', t' < t → (m.load (exps + BitVec.ofNat 256 t' <<< 5 + 32#256)).toNat < 16 ^ ((bits.toNat + 3) / 4) ∧
        (m3.load (m.load 64#256 + 32#256 + BitVec.ofNat 256 (32 * t'))).toNat = base.toNat ^ (m.load (exps + BitVec.ofNat 256 t' <<< 5 + 32#256)).toNat % 2130706433)
    ⟨0, w12, w13, w14, by simp, Nat.zero_le _, fun _ _ => rfl,
      fun t' ht => absurd ht (Nat.not_lt_zero _)⟩ ?_
  rintro l m3 ⟨t, w12, w13, w14, rfl, htn, hfr3, hdone⟩
  have hat := aA t htn
  yul_run using henv
  · -- every exponent is done
    yul_vars
    rename_i hge2
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hat, hendp] at hge2
    have htn' : t = (m.load exps).toNat := by omega
    subst htn'
    refine h m3 ?_ (fun t' ht' => ?_) ?_ fun i hi h64 => ?_
    · rw [load_kept fun i _ _ => hfr3 i (Or.inl (by omega)),
        load_kept fun i _ _ => hkept i (by omega)]
      exact hfr.len
    · rw [elem_eq (m.load 64#256)]
      exact hdone t' ht'
    · show (m3.load 64#256).toNat = _
      rw [load_kept fun i _ h2 => hfr3 i (Or.inl (by rw [c64] at h2; omega)),
        load_kept fun i _ h2 => hkept i (by rw [c64] at h2; omega)]
      exact hn
    · rw [hfr3 i (Or.inl (by omega)), hkept i (by omega)]
      exact hfr.kept i hi h64
  yul_vars
  rename_i v12 v13 h13 v14 hlt2 tf h12 h14
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hat, hendp] at hlt2
  have htn1 : t < (m.load exps).toNat := by omega
  have he : m3.load (exps + 32#256 + BitVec.ofNat 256 (32 * t)) = m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256) := by
    rw [load_kept fun i _ _ => hfr3 i (Or.inl (by omega))]
    exact hEt t htn1
  rw [he] at h12
  subst v12 v13 v14
  refine SExecs.loop ?_
  refine STurns.inv (fun l m4 => ∃ (wi : ℕ) (ec r : Word),
      l = [bw, bits, exps, m.load 64#256, m1.load 64#256, m1.load 64#256 + BitVec.ofNat 256 (512 * ((bits.toNat + 3) / 4)), m1.load 64#256 + BitVec.ofNat 256 (512 * ((bits.toNat + 3) / 4)), w7, w8, exps + 32#256 + BitVec.ofNat 256 (32 * t),
        exps + m.load exps <<< 5 + 32#256, m.load 64#256 - exps, ec, r,
        m1.load 64#256 + BitVec.ofNat 256 (512 * wi)] ∧ m4 = m3 ∧ wi ≤ ((bits.toNat + 3) / 4) ∧
      ec.toNat = (m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat / 16 ^ wi ∧
      r.toNat = base.toNat ^ ((m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat % 16 ^ wi) % 2130706433)
    ⟨0, m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256), 1#256, by simp, rfl, Nat.zero_le _,
      by simp,
      by rw [Nat.pow_zero, Nat.mod_one, Nat.pow_zero]; rfl⟩ ?_
  rintro l m4 ⟨wi, ec, r, rfl, hm4, hwi, hec, hr⟩
  subst m4
  yul_run using henv
  · -- the rows are read: the power is written
    yul_vars
    rename_i v9 hge3 hec0 tf2 h9'
    subst v9 ec
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, tA _ (by omega), tA _ (by omega)] at hge3
    have hwi' : wi = ((bits.toNat + 3) / 4) := by omega
    subst hwi'
    have hlt16 : (m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat < 16 ^ ((bits.toNat + 3) / 4) := by
      have h0 : (m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat / 16 ^ ((bits.toNat + 3) / 4) = 0 := by rw [← hec]; rfl
      rcases Nat.div_eq_zero_iff.mp h0 with hz | hlt
      · exact absurd hz (by positivity)
      · exact hlt
    rw [Nat.mod_eq_of_lt hlt16] at hr
    have hwa : exps + 32#256 + BitVec.ofNat 256 (32 * t) + (m.load 64#256 - exps) = m.load 64#256 + 32#256 + BitVec.ofNat 256 (32 * t) := by bv_omega
    rw [hwa, ptr_succ]
    have hoa := oA t htn
    refine fun _ => ⟨t + 1, _, _, _, rfl, htn1, fun i hi => ?_, fun t' ht' => ?_⟩
    · rw [Machine.byte_store_ne _ _ (by omega)]
      exact hfr3 i hi
    · by_cases hlt' : t' < t
      · have := oA t' (by omega)
        rw [Machine.load_store_ne _ _ (by omega)]
        exact hdone t' hlt'
      · have e' : t' = t := by omega
        rw [e', Machine.load_store]
        exact ⟨hlt16, hr⟩
  yul_vars
  rename_i v13 v12 v14 hlt3 tf3 h13' h12' h14'
  subst v12 v14
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, tA _ (by omega), tA _ (by omega)] at hlt3
  have hwi1 : wi < ((bits.toNat + 3) / 4) := by omega
  have hdg : ec.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have haddr : m1.load 64#256 + BitVec.ofNat 256 (512 * wi) + (ec <<< 5 &&& 480#256) =
      m1.load 64#256 + BitVec.ofNat 256 (512 * wi + 32 * (ec.toNat % 16)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, tA _ (by omega), digit_toNat, tA _ (by omega)]
    omega
  have hval : (m3.load (m1.load 64#256 + BitVec.ofNat 256 (512 * wi + 32 * (ec.toNat % 16)))).toNat =
      tbase base.toNat wi ^ (ec.toNat % 16) % 2130706433 := by
    have := tA (512 * wi + 32 * (ec.toNat % 16)) (by omega)
    rw [load_kept fun i _ _ => hfr3 i (Or.inr (by omega))]
    exact htab wi _ hwi1 hdg
  rw [haddr, ite_eq_right (by decide),
    show (2130706433#256 : Word).toNat = 2130706433 from rfl] at h13'
  have hr' : v13.toNat = base.toNat ^ ((m.load (exps + BitVec.ofNat 256 t <<< 5 + 32#256)).toNat % 16 ^ (wi + 1)) % 2130706433 := by
    rw [h13', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)), hr, hval, hec,
      pow_window]
  have e512 : m1.load 64#256 + BitVec.ofNat 256 (512 * wi) + 512#256 =
      m1.load 64#256 + BitVec.ofNat 256 (512 * (wi + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 512 * wi + 512 = 512 * (wi + 1) from by omega]
  rw [e512]
  refine fun _ => ⟨wi + 1, ec >>> 4, v13, rfl, trivial, hwi1, ?_, hr'⟩
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hec, Nat.div_div_eq_div_mul]
  rfl

end ZkEvm
