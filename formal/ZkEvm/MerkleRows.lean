module

public import ZkEvm.Merkle
public import ZkEvm.Util

@[expose] public section

/-!
# Canonical leaf rows

Both copies of `hashRows` check the whole rectangle of scalars before hashing its rows.
The checks share a word of flags across blocks, words, and a final masked word. Only the high
bits of the eight lanes matter, even in an intermediate accumulator.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

private def marks (w : Word) : Word :=
  w ||| (w &&& 57896044605178124375071621738586355182371689641795950871051143686793117827071#256)
    + 452312821728632006638659744032470891714787547825123743022878680681856106495#256

private def flagged (w : Word) : Word :=
  w &&& 57896044632138071048499363270101552670898295023844613168406440321120011812864#256

private theorem flagged_or {x y : Word} (h : flagged (x ||| y) = 0#256) :
    flagged x = 0#256 ∧ flagged y = 0#256 := by
  unfold flagged at *
  rwa [BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff] at h

private theorem marks_ok {w : Word} (h : flagged (marks w) = 0#256) :
    ∀ t, t < 8 → w.toNat / 2 ^ (32 * (7 - t)) % 2 ^ 32 < 2130706433 := by
  apply chk8
  unfold flagged marks at h
  rwa [BitVec.and_or_distrib_right] at h

private theorem rowOk.append {cd : Array UInt8} {p n k : ℕ} (h : rowOk cd p n)
    (h' : rowOk cd (p + 4 * n) k) : rowOk cd p (n + k) := by
  intro i hi
  by_cases hin : i < n
  · exact h i hin
  · convert h' (i - n) (by omega) using 2
    omega

private theorem marks_word {cd : Array UInt8} {p : ℕ}
    (h : flagged (marks (wordOfBytes (readBytes cd p 32))) = 0#256) : rowOk cd p 8 := by
  intro i hi
  rw [← lane_be _ _ hi]
  exact marks_ok h i hi

/-- One initial word and `k` more, in the order of the unrolled expression. -/
private def blockMarks (cd : Array UInt8) (p : Word) : ℕ → Word
  | 0 => marks (wordOfBytes (readBytes cd p.toNat 32))
  | k + 1 => blockMarks cd p k |||
      marks (wordOfBytes (readBytes cd (p + BitVec.ofNat 256 (32 * (k + 1))).toNat 32))

private theorem block_ok {cd : Array UInt8} {p : Word} {k : ℕ}
    (hp : p.toNat + 32 * k < 2 ^ 256) (h : flagged (blockMarks cd p k) = 0#256) :
    rowOk cd p.toNat (8 * (k + 1)) := by
  induction k with
  | zero => exact marks_word h
  | succ k ih =>
    rw [blockMarks] at h
    obtain ⟨h1, h2⟩ := flagged_or h
    rw [toNat_addLit hp] at h2
    rw [Nat.mul_succ]
    apply (ih (by omega) h1).append
    rw [show 4 * (8 * (k + 1)) = 32 * (k + 1) from by omega]
    exact marks_word h2

/-- The mask keeps the first `r` big-endian lanes. -/
private theorem tail_lanes {t r : ℕ} (hr : r < 8) (ht : t < r) :
    (~~~((~~~0#256 : Word) >>> (32 * r))).toNat / 2 ^ (32 * (7 - t)) % 2 ^ 32 = 2 ^ 32 - 1 := by
  interval_cases r <;> interval_cases t <;> decide

private theorem tail_ok {cd : Array UInt8} {p r : ℕ} (hr : r < 8)
    (h : flagged (marks (wordOfBytes (readBytes cd p 32) &&&
      ~~~((~~~0#256 : Word) >>> (32 * r)))) = 0#256) : rowOk cd p r := by
  intro t ht
  have e := marks_ok h t (by omega)
  rw [BitVec.toNat_and, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_mod_two_pow, tail_lanes hr ht,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, lane_be _ _ (by omega)] at e
  exact e

private theorem block_span {x : Word} {n : ℕ} (hx : x.toNat = n) (hn : 4 * n < 2 ^ 256) :
    (x <<< 2 &&& ~~~511#256).toNat = 512 * (n / 128) := by
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx,
    show (~~~511#256 : Word).toNat = 2 ^ 256 - 2 ^ 9 from by decide, and_split 9,
    show (2 ^ 256 - 2 ^ 9) % 2 ^ 9 = 0 from by decide, Nat.and_zero,
    show (2 ^ 256 - 2 ^ 9) / 2 ^ 9 = 2 ^ 247 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem words_span {x : Word} {n : ℕ} (hx : x.toNat = n) :
    (x <<< 2 &&& 480#256).toNat = 32 * (n / 8 % 16) := by
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx, and_split 5,
    show (480#256 : Word).toNat % 2 ^ 5 = 0 from rfl, Nat.and_zero,
    show (480#256 : Word).toNat / 2 ^ 5 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem tail_bits {x : Word} {n : ℕ} (hx : x.toNat = n) :
    (x <<< 5 &&& 224#256).toNat = 32 * (n % 8) := by
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx, and_split 5,
    show (224#256 : Word).toNat % 2 ^ 5 = 0 from rfl, Nat.and_zero,
    show (224#256 : Word).toNat / 2 ^ 5 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Both functions share this prefix, up to the test of the last (possibly empty) word. -/
private theorem check_rows {row width out count : Word} {ss : List Stmt}
    {Q : List Word → Machine → Prop}
    (hC : row.toNat + 4 * width.toNat * count.toNat < 2 ^ 256)
    (h0 : count = 0#256 → Q [0#256] m)
    (h : ∀ (l : List Word) (bad : Word), l.length = 34 →
      l.getD 0 0 = row → l.getD 1 0 = width → l.getD 2 0 = out → l.getD 3 0 = count →
      l.getD 4 0 = bad → (bad = 0#256 → rowOk env.calldata row.toNat (width.toNat * count.toNat)) →
      SExecs R env ss l m fun _ l' m' => Q [l'.getD 4 0] m') :
    SExecs R env (usr_hashRows.body.take 11 ++ ss)
      ([row, width, out, count] ++ List.replicate 30 0) m fun _ l' m' => Q [l'.getD 4 0] m' := by
  let N := width.toNat * count.toNat
  have hN : row.toNat + 4 * N < 2 ^ 256 := by rwa [Nat.mul_assoc] at hC
  have hmul : (count * width).toNat = N := by
    rw [BitVec.toNat_mul, Nat.mul_comm, Nat.mod_eq_of_lt (show N < 2 ^ 256 from by omega)]
  have nA : ∀ i, i ≤ 4 * N → (row + BitVec.ofNat 256 i).toNat = row.toNat + i :=
    fun i hi => toNat_addLit (by omega)
  simp only [List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  · yul_vars
    rename_i hz
    exact h0 (decide_eq_true_iff.mp (bool_ne_zero.mp hz))
  yul_vars
  rename_i v5 v6 v7 h7 v8 v9 hz h5 h6 h8 h9
  subst v5 v6 v7 v8 v9
  have span : (count * width) <<< 2 &&& ~~~511#256 = BitVec.ofNat 256 (512 * (N / 128)) := by
    apply BitVec.eq_of_toNat_eq
    rw [block_span hmul (by omega), BitVec.toNat_ofNat]
    omega
  rw [span]
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (i : ℕ) (acc w10 w11 w12 w13 w14 w15 w16 w17 w18
      w19 w20 w21 w22 w23 w24 w25 : Word),
      l = [row, width, out, count, 0#256, count * width, row + BitVec.ofNat 256 (512 * i), acc,
        (count * width) <<< 2, row + BitVec.ofNat 256 (512 * (N / 128)), w10, w11, w12, w13, w14,
        w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      i ≤ N / 128 ∧ m' = m ∧ (flagged acc = 0#256 → rowOk env.calldata row.toNat (128 * i)))
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, by simp, Nat.zero_le _, rfl,
      fun _ t ht => absurd ht (Nat.not_lt_zero _)⟩ ?_
  rintro l m' ⟨i, acc, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23,
    w24, w25, rfl, hi, hm, hok⟩
  subst m'
  have ha := nA (512 * i) (by omega)
  have hb := nA (512 * (N / 128)) (by omega)
  yul_run
  swap
  · yul_vars
    subst_vars
    rename_i hlt
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ha, hb] at hlt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_succ]
    refine fun _ => ⟨i + 1, acc ||| blockMarks env.calldata (row + BitVec.ofNat 256 (512 * i)) 15,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega, trivial, ?_⟩
    intro hacc
    obtain ⟨hprev, hblk⟩ := flagged_or hacc
    have hchk := block_ok (by omega) hblk
    rw [ha, show 512 * i = 4 * (128 * i) from by omega] at hchk
    rw [Nat.mul_succ]
    exact (hok hprev).append hchk
  yul_vars
  rename_i vend hlt hend
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ha, hb] at hlt
  have he : i = N / 128 := by omega
  subst i
  have wend : vend = row + BitVec.ofNat 256 (32 * (N / 8)) := by
    rw [hend]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, words_span hmul, ha, nA _ (by omega)]
    omega
  rw [wend]
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (j : ℕ) (acc' w27 : Word),
      l = [row, width, out, count, 0#256, count * width, row + BitVec.ofNat 256 (32 * j), acc',
        (count * width) <<< 2, row + BitVec.ofNat 256 (512 * (N / 128)), w10, w11, w12, w13, w14,
        w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, row + BitVec.ofNat 256 (32 * (N / 8)),
        w27, 0, 0, 0, 0, 0, 0] ∧ j ≤ N / 8 ∧ m' = m ∧
      (flagged acc' = 0#256 → rowOk env.calldata row.toNat (8 * j)))
    ⟨16 * (N / 128), acc, 0, by rw [← Nat.mul_assoc], by omega, rfl,
      by rw [← Nat.mul_assoc]; exact hok⟩ ?_
  rintro l m' ⟨j, acc', w27, rfl, hj, hm, hok'⟩
  subst m'
  have ha' := nA (32 * j) (by omega)
  have hb' := nA (32 * (N / 8)) (by omega)
  yul_run
  swap
  · yul_vars
    subst_vars
    rename_i hlt'
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ha', hb'] at hlt'
    rw [ptr_succ]
    refine fun _ => ⟨j + 1, _, _, rfl, by omega, trivial, ?_⟩
    intro hacc
    obtain ⟨hprev, hword⟩ := flagged_or hacc
    rw [Nat.mul_succ]
    apply (hok' hprev).append
    rw [ha', show 32 * j = 4 * (8 * j) from by omega] at hword
    exact marks_word hword
  yul_vars
  rename_i tail bad hlt' htail hbad
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ha', hb'] at hlt'
  have hej : j = N / 8 := by omega
  subst j
  refine h _ bad rfl rfl rfl rfl rfl rfl ?_
  intro hz'
  rw [hbad] at hz'
  obtain ⟨hprev, hlast⟩ := flagged_or hz'
  rw [htail, tail_bits hmul, ha'] at hlast
  have ht := tail_ok (r := N % 8) (by omega) hlast
  rw [show 32 * (N / 8) = 4 * (8 * (N / 8)) from by omega] at ht
  have e := (hok' hprev).append ht
  rwa [show 8 * (N / 8) + N % 8 = N from by omega] at e

private theorem rowOk.each {cd : Array UInt8} {p w n : ℕ} (h : rowOk cd p (w * n)) :
    ∀ k, k < n → rowOk cd (p + 4 * w * k) w := by
  intro k hk t ht
  have hle := Nat.mul_le_mul_left w hk
  rw [Nat.mul_succ] at hle
  have he := h (w * k + t) (by omega)
  rwa [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc] at he

/-- The two Yul bodies differ only in the stride of the output, `2^lg`. The applications below
check the whole function against each generated definition by definitional equality. -/
private def rowsCode (lg : ℕ) : Fun :=
  ⟨4, [4], 34, usr_hashRows.body.take 16 ++
    [.set [33] (.op .add [.var 2, .op .shl [.lit lg, .var 3]]),
      .loop (.op .lt [.var 2, .var 33]) [.set [2] (.op .add [.var 2, .lit (2 ^ lg)])]
        (loopAt usr_hashRows.body 17)]⟩

set_option maxHeartbeats 1600000 in
private theorem rows_spec (lg : ℕ) (hlg : lg < 2 ^ 256) (hS : 32 ≤ 2 ^ lg)
    {row width buf out count : Word} {Q : List Word → Machine → Prop}
    (hbuf : m.load 64#256 = buf)
    (hO : out.toNat + 2 ^ lg * count.toNat < 2 ^ 256)
    (hC : row.toNat + 4 * width.toNat * count.toNat < 2 ^ 256)
    (hW : buf.toNat + 1 + 4 * width.toNat ≤ 2 ^ 32)
    (hBO : ∀ k, k < count.toNat → buf.toNat + 1 + 4 * width.toNat ≤ out.toNat + 2 ^ lg * k ∨
      out.toNat + 2 ^ lg * k + 32 ≤ buf.toNat)
    (h : ∀ m' bad, (bad = 0#256 → ∀ k, k < count.toNat →
        rowOk env.calldata (row.toNat + 4 * width.toNat * k) width.toNat) →
      (∀ k, k < count.toNat → m'.load (out + BitVec.ofNat 256 (2 ^ lg * k)) =
        leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat))) →
      HFrame m m' buf out width.toNat (2 ^ lg) count.toNat → Q [bad] m') :
    SCall R env (rowsCode lg) [row, width, out, count] m Q := by
  refine SCall.intro ?_
  refine check_rows (ss := (rowsCode lg).body.drop 11) hC ?_ ?_
  · intro hc
    subst count
    exact h m 0 (fun _ k hk => absurd hk (Nat.not_lt_zero _))
      (fun k hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ _ => rfl)
  intro l bad hl h0 h1 h2 h3 h4 hbad
  have oA : ∀ k, k ≤ count.toNat → (out + BitVec.ofNat 256 (2 ^ lg * k)).toNat =
      out.toNat + 2 ^ lg * k := fun k hk =>
    toNat_addLit (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _) hO)
  have rA : ∀ k, k ≤ count.toNat → (row + BitVec.ofNat 256 (4 * width.toNat * k)).toNat =
      row.toNat + 4 * width.toNat * k := fun k hk =>
    toNat_addLit (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _) hC)
  have hrb : (width <<< 2).toNat = 4 * width.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  yul_run
  rename_i v29 h29 v30 h30 t64 v31 h31 v32 h32 tb v33 h33
  simp (disch := simp [hl]) only [getD_set_self, getD_set_ne, h1, h2, h3, hbuf,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlg] at h29 h30 h31 h32 h33 ⊢
  subst v29 v30 v31 v32 v33
  have eend : count <<< lg = BitVec.ofNat 256 (2 ^ lg * count.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [eend]
  have hm0 : (m.write buf.toNat [0]).byte buf.toNat = 0 := by
    rw [Machine.byte_write, ite_eq_left (by simp)]
    simp
  have hf0 : HFrame m (m.write buf.toNat [0]) buf out width.toNat (2 ^ lg) count.toNat :=
    fun i hi _ => Machine.byte_write_ne _ _ (by simp only [List.length_singleton]; omega)
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ k, k ≤ count.toNat ∧ l'.length = 34 ∧
      l'.getD 0 0 = row + BitVec.ofNat 256 (4 * width.toNat * k) ∧
      l'.getD 2 0 = out + BitVec.ofNat 256 (2 ^ lg * k) ∧ l'.getD 4 0 = bad ∧
      l'.getD 29 0 = width <<< 2 ∧ l'.getD 30 0 = width <<< 2 + 1#256 ∧
      l'.getD 31 0 = buf ∧ l'.getD 32 0 = buf + 1#256 ∧
      l'.getD 33 0 = out + BitVec.ofNat 256 (2 ^ lg * count.toNat) ∧
      (∀ t, t < k → m'.load (out + BitVec.ofNat 256 (2 ^ lg * t)) =
        leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * t) (4 * width.toNat))) ∧
      HFrame m m' buf out width.toNat (2 ^ lg) count.toNat ∧ m'.byte buf.toNat = 0) ?_ ?_
  · refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun t ht => absurd ht (Nat.not_lt_zero _), hf0, hm0⟩ <;>
      simp (disch := simp [hl]) only [getD_set_self, getD_set_ne, List.length_set, hl, h0, h2, h4,
        Nat.mul_zero, BitVec.add_zero]
  rintro l' m' ⟨k, hk, hl', h0', h2', h4', h29', h30', h31', h32', h33', hdg, hwf, hb⟩
  yul_run
  · rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not, h2', h33', BitVec.lt_def, oA k hk,
      oA count.toNat (Nat.le_refl _)] at hz
    have he : k = count.toNat := by
      by_contra hne
      have := Nat.mul_le_mul_left (2 ^ lg) (show k + 1 ≤ count.toNat from by omega)
      rw [Nat.mul_succ] at this
      omega
    subst k
    rw [h4']
    exact h m' bad (fun he => (hbad he).each) hdg hwf
  rename_i hz t1 t2 t3 vr hvr vo hvo
  rw [bool_ne_zero, decide_eq_true_iff, h2', h33', BitVec.lt_def, oA k hk,
    oA count.toNat (Nat.le_refl _)] at hz
  have hk' : k < count.toNat := lt_of_le_of_ne hk (fun e => by subst k; omega)
  rw [getD_set_ne (by decide : 0 ≠ 2), h2'] at hvo
  rw [h0', h29'] at hvr
  subst vr vo
  have er : row + BitVec.ofNat 256 (4 * width.toNat * k) + width <<< 2 =
      row + BitVec.ofNat 256 (4 * width.toNat * (k + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc, ← hrb, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have eo : out + BitVec.ofNat 256 (2 ^ lg * k) + BitVec.ofNat 256 (2 ^ lg) =
      out + BitVec.ofNat 256 (2 ^ lg * (k + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  have e1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  have elen : (width <<< 2 + 1#256).toNat = 4 * width.toNat + 1 := by
    rw [toNat_addLit (by omega), hrb]
  have hread := buf_row m' buf.toNat
    (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat)) hb
  rw [readBytes_length] at hread
  have ok := oA k hk
  have hbo := hBO k hk'
  rw [er, eo, h0', h2', h29', h30', h31', h32', e1, elen, rA k hk, hrb, hread]
  refine fun _ => ⟨k + 1, hk', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    solve | simp (disch := simp [hl']) only [getD_set_self, getD_set_ne, List.length_set,
      hl', h4', h29', h30', h31', h32', h33']
  · intro t ht
    by_cases hlt : t < k
    · have ot := oA t (by omega)
      have hbot := hBO t (by omega)
      have := Nat.mul_le_mul_left (2 ^ lg) (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      rw [Machine.load_store_ne _ _ (by omega),
        Machine.load_write_ne _ _ (by rw [readBytes_length]; omega)]
      exact hdg t hlt
    · rw [show t = k from by omega, Machine.load_store]
      rfl
  · intro i h1 h2
    have := h2 k hk'
    rw [Machine.byte_store_ne _ _ (by omega),
      Machine.byte_write_ne _ _ (by rw [readBytes_length]; omega)]
    exact hwf i h1 h2
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_write_ne _ _ (Or.inl (by omega))]
    exact hb

/-- The rows for three trees: passing the batch check certifies every scalar. The output words
are precisely the leaf digests and the remaining bytes outside the scratch buffer are preserved. -/
theorem usr_hashRows_spec {row width buf out count : Word} {Q : List Word → Machine → Prop}
    (hbuf : m.load 64#256 = buf)
    (hO : out.toNat + 128 * count.toNat < 2 ^ 256)
    (hC : row.toNat + 4 * width.toNat * count.toNat < 2 ^ 256)
    (hW : buf.toNat + 1 + 4 * width.toNat ≤ 2 ^ 32)
    (hBO : ∀ k, k < count.toNat → buf.toNat + 1 + 4 * width.toNat ≤ out.toNat + 128 * k ∨
      out.toNat + 128 * k + 32 ≤ buf.toNat)
    (h : ∀ m' bad, (bad = 0#256 → ∀ k, k < count.toNat →
        rowOk env.calldata (row.toNat + 4 * width.toNat * k) width.toNat) →
      (∀ k, k < count.toNat → m'.load (out + BitVec.ofNat 256 (128 * k)) =
        leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat))) →
      HFrame m m' buf out width.toNat 128 count.toNat → Q [bad] m') :
    SCall R env usr_hashRows [row, width, out, count] m Q :=
  rows_spec 7 (by decide) (by decide) hbuf hO hC hW hBO h

/-- The rows for one tree: passing the batch check certifies every scalar. The output words
are precisely the leaf digests and the remaining bytes outside the scratch buffer are preserved. -/
theorem usr_hashRows_40804_spec {row width buf out count : Word} {Q : List Word → Machine → Prop}
    (hbuf : m.load 64#256 = buf)
    (hO : out.toNat + 64 * count.toNat < 2 ^ 256)
    (hC : row.toNat + 4 * width.toNat * count.toNat < 2 ^ 256)
    (hW : buf.toNat + 1 + 4 * width.toNat ≤ 2 ^ 32)
    (hBO : ∀ k, k < count.toNat → buf.toNat + 1 + 4 * width.toNat ≤ out.toNat + 64 * k ∨
      out.toNat + 64 * k + 32 ≤ buf.toNat)
    (h : ∀ m' bad, (bad = 0#256 → ∀ k, k < count.toNat →
        rowOk env.calldata (row.toNat + 4 * width.toNat * k) width.toNat) →
      (∀ k, k < count.toNat → m'.load (out + BitVec.ofNat 256 (64 * k)) =
        leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat))) →
      HFrame m m' buf out width.toNat 64 count.toNat → Q [bad] m') :
    SCall R env usr_hashRows_40804 [row, width, out, count] m Q :=
  rows_spec 6 (by decide) (by decide) hbuf hO hC hW hBO h

end ZkEvm
