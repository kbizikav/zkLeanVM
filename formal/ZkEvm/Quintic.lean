module

public import ZkEvm.Parts
public import ZkStatement.Verifier.Tables

@[expose] public section

/-!
# The product of two quintic elements

The extension-operation table multiplies elements given by five coordinates that are themselves
field elements, modulo `X^5 + X^2 - 1`. The contracts' `_quinticProduct` fills nine coefficients
cell by cell (`convN`), folds the upper four down (`redStep`), and copies the lower five out. This
is the Lean verifier's `quinticMul` (`quintic_eq`, `fun_quinticProduct_spec`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- One step of the product of two polynomials of five coefficients: the cell `n` of the five by
five, added to the coefficient it belongs to. -/
def convStep (A B : ℕ → EF) (pr : List EF) (n : ℕ) : List EF :=
  pr.set (n / 5 + n % 5) (pr.getD (n / 5 + n % 5) 0 + A (n / 5) * B (n % 5))

/-- The first `n` steps of the product, from nine zeros. -/
def convN (A B : ℕ → EF) (n : ℕ) : List EF :=
  (List.range n).foldl (convStep A B) (List.replicate 9 0)

/-- One step of the reduction modulo `X^5 + X^2 - 1`: the coefficient `k` is put on the
coefficients `k - 5` and `k - 3`. -/
def redStep (pr : List EF) (k : ℕ) : List EF :=
  (pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0)).set (k - 3)
    ((pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0)).getD (k - 3) 0 -
      (pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0)).getD k 0)

/-- One more step. -/
theorem convN_succ (A B : ℕ → EF) (n : ℕ) : convN A B (n + 1) = convStep A B (convN A B n) n := by
  unfold convN
  rw [List.range_succ, List.foldl_append]
  rfl

/-- Nine coefficients. -/
theorem length_convN (A B : ℕ → EF) (n : ℕ) : (convN A B n).length = 9 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [convN_succ, convStep, List.length_set, ih]

/-- A step of the reduction keeps the length. -/
theorem length_redStep (pr : List EF) (k : ℕ) : (redStep pr k).length = pr.length := by
  rw [redStep, List.length_set, List.length_set]

/-- Steps of the reduction keep the length. -/
theorem length_foldl_redStep (l : List ℕ) : ∀ pr : List EF,
    (l.foldl redStep pr).length = pr.length := by
  induction l with
  | nil => exact fun _ => rfl
  | cons k l ih => exact fun pr => (ih _).trans (length_redStep pr k)

/-- What the contracts' product of two quintic elements computes is the Lean verifier's. -/
theorem quintic_eq (as bs : List EF) :
    ([8, 7, 6, 5].foldl redStep (convN (fun i => as.getD i 0) (fun i => bs.getD i 0) 25)).take 5 =
      quinticMul as bs := by
  have c0 : convN (fun i => as.getD i 0) (fun i => bs.getD i 0) 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0] :=
    rfl
  unfold quinticMul
  simp only [List.foldl_cons, List.foldl_nil, convN_succ, c0, convStep, redStep,
    List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
    Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, List.take_succ_cons,
    List.take_zero, List.cons.injEq, and_true]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- A block of `n` elements, as the contracts hold a fixed-size array. -/
def Blk (m : Machine) (p : Word) (n : ℕ) (f : ℕ → EF) : Prop :=
  ∀ k, k < n → m.load (p + BitVec.ofNat 256 k <<< 5) = packed (f k)

/-- A block of `k` zero words taken at the free memory pointer. -/
theorem blk_fresh {m : Machine} {cd : Array UInt8} (hcd : cd.size < 2 ^ 256) (hf : 128 ≤ free m)
    {size : Word} {k : ℕ} (hk : size.toNat = 32 * k) (hk40 : k ≤ 2 ^ 40)
    (hA : (m.load 64#256 + (size + 31#256 &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat ≤
      18446744073709551615)
    (hB : free m ≤ (m.load 64#256 + (size + 31#256 &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat) :
    free ((m.store 64#256 (m.load 64#256 + (size + 31#256 &&&
        115792089237316195423570985008687907853269984665640564039457584007913129639904#256))).write
      (m.load 64#256).toNat (readBytes cd (BitVec.ofNat 256 cd.size).toNat size.toNat)) = free m + 32 * k ∧
    free ((m.store 64#256 (m.load 64#256 + (size + 31#256 &&&
        115792089237316195423570985008687907853269984665640564039457584007913129639904#256))).write
      (m.load 64#256).toNat (readBytes cd (BitVec.ofNat 256 cd.size).toNat size.toNat)) < 2 ^ 64 ∧
    (∀ i, free m ≤ i → i < free m + 32 * k → Machine.byte ((m.store 64#256 (m.load 64#256 + (size + 31#256 &&&
        115792089237316195423570985008687907853269984665640564039457584007913129639904#256))).write
      (m.load 64#256).toNat (readBytes cd (BitVec.ofNat 256 cd.size).toNat size.toNat)) i = 0) ∧
    ∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → Machine.byte ((m.store 64#256 (m.load 64#256 + (size + 31#256 &&&
        115792089237316195423570985008687907853269984665640564039457584007913129639904#256))).write
      (m.load 64#256).toNat (readBytes cd (BitVec.ofNat 256 cd.size).toNat size.toNat)) i = m.byte i := by
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hr : (size + 31#256 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904#256).toNat = 32 * k := by
    rw [round31 (by omega), hk]
    omega
  have hnf : (m.load 64#256 + (size + 31#256 &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639904#256)).toNat =
      (m.load 64#256).toNat + 32 * k := by
    have e := BitVec.toNat_add (m.load 64#256) (size + 31#256 &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639904#256)
    rw [hr] at e
    rw [e]
    omega
  rw [hk]
  generalize m.load 64#256 + (size + 31#256 &&&
      115792089237316195423570985008687907853269984665640564039457584007913129639904#256) = nf at *
  refine ⟨?_, ?_, fun i h1 h2 => ?_, fun i hi hn => ?_⟩
  · show ((Machine.write _ _ _).load 64#256).toNat = _
    rw [Machine.load_write_ne _ _
      (Or.inl (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega)), Machine.load_store, hnf,
      hfm]
  · show ((Machine.write _ _ _).load 64#256).toNat < _
    rw [Machine.load_write_ne _ _
      (Or.inl (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega)), Machine.load_store]
    omega
  · rw [Machine.byte_write, ite_eq_left ⟨by omega, by rw [readBytes_length]; omega⟩,
      getD_readBytes]
    split
    · exact byteAt_ge (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcd]; omega)
    · rfl
  · rw [Machine.byte_write_ne _ _ (Or.inl (by omega)), Machine.byte_store_ne _ _
      (by rw [show (64#256 : Word).toNat = 64 from rfl]; omega)]

/-- The place of an element of a block. -/
theorem blk_toNat {p : Word} {k : ℕ} (h : p.toNat + 32 * k < 2 ^ 64) :
    (p + BitVec.ofNat 256 k <<< 5).toNat = p.toNat + 32 * k := by
  have e : (BitVec.ofNat 256 k <<< 5).toNat = 32 * k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_add, e]
  omega

/-- A store of an element of a block. -/
theorem Blk.set {m : Machine} {p : Word} {n : ℕ} {pr : List EF} (hn : pr.length = n)
    (h : Blk m p n fun k => pr.getD k 0) {k : ℕ} (hk : k < n) (hfit : p.toNat + 32 * n < 2 ^ 64)
    (v : EF) :
    Blk (m.store (p + BitVec.ofNat 256 k <<< 5) (packed v)) p n fun j => (pr.set k v).getD j 0 := by
  intro j hj
  have tk := blk_toNat (p := p) (k := k) (by omega)
  have tj := blk_toNat (p := p) (k := j) (by omega)
  by_cases e : j = k
  · subst e
    show _ = packed ((pr.set j v).getD j 0)
    rw [Machine.load_store, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    rfl
  · show _ = packed ((pr.set k v).getD j 0)
    rw [Machine.load_store_ne _ _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (fun e' => e e'.symm), ← List.getD_eq_getElem?_getD]
    exact h j hj

/-- A block read in a memory that kept its bytes. -/
theorem Blk.kept {m m' : Machine} {p : Word} {n : ℕ} {f : ℕ → EF} (h : Blk m p n f)
    (hfit : p.toNat + 32 * n < 2 ^ 64)
    (hk : ∀ i, p.toNat ≤ i → i < p.toNat + 32 * n → m'.byte i = m.byte i) : Blk m' p n f := by
  intro k hkn
  have tk := blk_toNat (p := p) (k := k) (by omega)
  rw [load_kept fun i h1 h2 => hk i (by omega) (by omega)]
  exact h k hkn

set_option maxHeartbeats 1000000 in
/-- `_quinticProduct`: a new block of the five coordinates of the product of two quintic
elements, as the Lean verifier's `quinticMul` gives them. -/
theorem fun_quinticProduct_spec (henv : env.self.funs = funs) (hcd : env.calldata.size < 2 ^ 256)
    (hf : 128 ≤ free m) {a b : Word} {as bs : List EF} {Q : List Word → Machine → Prop}
    (hA : Blk m a 5 fun k => as.getD k 0) (hB : Blk m b 5 fun k => bs.getD k 0)
    (ha : 96 ≤ a.toNat ∧ a.toNat + 160 ≤ free m) (hb : 96 ≤ b.toNat ∧ b.toNat + 160 ≤ free m)
    (h : ∀ m', Blk m' (m.load 64#256) 5 (fun k => (quinticMul as bs).getD k 0) →
      free m' = free m + 448 → free m' < 2 ^ 64 →
      (∀ i, i < free m → ¬(64 ≤ i ∧ i < 96) → m'.byte i = m.byte i) → Q [m.load 64#256] m') :
    SCall R env fun_quinticProduct [a, b] m Q := by
  refine SCall.intro ?_
  simp only [fun_quinticProduct, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  refine allocate_memory_spec fun hA1 hB1 => ?_
  rw [one_one]
  intro w5 h5
  subst h5
  yul_run using henv
  yul_vars
  rename_i w8 h8 _ h2
  subst h8 h2
  obtain ⟨f1, f1', z1, k1⟩ := blk_fresh (m := m) (cd := env.calldata) (size := 160#256) (k := 5) hcd
    hf rfl (by omega) hA1 hB1
  generalize Machine.write _ _ _ = m1 at f1 f1' z1 k1 ⊢
  have hf1 : 128 ≤ free m1 := by omega
  refine allocate_memory_spec fun hA2 hB2 => ?_
  rw [one_one]
  intro w10 h10
  subst h10
  yul_run using henv
  yul_vars
  obtain ⟨f2, f2', z2, k2⟩ := blk_fresh (m := m1) (cd := env.calldata) (size := 288#256) (k := 9) hcd
    hf1 rfl (by omega) hA2 hB2
  generalize Machine.write _ _ _ = m2 at f2 f2' z2 k2 ⊢
  subst_vars
  have hfm : free m = (m.load 64#256).toNat := rfl
  have hfm1 : free m1 = (m1.load 64#256).toNat := rfl
  have hf2 : free m2 = (m2.load 64#256).toNat := rfl
  have hA2' : (m1.load 64#256).toNat + 288 < 2 ^ 64 := by omega
  have hBa : Blk m2 a 5 fun k => as.getD k 0 :=
    hA.kept (by omega) fun i h1 h2 => (k2 i (by omega) (by omega)).trans (k1 i (by omega) (by omega))
  have hBb : Blk m2 b 5 fun k => bs.getD k 0 :=
    hB.kept (by omega) fun i h1 h2 => (k2 i (by omega) (by omega)).trans (k1 i (by omega) (by omega))
  have hP0 : Blk m2 (m1.load 64#256) 9 fun k =>
      (convN (fun i => as.getD i 0) (fun i => bs.getD i 0) (5 * 0)).getD k 0 := by
    intro k hk
    have tk := blk_toNat (p := m1.load 64#256) (k := k) (by omega)
    rw [load_zero fun i hi => z2 _ (by omega) (by omega)]
    have e0 : (convN (fun i => as.getD i 0) (fun i => bs.getD i 0) (5 * 0)).getD k 0 = 0 := by
      interval_cases k <;> rfl
    show _ = packed ((convN (fun i => as.getD i 0) (fun i => bs.getD i 0) (5 * 0)).getD k 0)
    rw [e0, packed_zero]
  generalize hAf : (fun i => as.getD i 0) = A at *
  generalize hBf : (fun i => bs.getD i 0) = B at *
  refine SExecs.loop ?_
  refine STurns.inv (fun l m' => ∃ (i : ℕ) (x14 x15 x16 : Word),
    l = [a, b, m.load 64#256, 160#256, 0#256, m.load 64#256, 160#256, 0#256, 288#256, 0#256,
      m1.load 64#256, 288#256, 0#256, BitVec.ofNat 256 i, x14, x15, x16, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0] ∧ i ≤ 5 ∧ Blk m' (m1.load 64#256) 9 (fun k => (convN A B (5 * i)).getD k 0) ∧
    ∀ b, ¬((m1.load 64#256).toNat ≤ b ∧ b < (m1.load 64#256).toNat + 288) →
      m'.byte b = m2.byte b) ?_ ?_
  · exact ⟨0, 0, 0, 0, rfl, Nat.zero_le _, hP0, fun _ _ => rfl⟩
  rintro l m3 ⟨i, x14, x15, x16, rfl, hi, hP, hFr⟩
  yul_run using henv
  all_goals yul_vars
  · rename_i w17 h17 hx
    subst h17
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (5#256 : Word).toNat = 5 from rfl] at hx
    have hie : i = 5 := by omega
    subst hie
    refine SExecs.loop ?_
    refine STurns.inv (fun l m' => ∃ (k : ℕ) (z18 z20 z21 z22 z24 z25 : Word),
      l = [a, b, m.load 64#256, 160#256, 0#256, m.load 64#256, 160#256, 0#256, 288#256, 0#256,
        m1.load 64#256, 288#256, 0#256, BitVec.ofNat 256 5, x14, x15, x16, BitVec.ofNat 256 k, z18, 0, z20, z21,
        z22, 0, z24, z25, 0] ∧ 4 ≤ k ∧ k ≤ 8 ∧
      Blk m' (m1.load 64#256) 9
        (fun j => (([8, 7, 6, 5].take (8 - k)).foldl redStep (convN A B 25)).getD j 0) ∧
      ∀ b, ¬((m1.load 64#256).toNat ≤ b ∧ b < (m1.load 64#256).toNat + 288) →
        m'.byte b = m2.byte b) ?_ ?_
    · exact ⟨8, 0, 0, 0, 0, 0, 0, rfl, by omega, by omega,
        by simpa only [Nat.sub_self, List.take_zero, List.foldl_nil, Nat.reduceMul] using hP, hFr⟩
    rintro l m5 ⟨k, z18, z20, z21, z22, z24, z25, rfl, hk4, hk8, hPk, hFr5⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i _ _ w26 h26 hkx
      subst h26
      rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
        BitVec.lt_def, ofNat_toNat_lt (by omega), show (5#256 : Word).toNat = 5 from rfl] at hkx
      have hk4' : k = 4 := by omega
      subst hk4'
      rw [show List.take (8 - 4) [8, 7, 6, 5] = [8, 7, 6, 5] from rfl] at hPk
      have hq := quintic_eq as bs
      rw [hAf, hBf] at hq
      generalize List.foldl redStep (convN A B 25) [8, 7, 6, 5] = pr at hPk hq
      refine SExecs.loop ?_
      refine STurns.inv (fun l m' => ∃ (i : ℕ),
        l = [a, b, m.load 64#256, 160#256, 0#256, m.load 64#256, 160#256, 0#256, 288#256, 0#256,
        m1.load 64#256, 288#256, 0#256, BitVec.ofNat 256 5, x14, x15, x16, BitVec.ofNat 256 4, z18, 0, z20, z21,
          z22, 0, z24, z25, BitVec.ofNat 256 i] ∧ i ≤ 5 ∧
        Blk m' (m.load 64#256) i (fun j => pr.getD j 0) ∧
        Blk m' (m1.load 64#256) 9 (fun j => pr.getD j 0) ∧
        ∀ b, ¬((m.load 64#256).toNat ≤ b ∧ b < (m.load 64#256).toNat + 160) →
          ¬((m1.load 64#256).toNat ≤ b ∧ b < (m1.load 64#256).toNat + 288) →
          m'.byte b = m2.byte b) ?_ ?_
      · exact ⟨0, rfl, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), hPk,
          fun b _ hb => hFr5 b hb⟩
      rintro l m7 ⟨i, rfl, hi, hR, hPr, hFr7⟩
      yul_run using henv
      all_goals yul_vars
      · rename_i hx
        rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
          show (5#256 : Word).toNat = 5 from rfl] at hx
        have hie : i = 5 := by omega
        subst hie
        have h64 : m7.load 64#256 = m2.load 64#256 :=
          load_kept fun b h1 h2 => hFr7 b
            (by rw [show (64#256 : Word).toNat = 64 from rfl] at h1 h2; omega)
            (by rw [show (64#256 : Word).toNat = 64 from rfl] at h1 h2; omega)
        refine h m7 (fun j hj => ?_) ?_ ?_ fun b hb hn => ?_
        · show m7.load _ = packed ((quinticMul as bs).getD j 0)
          rw [hR j hj, ← hq]
          show packed (pr.getD j 0) = packed ((pr.take 5).getD j 0)
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
        · show (m7.load 64#256).toNat = _
          rw [h64]
          omega
        · show (m7.load 64#256).toNat < _
          rw [h64]
          omega
        · rw [hFr7 b (by omega) (by omega), k2 b (by omega) hn, k1 b hb hn]
      · rename_i hlt5
        rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
          show (5#256 : Word).toNat = 5 from rfl] at hlt5
        refine memory_array_index_access_array_uint256_b_spec fun _ => ?_
        rw [one_one]
        intro _
        rw [hPr i (by omega)]
        yul_run using henv
        yul_vars
        refine memory_array_index_access_array_uint256_memory_ptr_spec fun _ => ?_
        rw [one_one]
        intro _
        yul_run using henv
        yul_vars
        rename_i wi hwi
        rw [← BitVec.ofNat_add] at hwi
        subst hwi
        have ti := blk_toNat (p := m.load 64#256) (k := i) (by omega)
        refine fun _ => ⟨i + 1, rfl, by omega, fun j hj => ?_, ?_,
          fun b hb1 hb2 => (Machine.byte_store_ne _ _ (by omega)).trans (hFr7 b hb1 hb2)⟩
        · by_cases e : j = i
          · subst e
            exact Machine.load_store _ _ _
          · have tj := blk_toNat (p := m.load 64#256) (k := j) (by omega)
            rw [Machine.load_store_ne _ _ (by omega)]
            exact hR j (by omega)
        · exact hPr.kept (by omega) fun b h1 h2 => Machine.byte_store_ne _ _ (by omega)
    · rename_i w18 w19 hkc h18 h19 hz
      rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
        ofNat_toNat_lt (by omega), show (5#256 : Word).toNat = 5 from rfl, Nat.not_lt] at hkc
      have e18 : w18 = BitVec.ofNat 256 (k - 5) := by
        rw [h18]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega),
          ofNat_toNat_lt (by omega)]
        omega
      subst e18
      have hprl : (List.foldl redStep (convN A B 25) (List.take (8 - k) [8, 7, 6, 5])).length = 9 :=
        (length_foldl_redStep _ _).trans (length_convN A B 25)
      have hnext : List.take (8 - (k - 1)) [8, 7, 6, 5] = List.take (8 - k) [8, 7, 6, 5] ++ [k] := by
        interval_cases k <;> rfl
      generalize hpr : List.foldl redStep (convN A B 25) (List.take (8 - k) [8, 7, 6, 5]) = pr at *
      refine memory_array_index_access_array_uint256_b_spec fun _ => ?_
      rw [one_one]
      intro _ w20 h20
      rw [hPk (k - 5) (by omega)] at h20
      subst h20
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_b_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hPk k (by omega)]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      intro w21 h21
      subst h21
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_b_spec fun _ => ?_
      rw [one_one]
      intro _
      yul_run using henv
      yul_vars
      rename_i w19' h19' _ _ w22 w23 h22 h23 hz2
      subst h19'
      have e22 : w22 = BitVec.ofNat 256 (k - 3) := by
        rw [h22]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega),
          ofNat_toNat_lt (by omega)]
        omega
      subst e22
      have hP1 := Blk.set hprl hPk (k := k - 5) (by omega) (by omega)
        (pr.getD (k - 5) 0 + pr.getD k 0)
      have t5 := blk_toNat (p := m1.load 64#256) (k := k - 5) (by omega)
      have hFr6 : ∀ b, ¬((m1.load 64#256).toNat ≤ b ∧ b < (m1.load 64#256).toNat + 288) →
          (m5.store (m1.load 64#256 + BitVec.ofNat 256 (k - 5) <<< 5)
            (packed (pr.getD (k - 5) 0 + pr.getD k 0))).byte b = m2.byte b :=
        fun b hb => (Machine.byte_store_ne _ _ (by omega)).trans (hFr5 b hb)
      have hp1l : (pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0)).length = 9 := by
        rw [List.length_set, hprl]
      have hred : redStep pr k = (pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0)).set (k - 3)
          ((pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0)).getD (k - 3) 0 -
            (pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0)).getD k 0) := rfl
      generalize pr.set (k - 5) (pr.getD (k - 5) 0 + pr.getD k 0) = p1 at hP1 hp1l hred
      generalize Machine.store m5 _ _ = m6 at hP1 hFr6 ⊢
      refine memory_array_index_access_array_uint256_b_spec fun _ => ?_
      rw [one_one]
      intro _ w24 h24
      rw [hP1 (k - 3) (by omega)] at h24
      subst h24
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_b_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hP1 k (by omega)]
      yul_run using henv
      yul_vars
      refine usr_subLanes_spec ?_
      rw [one_one, subW_packed]
      intro w25 h25
      subst h25
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_b_spec fun _ => ?_
      rw [one_one]
      intro _
      yul_run using henv
      yul_vars
      rename_i w23' h23' _ _
      subst h23'
      refine decrement_spec fun _ => ?_
      rw [one_one]
      intro w17 h17
      have e17 : w17 = BitVec.ofNat 256 (k - 1) := by
        rw [h17]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega),
          show (~~~0#256 : Word).toNat = 2 ^ 256 - 1 from rfl]
        omega
      subst e17
      yul_run using henv
      have t3 := blk_toNat (p := m1.load 64#256) (k := k - 3) (by omega)
      refine fun _ => ⟨k - 1, BitVec.ofNat 256 (k - 5), packed (pr.getD (k - 5) 0),
        packed (pr.getD (k - 5) 0 + pr.getD k 0), BitVec.ofNat 256 (k - 3),
        packed (p1.getD (k - 3) 0), packed (p1.getD (k - 3) 0 - p1.getD k 0), rfl, by omega,
        by omega, ?_, fun b hb => (Machine.byte_store_ne _ _ (by omega)).trans (hFr6 b hb)⟩
      rw [hnext, List.foldl_append, hpr, List.foldl_cons, List.foldl_nil, hred]
      exact Blk.set hp1l hP1 (by omega) (by omega) _
  · rename_i w14 h14 w14' h14' hlt
    subst h14 h14'
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
      show (5#256 : Word).toNat = 5 from rfl] at hlt
    refine SExecs.loop ?_
    refine STurns.inv (fun l m' => ∃ (j : ℕ) (y15 y16 : Word),
      l = [a, b, m.load 64#256, 160#256, 0#256, m.load 64#256, 160#256, 0#256, 288#256, 0#256,
        m1.load 64#256, 288#256, 0#256, BitVec.ofNat 256 i, BitVec.ofNat 256 j, y15, y16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧ j ≤ 5 ∧
      Blk m' (m1.load 64#256) 9 (fun k => (convN A B (5 * i + j)).getD k 0) ∧
      ∀ b, ¬((m1.load 64#256).toNat ≤ b ∧ b < (m1.load 64#256).toNat + 288) →
        m'.byte b = m2.byte b) ?_ ?_
    · exact ⟨0, x15, x16, rfl, Nat.zero_le _, hP, hFr⟩
    rintro l m4 ⟨j, y15, y16, rfl, hj, hPj, hFr4⟩
    yul_run using henv
    all_goals yul_vars
    · rename_i wi hx hwi
      rw [← BitVec.ofNat_add] at hwi
      subst hwi
      rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, ofNat_toNat_lt (by omega),
        show (5#256 : Word).toNat = 5 from rfl] at hx
      have hje : j = 5 := by omega
      subst hje
      refine fun _ => ⟨i + 1, BitVec.ofNat 256 5, y15, y16, rfl, by omega, ?_, hFr4⟩
      rw [show 5 * (i + 1) = 5 * i + 5 from by ring]
      exact hPj
    · rename_i hjl
      rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, ofNat_toNat_lt (by omega),
        show (5#256 : Word).toNat = 5 from rfl] at hjl
      refine checked_add_spec fun _ => ?_
      rw [one_one, ← BitVec.ofNat_add]
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_b_spec fun _ => ?_
      rw [one_one]
      have hBa4 : Blk m4 a 5 A := hBa.kept (by omega) fun i h1 h2 => hFr4 i (by omega)
      have hBb4 : Blk m4 b 5 B := hBb.kept (by omega) fun i h1 h2 => hFr4 i (by omega)
      intro _ w15 h15
      rw [hPj (i + j) (by omega)] at h15
      subst h15
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_memory_ptr_spec fun _ => ?_
      rw [one_one]
      intro _ w16 h16
      rw [hBa4 i hlt] at h16
      subst h16
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_memory_ptr_spec fun _ => ?_
      rw [one_one]
      intro _
      rw [hBb4 j hjl]
      yul_run using henv
      yul_vars
      refine fun_mulPacked_spec ?_
      rw [one_one, mulW_packed]
      yul_run using henv
      yul_vars
      refine usr_addLanes_spec ?_
      rw [one_one, addW_packed]
      yul_run using henv
      yul_vars
      refine checked_add_spec fun _ => ?_
      rw [one_one, ← BitVec.ofNat_add]
      yul_run using henv
      yul_vars
      refine memory_array_index_access_array_uint256_b_spec fun _ => ?_
      rw [one_one]
      intro _
      yul_run using henv
      yul_vars
      rename_i wj hwj
      rw [← BitVec.ofNat_add] at hwj
      subst hwj
      have hstep : convN A B (5 * i + j + 1) = (convN A B (5 * i + j)).set (i + j)
          ((convN A B (5 * i + j)).getD (i + j) 0 + A i * B j) := by
        rw [convN_succ, convStep, show (5 * i + j) / 5 = i from by omega,
          show (5 * i + j) % 5 = j from by omega]
      have tk := blk_toNat (p := m1.load 64#256) (k := i + j) (by omega)
      refine fun _ => ⟨j + 1, packed ((convN A B (5 * i + j)).getD (i + j) 0), packed (A i), rfl,
        by omega, ?_, fun b hb => ?_⟩
      · rw [show 5 * i + (j + 1) = 5 * i + j + 1 from rfl, hstep]
        exact Blk.set (length_convN A B _) hPj (by omega) (by omega) _
      · rw [Machine.byte_store_ne _ _ (by omega)]
        exact hFr4 b hb

end ZkEvm
