module

public import ZkEvm.Util

@[expose] public section

/-!
# The base-field folding table in Rounds

Each group of eight weights occupies 320 bytes. For each of the five coefficients, one word
holds the odd weights in four 64-bit lanes, the next holds the even weights. The words reverse
the order of the scalars in a calldata word, so a product's top lane gives four dot-product terms.
-/

namespace ZkEvm

open ZkLeanVM.Evm

/-- One weight per word in the input of the transposition. -/
def weightAt (m : Machine) (src : Word) (i : ℕ) : Word :=
  m.load (src + BitVec.ofNat 256 (32 * i))

/-- The leading 32 bits of each word, set 64 bits apart. -/
def transpose4 (a b c d : Word) : Word :=
  a >>> 224 ||| b >>> 160 &&& 79228162495817593519834398720#256 |||
    (c >>> 96 &&& 1461501636990620551282746369252908412224164331520#256 |||
      d >>> 32 &&& 26959946660873538059280334323183841250429478006438217036639575736320#256)

/-- The two parities in a group start at its odd and even indices, in that order. -/
def tableWord (w : ℕ → Word) (g q k : ℕ) : Word :=
  let i := 8 * g + (1 - q)
  transpose4 (w i <<< (32 * k)) (w (i + 2) <<< (32 * k))
    (w (i + 4) <<< (32 * k)) (w (i + 6) <<< (32 * k))

def tableAt (p : Word) (g q k : ℕ) : Word :=
  p + BitVec.ofNat 256 (320 * g + 32 * q + 64 * k)

/-- All words read by the base-field dot product, for `n` groups of eight. -/
def BaseTable (m : Machine) (p : Word) (w : ℕ → Word) (n : ℕ) : Prop :=
  ∀ g q k, g < n → q < 2 → k < 5 → m.load (tableAt p g q k) = tableWord w g q k

/-- The layout only depends on the weights in the active row. -/
theorem BaseTable.congr {m : Machine} {ptr : Word} {n : ℕ} {x y : ℕ → Word}
    (h : BaseTable m ptr x n) (hxy : ∀ i, i < 8 * n → x i = y i) : BaseTable m ptr y n := by
  intro g q k hg hq hk
  rw [h g q k hg hq hk]
  simp only [tableWord]
  rw [hxy _ (by omega), hxy _ (by omega), hxy _ (by omega), hxy _ (by omega)]

/-! ## The three loops of the transposition -/

private structure Building (m : Machine) (src : Word) (n t : ℕ) (m' : Machine) : Prop where
  written : ∀ g q k, g < n → q < 2 → k < 5 → 10 * g + 5 * q + k < t →
    m'.load (tableAt (m.load 64#256) g q k) = tableWord (weightAt m src) g q k
  next : m'.load 64#256 = m.load 64#256 + BitVec.ofNat 256 (320 * n)
  kept : ∀ i, ¬(64 ≤ i ∧ i < 96) → ¬(free m ≤ i ∧ i < free m + 320 * n) → m'.byte i = m.byte i

variable {R : Array UInt8 → Prop} {env : Env} {m m' : Machine} {src : Word} {n t g q k : ℕ}

private theorem Building.start (m : Machine) (src : Word) (n : ℕ) :
    Building m src n 0 (m.store 64#256 (m.load 64#256 + BitVec.ofNat 256 (320 * n))) := by
  have := c64
  exact ⟨fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), Machine.load_store _ _ _,
    fun i h _ => Machine.byte_store_ne _ _ (by omega)⟩

private theorem Building.read (b : Building m src n t m') (hf : free m < 2 ^ 64)
    (hs : 96 ≤ src.toNat ∧ src.toNat + 256 * n ≤ free m) {i : ℕ} (hi : i < 8 * n) :
    m'.load (src + BitVec.ofNat 256 (32 * i)) = weightAt m src i := by
  have haddr : (src + BitVec.ofNat 256 (32 * i)).toNat = src.toNat + 32 * i :=
    toNat_addLit (by omega)
  exact load_kept fun j _ _ => b.kept j (by omega) (by omega)

private theorem tableAt_toNat (hf : free m < 2 ^ 64) (hg : g < 4) (hq : q < 2) (hk : k < 5) :
    (tableAt (m.load 64#256) g q k).toNat = free m + (320 * g + 32 * q + 64 * k) := by
  unfold tableAt
  rw [toNat_addLit (by unfold free at hf; omega)]
  rfl

private theorem Building.write (b : Building m src n (10 * g + 5 * q + k) m')
    (hn : n ≤ 4) (hf : 128 ≤ free m) (hf2 : free m < 2 ^ 64)
    (hg : g < n) (hq : q < 2) (hk : k < 5) :
    Building m src n (10 * g + 5 * q + (k + 1))
      (m'.store (tableAt (m.load 64#256) g q k) (tableWord (weightAt m src) g q k)) := by
  have haddr := tableAt_toNat hf2 (show g < 4 by omega) hq hk
  have := c64
  refine ⟨fun u v w hu hv hw ht => ?_, ?_, fun i h64 hblock => ?_⟩
  · by_cases h : 10 * u + 5 * v + w < 10 * g + 5 * q + k
    · have huvw := tableAt_toNat hf2 (show u < 4 by omega) hv hw
      rw [Machine.load_store_ne _ _ (by omega)]
      exact b.written _ _ _ hu hv hw h
    · have hu' : u = g := by omega
      subst u
      have hv' : v = q := by omega
      subst v
      have hw' : w = k := by omega
      subst w
      exact Machine.load_store _ _ _
  · rw [Machine.load_store_ne _ _ (by omega)]
    exact b.next
  · rw [Machine.byte_store_ne _ _ (by omega)]
    exact b.kept i h64 hblock

private theorem Building.done (b : Building m src n (10 * n) m') :
    BaseTable m' (m.load 64#256) (weightAt m src) n :=
  fun _ _ _ hg hq hk => b.written _ _ _ hg hq hk (by omega)

private theorem sourceAddr (src : Word) (g : ℕ) {q : ℕ} (hq : q < 2) :
    src + (BitVec.ofNat 256 g <<< 3 + (1#256 - BitVec.ofNat 256 q)) <<< 5 =
      src + BitVec.ofNat 256 (32 * (8 * g + (1 - q))) := by
  interval_cases q <;> bv_omega

private theorem sourceNext (src : Word) (i j : ℕ) :
    src + BitVec.ofNat 256 (32 * i) + BitVec.ofNat 256 (32 * j) =
      src + BitVec.ofNat 256 (32 * (i + j)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem tableAddr (p : Word) (g q k : ℕ) :
    p + BitVec.ofNat 256 g * 320#256 + BitVec.ofNat 256 q <<< 5 + BitVec.ofNat 256 k <<< 6 =
      tableAt p g q k := by
  unfold tableAt
  bv_omega

/-- Solc emits two copies in the entry, differing in the locals and the number of groups.
Both instances below are checked against the generated statements by definitional equality. -/
private def prepareTableCode (input out groups : ℕ) : List Stmt :=
  let g := out + 1
  let q := out + 2
  let src := out + 3
  let a := out + 4
  let b := out + 5
  let c := out + 6
  let d := out + 7
  let dst := out + 8
  let k := out + 9
  [.set [out] (.op .mload [.lit 64]),
   .expr (.op .mstore [.lit 64, .op .add [.var out, .lit (320 * groups)]]),
   .set [g] (.lit 0),
   .loop (.op .lt [.var g, .lit groups]) [.set [g] (.op .add [.var g, .lit 1])]
    [.set [q] (.lit 0),
     .loop (.op .lt [.var q, .lit 2]) [.set [q] (.op .add [.var q, .lit 1])]
      [.set [src] (.op .add [.var input, .op .shl [.lit 5,
        .op .add [.op .shl [.lit 3, .var g], .op .sub [.lit 1, .var q]]]]),
       .set [a] (.op .mload [.var src]),
       .set [b] (.op .mload [.op .add [.var src, .lit 64]]),
       .set [c] (.op .mload [.op .add [.var src, .lit 128]]),
       .set [d] (.op .mload [.op .add [.var src, .lit 192]]),
       .set [dst] (.op .add [.op .add [.var out, .op .mul [.var g, .lit 320]],
         .op .shl [.lit 5, .var q]]),
       .set [k] (.lit 0),
       .loop (.op .lt [.var k, .lit 5]) [.set [k] (.op .add [.var k, .lit 1])]
        [.expr (.op .mstore [.op .add [.var dst, .op .shl [.lit 6, .var k]],
          .op .or [.op .or [.op .shr [.lit 224, .var a],
            .op .and [.op .shr [.lit 160, .var b], .lit 79228162495817593519834398720]],
            .op .or [.op .and [.op .shr [.lit 96, .var c],
              .lit 1461501636990620551282746369252908412224164331520],
              .op .and [.op .shr [.lit 32, .var d],
                .lit 26959946660873538059280334323183841250429478006438217036639575736320]]]]),
         .set [a] (.op .shl [.lit 32, .var a]), .set [b] (.op .shl [.lit 32, .var b]),
         .set [c] (.op .shl [.lit 32, .var c]), .set [d] (.op .shl [.lit 32, .var d])]]]]

def initialFold : List Stmt :=
  noAt (loopAt (yesAt (yesAt Rounds.main 1) 0) 118) 58

def prepareTable16 : List Stmt := ((noAt initialFold 18).drop 5).take 4

def prepareTable32 : List Stmt := ((yesAt (yesAt initialFold 18) 0).drop 10).take 4

private theorem nextLane (w : Word) (i : ℕ) : (w <<< (32 * i)) <<< 32 = w <<< (32 * (i + 1)) := by
  rw [← BitVec.shiftLeft_add, Nat.mul_succ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem prepareTableCode_spec {input out : ℕ} {l : List Word}
    (hi : input < out) (hl : out + 10 ≤ l.length) (hn : n ≤ 4)
    (hf : 128 ≤ free m) (hf2 : free m < 2 ^ 64)
    (hsrc : l.getD input 0 = src) (hs : 96 ≤ src.toNat ∧ src.toNat + 256 * n ≤ free m)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', l'.getD out 0 = m.load 64#256 →
      BaseTable m' (m.load 64#256) (weightAt m src) n →
      m'.load 64#256 = m.load 64#256 + BitVec.ofNat 256 (320 * n) →
      (∀ i, ¬(64 ≤ i ∧ i < 96) → ¬(free m ≤ i ∧ i < free m + 320 * n) → m'.byte i = m.byte i) →
      Q .next l' m') :
    SExecs R env (prepareTableCode input out n) l m Q := by
  unfold prepareTableCode
  yul_run
  yul_locals
  rename_i _ p hp _ j hj
  subst p j
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ g : ℕ,
      g ≤ n ∧ out + 10 ≤ l'.length ∧ l'.getD input 0 = src ∧ l'.getD out 0 = m.load 64#256 ∧
      l'.getD (out + 1) 0 = BitVec.ofNat 256 g ∧ Building m src n (10 * g) m')
    ⟨0, Nat.zero_le _, by simpa, by yul_locals; exact hsrc, by yul_locals, by yul_locals,
      Building.start _ _ _⟩ ?_
  rintro l1 m1 ⟨g, hg, hl1, hs1, ho1, h1, b1⟩
  yul_run
  · rename_i hge
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, h1,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hge
    have hgn : g = n := by omega
    subst g
    exact h l1 m1 ho1 b1.done b1.next b1.kept
  rename_i hlt q0 hq0
  subst q0
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, h1,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hlt
  have hg' : g < n := by omega
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ q : ℕ,
      q ≤ 2 ∧ out + 10 ≤ l'.length ∧ l'.getD input 0 = src ∧ l'.getD out 0 = m.load 64#256 ∧
      l'.getD (out + 1) 0 = BitVec.ofNat 256 g ∧ l'.getD (out + 2) 0 = BitVec.ofNat 256 q ∧
      Building m src n (10 * g + 5 * q) m')
    ⟨0, Nat.zero_le _, by simpa, by yul_locals; exact hs1, by yul_locals; exact ho1,
      by yul_locals; exact h1, by yul_locals, b1⟩ ?_
  rintro l2 m2 ⟨q, hq, hl2, hs2, ho2, h2g, h2, b2⟩
  yul_run
  · yul_locals
    rename_i hge j hj
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, h2,
      BitVec.toNat_ofNat, show (2#256).toNat = 2 from rfl] at hge
    have hq' : q = 2 := by omega
    rw [h2g, ofNat_succ] at hj
    rw [show 10 * g + 5 * q = 10 * (g + 1) by omega] at b2
    exact fun _ => ⟨g + 1, hg', hl2, hs2, ho2, hj, b2⟩
  yul_locals
  rename_i hltq addr haddr a b c d dst k0 hk0 _ ha _ hb _ hc _ hd hdst
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, h2,
    BitVec.toNat_ofNat, show (2#256).toNat = 2 from rfl] at hltq
  have hq' : q < 2 := by omega
  let i := 8 * g + (1 - q)
  rw [hs2, h2g, h2, sourceAddr src g hq'] at haddr
  rw [ho2, h2g, h2] at hdst
  subst addr dst k0
  rw [b2.read hf2 hs (by omega)] at ha
  rw [sourceNext src i 2, b2.read hf2 hs (by unfold i; omega)] at hb
  rw [sourceNext src i 4, b2.read hf2 hs (by unfold i; omega)] at hc
  rw [sourceNext src i 6, b2.read hf2 hs (by unfold i; omega)] at hd
  subst a b c d
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ k : ℕ,
      k ≤ 5 ∧ out + 10 ≤ l'.length ∧ l'.getD input 0 = src ∧ l'.getD out 0 = m.load 64#256 ∧
      l'.getD (out + 1) 0 = BitVec.ofNat 256 g ∧ l'.getD (out + 2) 0 = BitVec.ofNat 256 q ∧
      l'.getD (out + 4) 0 = weightAt m src i <<< (32 * k) ∧
      l'.getD (out + 5) 0 = weightAt m src (i + 2) <<< (32 * k) ∧
      l'.getD (out + 6) 0 = weightAt m src (i + 4) <<< (32 * k) ∧
      l'.getD (out + 7) 0 = weightAt m src (i + 6) <<< (32 * k) ∧
      l'.getD (out + 8) 0 =
        m.load 64#256 + BitVec.ofNat 256 g * 320#256 + BitVec.ofNat 256 q <<< 5 ∧
      l'.getD (out + 9) 0 = BitVec.ofNat 256 k ∧ Building m src n (10 * g + 5 * q + k) m') ?_ ?_
  · refine ⟨0, Nat.zero_le _, ?_⟩
    yul_locals
    simp only [Nat.mul_zero, BitVec.shiftLeft_zero]
    refine ⟨hl2, hs2, ho2, h2g, h2, ?_, ?_, ?_, ?_, ?_, ?_, b2⟩ <;> trivial
  rintro l3 m3 ⟨k, hk, hl3, hs3, ho3, h3g, h3q, ha, hb, hc, hd, hdst, h3, b3⟩
  yul_run
  · yul_locals
    rename_i hge j hj
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, h3,
      BitVec.toNat_ofNat, show (5#256).toNat = 5 from rfl] at hge
    rw [h3q, ofNat_succ] at hj
    rw [show 10 * g + 5 * q + k = 10 * g + 5 * (q + 1) by omega] at b3
    exact fun _ => ⟨q + 1, hq', hl3, hs3, ho3, h3g, hj, b3⟩
  yul_locals
  rename_i hltk _ a' ha' b' c' d' j hb' hc' hd' hj
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, h3,
    BitVec.toNat_ofNat, show (5#256).toNat = 5 from rfl] at hltk
  have hk' : k < 5 := by omega
  rw [ha, nextLane] at ha'
  rw [hb, nextLane] at hb'
  rw [hc, nextLane] at hc'
  rw [hd, nextLane] at hd'
  rw [h3, ofNat_succ] at hj
  refine fun _ => ⟨k + 1, hk', hl3, hs3, ho3, h3g, h3q, ha', hb', hc', hd', hdst, hj, ?_⟩
  rw [hdst, h3, tableAddr, ha, hb, hc, hd]
  exact b3.write hn hf hf2 hg' hq' hk'

/-- The width-16 branch in Rounds places its twenty table words at the free memory pointer. -/
theorem prepareTable16_spec {l : List Word} (hl : 141 ≤ l.length)
    (hf : 128 ≤ free m) (hf2 : free m < 2 ^ 64)
    (hsrc : l.getD 130 0 = src) (hs : 96 ≤ src.toNat ∧ src.toNat + 512 ≤ free m)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', l'.getD 131 0 = m.load 64#256 →
      BaseTable m' (m.load 64#256) (weightAt m src) 2 →
      m'.load 64#256 = m.load 64#256 + 640#256 →
      (∀ i, ¬(64 ≤ i ∧ i < 96) → ¬(free m ≤ i ∧ i < free m + 640) → m'.byte i = m.byte i) →
      Q .next l' m') :
    SExecs R env prepareTable16 l m Q :=
  prepareTableCode_spec (input := 130) (out := 131) (n := 2) (by decide) hl (by decide)
    hf hf2 hsrc hs h

/-- The width-32 branch transposes both halves of its wide weight vector. -/
theorem prepareTable32_spec {l : List Word} (hl : 127 ≤ l.length)
    (hf : 128 ≤ free m) (hf2 : free m < 2 ^ 64)
    (hsrc : l.getD 110 0 = src) (hs : 96 ≤ src.toNat ∧ src.toNat + 1024 ≤ free m)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ (l' : List Word) m', l'.getD 117 0 = m.load 64#256 →
      BaseTable m' (m.load 64#256) (weightAt m src) 4 →
      m'.load 64#256 = m.load 64#256 + 1280#256 →
      (∀ i, ¬(64 ≤ i ∧ i < 96) → ¬(free m ≤ i ∧ i < free m + 1280) → m'.byte i = m.byte i) →
      Q .next l' m') :
    SExecs R env prepareTable32 l m Q :=
  prepareTableCode_spec (input := 110) (out := 117) (n := 4) (by decide) hl (by decide)
    hf hf2 hsrc hs h

end ZkEvm
