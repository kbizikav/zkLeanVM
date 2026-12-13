module

public import ZkEvm.Fold
public import ZkEvm.Util
public import ZkLeanVM.ExtField

@[expose] public section

/-!
# The contracts' folding of a leaf: the dot product

`fold16` takes a row of sixteen values in the call's data and the weights laid out in the memory,
and returns their inner product as one word. A row of base-field elements goes by `accumulate`:
sixteen scalars against two words a weight, 80 bits a coefficient, whose sums do not carry
(`fun_fold16_base_spec`, and `baseOut_packed`: the word returned holds the extension element
`∑ ofBase sⱼ * wⱼ`). A row of extension elements goes by three sums of products by the modulus
`2^255 + 2^102 - 1`, of the low halves, of the high halves and of their sums
(`fun_fold16_ext_spec`: which word that is, as a function of the row and the weights).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-! ## A row of base-field elements against the weights -/

/-- `accumulate` adds a scalar's multiples of two words of the memory. -/
theorem usr_accumulate_spec {s w ca cb : Word} {Q : List Word → Machine → Prop}
    (h : ∀ a b, a = ca + s * m.load w → b = cb + s * m.load (w + 32#256) → Q [a, b] m) :
    SCall R env usr_accumulate [s, w, ca, cb] m Q := by
  refine SCall.intro ?_
  simp only [usr_accumulate, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  rename_i a b _ ha _ hb
  exact h a b ha hb

/-- The sixteen scalars of two words of the calldata. -/
def scal16 (w0 w1 : Word) : ℕ → Word
  | 0 => w0 >>> 224
  | 1 => w0 >>> 192 &&& 4294967295#256
  | 2 => w0 >>> 160 &&& 4294967295#256
  | 3 => w0 >>> 128 &&& 4294967295#256
  | 4 => w0 >>> 96 &&& 4294967295#256
  | 5 => w0 >>> 64 &&& 4294967295#256
  | 6 => w0 >>> 32 &&& 4294967295#256
  | 7 => w0 &&& 4294967295#256
  | 8 => w1 >>> 224
  | 9 => w1 >>> 192 &&& 4294967295#256
  | 10 => w1 >>> 160 &&& 4294967295#256
  | 11 => w1 >>> 128 &&& 4294967295#256
  | 12 => w1 >>> 96 &&& 4294967295#256
  | 13 => w1 >>> 64 &&& 4294967295#256
  | 14 => w1 >>> 32 &&& 4294967295#256
  | 15 => w1 &&& 4294967295#256
  | _ => 0

/-- The first words of the sixteen weights laid out for base-field rows. -/
def radLoAt (m : Machine) (ptr : Word) : ℕ → Word
  | 0 => m.load (ptr)
  | 1 => m.load (ptr + 64#256)
  | 2 => m.load (ptr + 128#256)
  | 3 => m.load (ptr + 192#256)
  | 4 => m.load (ptr + 256#256)
  | 5 => m.load (ptr + 320#256)
  | 6 => m.load (ptr + 384#256)
  | 7 => m.load (ptr + 448#256)
  | 8 => m.load (ptr + 512#256)
  | 9 => m.load (ptr + 576#256)
  | 10 => m.load (ptr + 640#256)
  | 11 => m.load (ptr + 704#256)
  | 12 => m.load (ptr + 768#256)
  | 13 => m.load (ptr + 832#256)
  | 14 => m.load (ptr + 896#256)
  | 15 => m.load (ptr + 960#256)
  | _ => 0

/-- The second words of the sixteen weights laid out for base-field rows. -/
def radHiAt (m : Machine) (ptr : Word) : ℕ → Word
  | 0 => m.load (ptr + 32#256)
  | 1 => m.load (ptr + 64#256 + 32#256)
  | 2 => m.load (ptr + 128#256 + 32#256)
  | 3 => m.load (ptr + 192#256 + 32#256)
  | 4 => m.load (ptr + 256#256 + 32#256)
  | 5 => m.load (ptr + 320#256 + 32#256)
  | 6 => m.load (ptr + 384#256 + 32#256)
  | 7 => m.load (ptr + 448#256 + 32#256)
  | 8 => m.load (ptr + 512#256 + 32#256)
  | 9 => m.load (ptr + 576#256 + 32#256)
  | 10 => m.load (ptr + 640#256 + 32#256)
  | 11 => m.load (ptr + 704#256 + 32#256)
  | 12 => m.load (ptr + 768#256 + 32#256)
  | 13 => m.load (ptr + 832#256 + 32#256)
  | 14 => m.load (ptr + 896#256 + 32#256)
  | 15 => m.load (ptr + 960#256 + 32#256)
  | _ => 0

/-- Sixteen scalars against sixteen words, in the machine's arithmetic. -/
def dot16 (s l : ℕ → Word) : Word :=
  s 0 * l 0 + s 1 * l 1 + s 2 * l 2 + s 3 * l 3 + s 4 * l 4 + s 5 * l 5 + s 6 * l 6 + s 7 * l 7 + s 8 * l 8 + s 9 * l 9 + s 10 * l 10 + s 11 * l 11 + s 12 * l 12 + s 13 * l 13 + s 14 * l 14 + s 15 * l 15

/-- The five coefficients, reduced and put in their places. -/
def baseOut (a b : Word) : Word :=
  ((a &&& 1208925819614629174706175#256) % 2130706433#256) <<< 224 |||
      ((a >>> 80 &&& 1208925819614629174706175#256) % 2130706433#256) <<< 192 |||
    (a >>> 160 % 2130706433#256) <<< 160 |||
  (((b &&& 1208925819614629174706175#256) % 2130706433#256) <<< 128 |||
    (b >>> 80 % 2130706433#256) <<< 96)

set_option maxHeartbeats 4000000 in
/-- `fold16` of a row of base-field elements: the two sums' digits, reduced. -/
theorem fun_fold16_base_spec (henv : env.self.funs = funs) {row len off ptr leaf : Word}
    {Q : List Word → Machine → Prop} (hleaf : leaf ≠ 0)
    (h : off.toNat ≤ len.toNat → 64 ≤ len.toNat - off.toNat →
      Q [baseOut
        (dot16 (scal16 (wordOfBytes (readBytes env.calldata (row + off).toNat 32))
          (wordOfBytes (readBytes env.calldata (row + off + 32#256).toNat 32))) (radLoAt m ptr))
        (dot16 (scal16 (wordOfBytes (readBytes env.calldata (row + off).toNat 32))
          (wordOfBytes (readBytes env.calldata (row + off + 32#256).toNat 32))) (radHiAt m ptr))]
        m) :
    SCall R env fun_fold16 [row, len, off, ptr, leaf] m Q := by
  refine SCall.intro ?_
  simp only [fun_fold16, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  · yul_vars
    rename_i v5 h5 v6 v7a h7a v8 v7 h7 h6 c6 h8 c8
    rw [h8, bool_ne_zero, decide_eq_true_iff] at c8
    exact absurd c8 hleaf
  · yul_vars
    rename_i v5 h5 v6 v7a h7a v8 v7 h7 h6 c6 h8 c8
    refine checked_sub_spec fun hle => ?_
    yul_run using henv
    swap
    · yul_vars
      exact absurd ‹leaf = 0› hleaf
    yul_vars
    rename_i v6' v9 v10 v11 v12 v13 h6' c6' hl h9 h10 h11 h12 tf1 h13 tf2
    rw [h6'] at c6'
    have hneed := bool_eq_zero.mp (decide_eq_true_iff.mp (bool_bool_zero.mp c6'))
    rw [decide_eq_false_iff_not, BitVec.lt_def, h7, show (64#256 &&& 65535#256 : Word).toNat = 64 from rfl,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), Nat.not_lt] at hneed
    refine usr_accumulate_spec fun a1 b1 ha1 hb1 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a2 b2 ha2 hb2 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a3 b3 ha3 hb3 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a4 b4 ha4 hb4 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a5 b5 ha5 hb5 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a6 b6 ha6 hb6 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a7 b7 ha7 hb7 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a8 b8 ha8 hb8 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a9 b9 ha9 hb9 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a10 b10 ha10 hb10 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a11 b11 ha11 hb11 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a12 b12 ha12 hb12 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a13 b13 ha13 hb13 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a14 b14 ha14 hb14 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    refine usr_accumulate_spec fun a15 b15 ha15 hb15 => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
    yul_vars
    rename_i wr hwr
    subst wr a15 b15 a14 b14 a13 b13 a12 b12 a11 b11 a10 b10 a9 b9 a8 b8 a7 b7 a6 b6 a5 b5 a4 b4 a3 b3 a2 b2 a1 b1 v13 v12 v11 v10 v9
    have h' := h hle hneed
    simp only [baseOut, dot16, scal16, radLoAt, radHiAt] at h'
    exact h'
  · yul_vars
    rename_i hz hc _ _ _ _ _ _ _ _
    rw [hz, bool_eq_zero, decide_eq_false_iff_not] at hc
    exact absurd rfl hc
  · yul_vars
    exact absurd ‹leaf = 0› hleaf

/-! ## A row of extension elements against the weights -/

/-- A sum with a product, both by the modulus `2^255 + 2^102 - 1`, as the machine computes
them. -/
def amN (c x y : Word) : Word :=
  if 57896044618658097711785492504343953926634992337890884420641709609943377641471#256 = 0 then 0
  else BitVec.ofNat 256 ((c.toNat +
    (if 57896044618658097711785492504343953926634992337890884420641709609943377641471#256 = 0 then 0 else BitVec.ofNat 256 (x.toNat * y.toNat % (57896044618658097711785492504343953926634992337890884420641709609943377641471#256).toNat)).toNat) % (57896044618658097711785492504343953926634992337890884420641709609943377641471#256).toNat)

/-- `accumulate`, of an extension element: the three sums take the products of its low halves,
of its high halves, and of their sums with the weight's three words. -/
theorem usr_accumulate_695_spec {v w a b c : Word} {Q : List Word → Machine → Prop}
    (h : ∀ a' b' c', a' = amN a (rowLo v) (m.load w) → b' = amN b (rowHi v) (m.load (w + 32#256)) →
      c' = amN c (rowLo v + rowHi v) (m.load (w + 64#256)) → Q [a', b', c'] m) :
    SCall R env usr_accumulate_695 [v, w, a, b, c] m Q := by
  refine SCall.intro ?_
  simp only [usr_accumulate_695, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  rename_i u lo hi a' b' c' hu hlo hhi _ ha _ hb _ hc
  subst u lo hi
  exact h a' b' c' ha hb hc

/-- The first row's element, its coefficients moved to 51 bits each: as `rowU`, with the masks
the compiler left on it. -/
def rowU0 (a : Word) : Word :=
  a >>> 224 &&& 4294967295#256 |||
    (a >>> 141 &&& 41538374868278621028243970633760767#256 &&& 9671406554665233583964160#256 |||
      (a >>> 58 &&& 401734511064747568885490523085290650630550748445423330918400#256 &&&
          21778071477869459260743057269646352711680#256 |||
        (a <<< 25 &&& 115792089237316195423570985008687907853267326209648994207711776393792568950784#256 &&&
            49039857296290461925819425820343606120203690818813296640#256 |||
          a <<< 108 &&& 115792089237316169712562276864843499181876507207038923684209683483227764817920#256 &&&
            110427941522938011890812249387761013761759141914370936982075702215966720#256)))

def rowLo0 (a : Word) : Word := rowU0 a &&& 1684970955688207591599700103426228201667193062345075404698130907135#256

def rowHi0 (a : Word) : Word := rowU0 a >>> 16 &&& 1684970955688207591599700103426228201667193062345075404698130907135#256

/-- The low halves of the sixteen elements of a row in the call's data. -/
def xLo (cd : Array UInt8) (src : Word) : ℕ → Word
  | 0 => rowLo0 (wordOfBytes (readBytes cd src.toNat 32))
  | 1 => rowLo (wordOfBytes (readBytes cd (src + 20#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 2 => rowLo (wordOfBytes (readBytes cd (src + 40#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 3 => rowLo (wordOfBytes (readBytes cd (src + 60#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 4 => rowLo (wordOfBytes (readBytes cd (src + 80#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 5 => rowLo (wordOfBytes (readBytes cd (src + 100#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 6 => rowLo (wordOfBytes (readBytes cd (src + 120#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 7 => rowLo (wordOfBytes (readBytes cd (src + 140#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 8 => rowLo (wordOfBytes (readBytes cd (src + 160#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 9 => rowLo (wordOfBytes (readBytes cd (src + 180#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 10 => rowLo (wordOfBytes (readBytes cd (src + 200#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 11 => rowLo (wordOfBytes (readBytes cd (src + 220#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 12 => rowLo (wordOfBytes (readBytes cd (src + 240#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 13 => rowLo (wordOfBytes (readBytes cd (src + 260#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 14 => rowLo (wordOfBytes (readBytes cd (src + 280#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 15 => rowLo (wordOfBytes (readBytes cd (src + 300#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | _ => 0

/-- The high halves of the sixteen elements of a row in the call's data. -/
def xHi (cd : Array UInt8) (src : Word) : ℕ → Word
  | 0 => rowHi0 (wordOfBytes (readBytes cd src.toNat 32))
  | 1 => rowHi (wordOfBytes (readBytes cd (src + 20#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 2 => rowHi (wordOfBytes (readBytes cd (src + 40#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 3 => rowHi (wordOfBytes (readBytes cd (src + 60#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 4 => rowHi (wordOfBytes (readBytes cd (src + 80#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 5 => rowHi (wordOfBytes (readBytes cd (src + 100#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 6 => rowHi (wordOfBytes (readBytes cd (src + 120#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 7 => rowHi (wordOfBytes (readBytes cd (src + 140#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 8 => rowHi (wordOfBytes (readBytes cd (src + 160#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 9 => rowHi (wordOfBytes (readBytes cd (src + 180#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 10 => rowHi (wordOfBytes (readBytes cd (src + 200#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 11 => rowHi (wordOfBytes (readBytes cd (src + 220#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 12 => rowHi (wordOfBytes (readBytes cd (src + 240#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 13 => rowHi (wordOfBytes (readBytes cd (src + 260#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 14 => rowHi (wordOfBytes (readBytes cd (src + 280#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | 15 => rowHi (wordOfBytes (readBytes cd (src + 300#256).toNat 32) &&&
      115792089237316195423570985008687907853269984665561335876943319670319585689600#256)
  | _ => 0

/-- The first words of the sixteen weights laid out for extension rows. -/
def wLoAt (m : Machine) (ptr : Word) : ℕ → Word
  | 0 => m.load (ptr)
  | 1 => m.load (ptr + 96#256)
  | 2 => m.load (ptr + 192#256)
  | 3 => m.load (ptr + 288#256)
  | 4 => m.load (ptr + 384#256)
  | 5 => m.load (ptr + 480#256)
  | 6 => m.load (ptr + 576#256)
  | 7 => m.load (ptr + 672#256)
  | 8 => m.load (ptr + 768#256)
  | 9 => m.load (ptr + 864#256)
  | 10 => m.load (ptr + 960#256)
  | 11 => m.load (ptr + 1056#256)
  | 12 => m.load (ptr + 1152#256)
  | 13 => m.load (ptr + 1248#256)
  | 14 => m.load (ptr + 1344#256)
  | 15 => m.load (ptr + 1440#256)
  | _ => 0

/-- Their second words. -/
def wHiAt (m : Machine) (ptr : Word) : ℕ → Word
  | 0 => m.load (ptr + 32#256)
  | 1 => m.load (ptr + 96#256 + 32#256)
  | 2 => m.load (ptr + 192#256 + 32#256)
  | 3 => m.load (ptr + 288#256 + 32#256)
  | 4 => m.load (ptr + 384#256 + 32#256)
  | 5 => m.load (ptr + 480#256 + 32#256)
  | 6 => m.load (ptr + 576#256 + 32#256)
  | 7 => m.load (ptr + 672#256 + 32#256)
  | 8 => m.load (ptr + 768#256 + 32#256)
  | 9 => m.load (ptr + 864#256 + 32#256)
  | 10 => m.load (ptr + 960#256 + 32#256)
  | 11 => m.load (ptr + 1056#256 + 32#256)
  | 12 => m.load (ptr + 1152#256 + 32#256)
  | 13 => m.load (ptr + 1248#256 + 32#256)
  | 14 => m.load (ptr + 1344#256 + 32#256)
  | 15 => m.load (ptr + 1440#256 + 32#256)
  | _ => 0

/-- Their third words. -/
def wMixAt (m : Machine) (ptr : Word) : ℕ → Word
  | 0 => m.load (ptr + 64#256)
  | 1 => m.load (ptr + 96#256 + 64#256)
  | 2 => m.load (ptr + 192#256 + 64#256)
  | 3 => m.load (ptr + 288#256 + 64#256)
  | 4 => m.load (ptr + 384#256 + 64#256)
  | 5 => m.load (ptr + 480#256 + 64#256)
  | 6 => m.load (ptr + 576#256 + 64#256)
  | 7 => m.load (ptr + 672#256 + 64#256)
  | 8 => m.load (ptr + 768#256 + 64#256)
  | 9 => m.load (ptr + 864#256 + 64#256)
  | 10 => m.load (ptr + 960#256 + 64#256)
  | 11 => m.load (ptr + 1056#256 + 64#256)
  | 12 => m.load (ptr + 1152#256 + 64#256)
  | 13 => m.load (ptr + 1248#256 + 64#256)
  | 14 => m.load (ptr + 1344#256 + 64#256)
  | 15 => m.load (ptr + 1440#256 + 64#256)
  | _ => 0

/-- The running sum of products by the modulus. -/
def accN (x y : ℕ → Word) : ℕ → Word
  | 0 => 0#256
  | k + 1 => amN (accN x y k) (x k) (y k)

/-- The constant that keeps the digits from going below zero, added by the modulus. -/
def addB (a : Word) : Word :=
  if 57896044618658097711785492504343953926634992337890884420641709609943377641471#256 = 0 then 0
  else BitVec.ofNat 256 ((a.toNat + (113078212145816647310144923141015196444472885694415998171182047553749254144#256).toNat) % (57896044618658097711785492504343953926634992337890884420641709609943377641471#256).toNat)

/-- The five coefficients, from the digits of the three sums, reduced and put in their places. -/
def extOut (l h s : Word) : Word :=
  (((l &&& 2251799813685247#256) + (s <<< 16 &&& 147573952589676347392#256) + (h <<< 32 &&& 9671406556917029102682112#256) -
      ((l &&& 2251799813685247#256) + (h &&& 2251799813685247#256)) <<< 16 + 39304577376579862301281091584#256) % 2130706433#256) <<< 224 |||
  ((((l >>> 51 &&& 2251799813685247#256) + (s >>> 35 &&& 147573952589676347392#256) + (h >>> 19 &&& 9671406556917029102682112#256) -
      ((l >>> 51 &&& 2251799813685247#256) + (h >>> 51 &&& 2251799813685247#256)) <<< 16 + 39304577376579862301281091584#256) % 2130706433#256) <<< 192 |||
  ((((l >>> 102 &&& 2251799813685247#256) + (s >>> 86 &&& 147573952589676347392#256) + (h >>> 70 &&& 9671406556917029102682112#256) -
      ((l >>> 102 &&& 2251799813685247#256) + (h >>> 102 &&& 2251799813685247#256)) <<< 16 + 39304577376579862301281091584#256) % 2130706433#256) <<< 160 |||
  ((((l >>> 153 &&& 2251799813685247#256) + (s >>> 137 &&& 147573952589676347392#256) + (h >>> 121 &&& 9671406556917029102682112#256) -
      ((l >>> 153 &&& 2251799813685247#256) + (h >>> 153 &&& 2251799813685247#256)) <<< 16 + 39304577376579862301281091584#256) % 2130706433#256) <<< 128 |||
  (((l >>> 204 &&& 2251799813685247#256) + (s >>> 188 &&& 147573952589676347392#256) + (h >>> 172 &&& 9671406556917029102682112#256) -
      ((l >>> 204 &&& 2251799813685247#256) + (h >>> 204 &&& 2251799813685247#256)) <<< 16 + 39304577376579862301281091584#256) % 2130706433#256) <<< 96)))

set_option maxHeartbeats 8000000 in
/-- `fold16` of a row of extension elements: the three sums' digits, combined and reduced. -/
theorem fun_fold16_ext_spec (henv : env.self.funs = funs) {row len off ptr : Word}
    {Q : List Word → Machine → Prop}
    (h : off.toNat ≤ len.toNat → 320 ≤ len.toNat - off.toNat →
      Q [extOut (addB (accN (xLo env.calldata (row + off)) (wLoAt m ptr) 16))
        (addB (accN (xHi env.calldata (row + off)) (wHiAt m ptr) 16))
        (addB (accN (fun k => xLo env.calldata (row + off) k + xHi env.calldata (row + off) k)
          (wMixAt m ptr) 16))] m) :
    SCall R env fun_fold16 [row, len, off, ptr, 0#256] m Q := by
  refine SCall.intro ?_
  simp only [fun_fold16, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run using henv
  · yul_vars
    rename_i v5 h5 v6 v7a h7a v8 v7 h7 h6 k6 h8 k8
    refine checked_sub_spec fun hle => ?_
    yul_run using henv
    · yul_vars
      exact absurd rfl ‹(0#256 : Word) ≠ 0›
    · yul_vars
      rename_i v6' v44 v45 z46 hz46 z47 hz47 z48 hz48 v49 v50 v51 a0 b0 c0 h6' c6' hl h44 h45 h49
        h50 h51 tf1 ha0 tf2 hb0 tf3 hc0
      refine usr_accumulate_695_spec fun a1 b1 c1 ha1 hb1 hc1 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a2 b2 c2 ha2 hb2 hc2 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a3 b3 c3 ha3 hb3 hc3 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a4 b4 c4 ha4 hb4 hc4 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a5 b5 c5 ha5 hb5 hc5 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a6 b6 c6 ha6 hb6 hc6 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a7 b7 c7 ha7 hb7 hc7 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a8 b8 c8 ha8 hb8 hc8 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a9 b9 c9 ha9 hb9 hc9 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a10 b10 c10 ha10 hb10 hc10 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a11 b11 c11 ha11 hb11 hc11 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a12 b12 c12 ha12 hb12 hc12 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a13 b13 c13 ha13 hb13 hc13 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a14 b14 c14 ha14 hb14 hc14 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      refine usr_accumulate_695_spec fun a15 b15 c15 ha15 hb15 hc15 => ?_
      intro l' hl'
      simp only [setList, Option.some.injEq] at hl'
      subst hl'
      yul_run using henv
      yul_vars
      rename_i v97 v98 v99 d0 d1 d2 d3 d4 wr h97 h98 h99 hd0 hd1 hd2 hd3 hd4 hwr
      rw [h6'] at c6'
      have hneed := bool_eq_zero.mp (decide_eq_true_iff.mp (bool_bool_zero.mp c6'))
      rw [decide_eq_false_iff_not, BitVec.lt_def, h7,
        show (320#256 &&& 65535#256 : Word).toNat = 320 from rfl,
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), Nat.not_lt] at hneed
      have e97 : v97 = addB (accN (xLo env.calldata (row + off)) (wLoAt m ptr) 16) := by
        simp only [accN, xLo, wLoAt]
        rw [h97, ha15, ha14, ha13, ha12, ha11, ha10, ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1, ha0, h50, h49, h45, h44]
        rfl
      have e98 : v98 = addB (accN (xHi env.calldata (row + off)) (wHiAt m ptr) 16) := by
        simp only [accN, xHi, wHiAt]
        rw [h98, hb15, hb14, hb13, hb12, hb11, hb10, hb9, hb8, hb7, hb6, hb5, hb4, hb3, hb2, hb1, hb0, h51, h49, h45, h44]
        rfl
      have e99 : v99 = addB (accN (fun k => xLo env.calldata (row + off) k +
          xHi env.calldata (row + off) k) (wMixAt m ptr) 16) := by
        simp only [accN, xLo, xHi, wMixAt]
        rw [h99, hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hc0, h50, h51, h49, h45, h44]
        rfl
      have h' := h hle hneed
      rw [← e97, ← e98, ← e99] at h'
      subst wr d0 d1 d2 d3 d4
      exact h'
  · yul_vars
    rename_i hz hc
    rw [hz, bool_eq_zero, decide_eq_false_iff_not] at hc
    exact absurd rfl hc
  · yul_vars
    exact absurd rfl ‹(0#256 : Word) ≠ 0›
  · yul_vars
    rename_i hz hc _ _ _ _ _ _ _ _ _ _ _ _
    rw [hz, bool_eq_zero, decide_eq_false_iff_not] at hc
    exact absurd rfl hc

/-! ## What the base-field row's words mean -/

/-- A field of a number, by a mask of ones at its place. -/
theorem and_field (x k w : ℕ) : x &&& ((2 ^ w - 1) * 2 ^ k) = x / 2 ^ k % 2 ^ w * 2 ^ k := by
  rw [and_split k, Nat.mul_mod_left, Nat.and_zero, Nat.mul_div_cancel _ (Nat.two_pow_pos k),
    Nat.and_two_pow_sub_one_eq_mod, Nat.zero_add, Nat.mul_comm]

theorem or_add (a b k : ℕ) (ha : a < 2 ^ k) : a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.lor_comm, Nat.mul_comm, or_disj k b a ha, Nat.add_comm]

theorem radLo_toNat {a : Word} {c0 c1 c2 c3 c4 : ℕ} (ha : a.toNat = lanes5 c0 c1 c2 c3 c4)
    (h0 : c0 < 2 ^ 32) (h1 : c1 < 2 ^ 32) (h2 : c2 < 2 ^ 32) (h3 : c3 < 2 ^ 32)
    (h4 : c4 < 2 ^ 32) : (radLo a).toNat = c0 + c1 * 2 ^ 80 + c2 * 2 ^ 160 := by
  have e1 : (5192296857325901808915867154513920#256 : Word).toNat = (2 ^ 32 - 1) * 2 ^ 80 := by
    decide
  have e2 : (6277101733925179126504886505003981583386072424808101969920#256 : Word).toNat =
      (2 ^ 32 - 1) * 2 ^ 160 := by decide
  have d0 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 224 = c0 := by unfold lanes5; omega
  have d1 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 112 / 2 ^ 80 % 2 ^ 32 = c1 := by unfold lanes5; omega
  have d2 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 160 % 2 ^ 32 = c2 := by unfold lanes5; omega
  unfold radLo
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, ha, e1, e2, and_field, and_field, d0, d1, d2,
    or_add _ _ 80 (by omega), or_add _ _ 160 (by omega)]

theorem radHi_toNat {a : Word} {c0 c1 c2 c3 c4 : ℕ} (ha : a.toNat = lanes5 c0 c1 c2 c3 c4)
    (h3 : c3 < 2 ^ 32) (h4 : c4 < 2 ^ 32) : (radHi a).toNat = c3 + c4 * 2 ^ 80 := by
  have e1 : (5192296857325901808915867154513920#256 : Word).toNat = (2 ^ 32 - 1) * 2 ^ 80 := by
    decide
  have d3 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 128 % 2 ^ 32 = c3 := by unfold lanes5; omega
  have d4 : lanes5 c0 c1 c2 c3 c4 / 2 ^ 16 / 2 ^ 80 % 2 ^ 32 = c4 := by unfold lanes5; omega
  unfold radHi
  rw [BitVec.toNat_or, toNat_and32, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ha, e1,
    and_field, d3, d4, or_add _ _ 80 (by omega)]

theorem dot16_eq (s l : ℕ → Word) :
    dot16 s l = BitVec.ofNat 256 (∑ j ∈ Finset.range 16, (s j).toNat * (l j).toNat) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, BitVec.ofNat_add,
    BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, dot16]

theorem sum3 (s a b c : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, s j * (a j + b j * 2 ^ 80 + c j * 2 ^ 160) =
      ∑ j ∈ Finset.range n, s j * a j + (∑ j ∈ Finset.range n, s j * b j) * 2 ^ 80 +
        (∑ j ∈ Finset.range n, s j * c j) * 2 ^ 160 := by
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum2 (s a b : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, s j * (a j + b j * 2 ^ 80) =
      ∑ j ∈ Finset.range n, s j * a j + (∑ j ∈ Finset.range n, s j * b j) * 2 ^ 80 := by
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Sixteen products of numbers of 32 bits do not fill 80 bits. -/
theorem sum_lt80 {s c : ℕ → ℕ} (hs : ∀ j, j < 16 → s j < 2 ^ 32)
    (hc : ∀ j, j < 16 → c j < 2 ^ 32) : ∑ j ∈ Finset.range 16, s j * c j < 2 ^ 80 := by
  have h : ∑ j ∈ Finset.range 16, s j * c j ≤ ∑ _j ∈ Finset.range 16, 2 ^ 64 :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.mp hj
      calc s j * c j ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul (hs j hj).le (hc j hj).le
        _ = 2 ^ 64 := by norm_num
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  omega

theorem toNat_and80 (x : Word) : (x &&& 1208925819614629174706175#256).toNat = x.toNat % 2 ^ 80 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 80

theorem or_regroup (a b c d e : Word) : a ||| b ||| c ||| (d ||| e) = a ||| b ||| (c ||| d) ||| e := by
  simp only [BitVec.or_assoc]

theorem baseOut_toNat {a b : Word} {A0 A1 A2 B0 B1 : ℕ}
    (ha : a.toNat = A0 + A1 * 2 ^ 80 + A2 * 2 ^ 160) (hb : b.toNat = B0 + B1 * 2 ^ 80)
    (h0 : A0 < 2 ^ 80) (h1 : A1 < 2 ^ 80) (h3 : B0 < 2 ^ 80) :
    (baseOut a b).toNat = lanes5 (A0 % 2130706433) (A1 % 2130706433) (A2 % 2130706433)
      (B0 % 2130706433) (B1 % 2130706433) := by
  unfold baseOut
  rw [or_regroup]
  refine assemble ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [toNat_modP, toNat_and80, ha]; congr 1; omega
  · rw [toNat_modP, toNat_and80, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]
    congr 1; omega
  · rw [toNat_modP, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]; congr 1; omega
  · rw [toNat_modP, toNat_and80, hb]; congr 1; omega
  · rw [toNat_modP, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hb]; congr 1; omega

theorem sum_c0 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c0 = ∑ j ∈ Finset.range n, (f j).c0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

theorem sum_c1 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c1 = ∑ j ∈ Finset.range n, (f j).c1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

theorem sum_c2 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c2 = ∑ j ∈ Finset.range n, (f j).c2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

theorem sum_c3 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c3 = ∑ j ∈ Finset.range n, (f j).c3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

theorem sum_c4 (f : ℕ → EF) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j).c4 = ∑ j ∈ Finset.range n, (f j).c4 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

/-- The base-field row's word is the row's inner product with the weights. -/
theorem baseOut_packed {s lo hi : ℕ → Word} {w : ℕ → EF}
    (hs : ∀ j, j < 16 → (s j).toNat < 2 ^ 32)
    (hlo : ∀ j, j < 16 → lo j = radLo (packed (w j)))
    (hhi : ∀ j, j < 16 → hi j = radHi (packed (w j))) :
    baseOut (dot16 s lo) (dot16 s hi) =
      packed (∑ j ∈ Finset.range 16, EF.ofBase (((s j).toNat : ℕ) : F) * w j) := by
  have hA : (dot16 s lo).toNat = ∑ j ∈ Finset.range 16, (s j).toNat * (w j).c0.val +
      (∑ j ∈ Finset.range 16, (s j).toNat * (w j).c1.val) * 2 ^ 80 +
      (∑ j ∈ Finset.range 16, (s j).toNat * (w j).c2.val) * 2 ^ 160 := by
    rw [dot16_eq, BitVec.toNat_ofNat, Finset.sum_congr rfl (fun j hj => by
      rw [hlo j (Finset.mem_range.mp hj), radLo_toNat (packed_lanes _) (lt32 _) (lt32 _)
        (lt32 _) (lt32 _) (lt32 _)]), sum3]
    have b0 := sum_lt80 hs (fun j _ => lt32 (w j).c0)
    have b1 := sum_lt80 hs (fun j _ => lt32 (w j).c1)
    have b2 := sum_lt80 hs (fun j _ => lt32 (w j).c2)
    exact Nat.mod_eq_of_lt (by omega)
  have hB : (dot16 s hi).toNat = ∑ j ∈ Finset.range 16, (s j).toNat * (w j).c3.val +
      (∑ j ∈ Finset.range 16, (s j).toNat * (w j).c4.val) * 2 ^ 80 := by
    rw [dot16_eq, BitVec.toNat_ofNat, Finset.sum_congr rfl (fun j hj => by
      rw [hhi j (Finset.mem_range.mp hj), radHi_toNat (packed_lanes _) (lt32 _) (lt32 _)]), sum2]
    have b3 := sum_lt80 hs (fun j _ => lt32 (w j).c3)
    have b4 := sum_lt80 hs (fun j _ => lt32 (w j).c4)
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [packed_lanes, baseOut_toNat hA hB (sum_lt80 hs (fun j _ => lt32 (w j).c0))
    (sum_lt80 hs (fun j _ => lt32 (w j).c1)) (sum_lt80 hs (fun j _ => lt32 (w j).c3))]
  refine lanes5_congr (val_of_cast ?_) (val_of_cast ?_) (val_of_cast ?_) (val_of_cast ?_)
    (val_of_cast ?_)
  · rw [sum_c0, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c1, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c2, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c3, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]
  · rw [sum_c4, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, cast_val, ofBase_mul]

end ZkEvm
