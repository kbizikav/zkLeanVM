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
(`fun_fold16_ext_spec`). With `X = 2^51` the modulus is `X^5 + X^2 - 1`, so a product by it is the
extension's product on digits of 51 bits (`quin_ev`), as long as the digits do not carry: a
constant added to the sums keeps them above zero (`acc_digits`), and it cancels modulo the prime
when the three sums are put together (`coef_final`). So this word too is the row's inner product
with the weights (`extOut_packed`, `fold16_ext_packed`): of the elements whose coefficients the
row's bytes hold, each taken modulo the prime.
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

/-! ## What the extension row's words mean -/

/-- Five digits of 51 bits. -/
def row51 (a0 a1 a2 a3 a4 : ℕ) : ℕ :=
  a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204

theorem or_add' (a b k : ℕ) (ha : a < 2 ^ k) (hb : 2 ^ k ∣ b) : a ||| b = a + b := by
  obtain ⟨c, rfl⟩ := hb
  rw [Nat.mul_comm]
  exact or_add a c k ha

theorem or4 {a b c d e : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hd : d < 2 ^ 32) :
    a ||| (b * 2 ^ 51 ||| (c * 2 ^ 102 ||| (d * 2 ^ 153 ||| e * 2 ^ 204))) = row51 a b c d e := by
  rw [or_add' (d * 2 ^ 153) (e * 2 ^ 204) 204 (by omega) (by omega),
    or_add' (c * 2 ^ 102) _ 153 (by omega) (by omega),
    or_add' (b * 2 ^ 51) _ 102 (by omega) (by omega), or_add' a _ 51 (by omega) (by omega)]
  unfold row51
  omega

/-- A word's coefficients moved from 32 bits each at its top to 51 bits each. -/
theorem rowU_toNat (v : Word) : (rowU v).toNat =
    row51 (v.toNat / 2 ^ 224) (v.toNat / 2 ^ 192 % 2 ^ 32) (v.toNat / 2 ^ 160 % 2 ^ 32)
      (v.toNat / 2 ^ 128 % 2 ^ 32) (v.toNat / 2 ^ 96 % 2 ^ 32) := by
  have hv := v.isLt
  have e1 : (9671406554665233583964160#256 : Word).toNat = (2 ^ 32 - 1) * 2 ^ 51 := by decide
  have e2 : (21778071477869459260743057269646352711680#256 : Word).toNat =
      (2 ^ 32 - 1) * 2 ^ 102 := by decide
  have e3 : (49039857296290461925819425820343606120203690818813296640#256 : Word).toNat =
      (2 ^ 32 - 1) * 2 ^ 153 := by decide
  have e4 : (110427941522938011890812249387761013761759141914370936982075702215966720#256 :
      Word).toNat = (2 ^ 32 - 1) * 2 ^ 204 := by decide
  have d1 : v.toNat / 2 ^ 141 / 2 ^ 51 % 2 ^ 32 = v.toNat / 2 ^ 192 % 2 ^ 32 := by omega
  have d2 : v.toNat / 2 ^ 58 / 2 ^ 102 % 2 ^ 32 = v.toNat / 2 ^ 160 % 2 ^ 32 := by omega
  have d3 : v.toNat * 2 ^ 25 % 2 ^ 256 / 2 ^ 153 % 2 ^ 32 = v.toNat / 2 ^ 128 % 2 ^ 32 := by
    omega
  have d4 : v.toNat * 2 ^ 108 % 2 ^ 256 / 2 ^ 204 % 2 ^ 32 = v.toNat / 2 ^ 96 % 2 ^ 32 := by
    rw [show (2 : ℕ) ^ 256 = 2 ^ 148 * 2 ^ 108 from by norm_num, Nat.mul_mod_mul_right,
      show (2 : ℕ) ^ 204 = 2 ^ 108 * 2 ^ 96 from by norm_num, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by norm_num)]
    omega
  unfold rowU
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_and,
    BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and, e1, e2, e3, e4, and_field,
    and_field, and_field, and_field, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, d1, d2, d3, d4]
  exact or4 (by omega) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num))

theorem row51_nest (a b c d e : ℕ) :
    row51 a b c d e = a + 2 ^ 51 * (b + 2 ^ 51 * (c + 2 ^ 51 * (d + 2 ^ 51 * e))) := by
  unfold row51; ring

theorem mask_nest : 1684970955688207591599700103426228201667193062345075404698130907135 =
    65535 + 2 ^ 51 * (65535 + 2 ^ 51 * (65535 + 2 ^ 51 * (65535 + 2 ^ 51 * 65535))) := by
  norm_num

/-- The low sixteen bits of a digit of 51, and the rest. -/
theorem and51 (a r m : ℕ) (ha : a < 2 ^ 51) :
    (a + 2 ^ 51 * r) &&& (65535 + 2 ^ 51 * m) = a % 2 ^ 16 + 2 ^ 51 * (r &&& m) := by
  rw [and_split 51, show (a + 2 ^ 51 * r) % 2 ^ 51 = a from by omega,
    show (65535 + 2 ^ 51 * m) % 2 ^ 51 = 65535 from by omega,
    show (a + 2 ^ 51 * r) / 2 ^ 51 = r from by omega,
    show (65535 + 2 ^ 51 * m) / 2 ^ 51 = m from by omega,
    show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The same of a digit's high half. -/
theorem and51' (a r m : ℕ) (ha : a < 2 ^ 32) :
    (a + 2 ^ 51 * r) / 2 ^ 16 &&& (65535 + 2 ^ 51 * m) = a / 2 ^ 16 + 2 ^ 51 * (r / 2 ^ 16 &&& m) := by
  rw [and_split 51, show (65535 + 2 ^ 51 * m) % 2 ^ 51 = 65535 from by omega,
    show (65535 + 2 ^ 51 * m) / 2 ^ 51 = m from by omega,
    show (a + 2 ^ 51 * r) / 2 ^ 16 / 2 ^ 51 = r / 2 ^ 16 from by omega,
    show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (a + 2 ^ 51 * r) / 2 ^ 16 % 2 ^ 51 % 2 ^ 16 = a / 2 ^ 16 from by omega]

theorem mask51_lo {a b c d e : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hd : d < 2 ^ 32) :
    row51 a b c d e &&& 1684970955688207591599700103426228201667193062345075404698130907135 =
      row51 (a % 2 ^ 16) (b % 2 ^ 16) (c % 2 ^ 16) (d % 2 ^ 16) (e % 2 ^ 16) := by
  rw [row51_nest, row51_nest, mask_nest, and51 _ _ _ (by omega), and51 _ _ _ (by omega),
    and51 _ _ _ (by omega), and51 _ _ _ (by omega), show (65535 : ℕ) = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem mask51_hi {a b c d e : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hd : d < 2 ^ 32) (he : e < 2 ^ 32) :
    row51 a b c d e / 2 ^ 16 &&&
        1684970955688207591599700103426228201667193062345075404698130907135 =
      row51 (a / 2 ^ 16) (b / 2 ^ 16) (c / 2 ^ 16) (d / 2 ^ 16) (e / 2 ^ 16) := by
  rw [row51_nest, row51_nest, mask_nest, and51' _ _ _ ha, and51' _ _ _ hb, and51' _ _ _ hc,
    and51' _ _ _ hd, show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega)]

/-- A word's `i`-th coefficient: 32 bits, from its top. -/
def ln (v : Word) (i : ℕ) : ℕ := v.toNat / 2 ^ (224 - 32 * i) % 2 ^ 32

theorem ln_lt (v : Word) (i : ℕ) : ln v i < 2 ^ 32 := Nat.mod_lt _ (by norm_num)

theorem rowU_ln (v : Word) :
    (rowU v).toNat = row51 (ln v 0) (ln v 1) (ln v 2) (ln v 3) (ln v 4) := by
  have hv := v.isLt
  rw [rowU_toNat, ← Nat.mod_eq_of_lt (show v.toNat / 2 ^ 224 < 2 ^ 32 by omega)]
  rfl

/-- The low halves of a word's coefficients, 51 bits apart. -/
theorem rowLo_toNat (v : Word) : (rowLo v).toNat =
    row51 (ln v 0 % 2 ^ 16) (ln v 1 % 2 ^ 16) (ln v 2 % 2 ^ 16) (ln v 3 % 2 ^ 16)
      (ln v 4 % 2 ^ 16) := by
  unfold rowLo
  rw [BitVec.toNat_and, rowU_ln]
  exact mask51_lo (ln_lt v 0) (ln_lt v 1) (ln_lt v 2) (ln_lt v 3)

/-- The high halves of a word's coefficients, 51 bits apart. -/
theorem rowHi_toNat (v : Word) : (rowHi v).toNat =
    row51 (ln v 0 / 2 ^ 16) (ln v 1 / 2 ^ 16) (ln v 2 / 2 ^ 16) (ln v 3 / 2 ^ 16)
      (ln v 4 / 2 ^ 16) := by
  unfold rowHi
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rowU_ln]
  exact mask51_hi (ln_lt v 0) (ln_lt v 1) (ln_lt v 2) (ln_lt v 3) (ln_lt v 4)

/-! ### The sums by the modulus -/

/-- The modulus `2^255 + 2^102 - 1`: with `X = 2^51`, it is `X^5 + X^2 - 1`. -/
abbrev NN : ℕ := 57896044618658097711785492504343953926634992337890884420641709609943377641471

theorem amN_toNat (c x y : Word) :
    (amN c x y).toNat = (c.toNat + x.toNat * y.toNat % NN) % NN := by
  show (BitVec.ofNat 256 ((c.toNat + (BitVec.ofNat 256 (x.toNat * y.toNat % NN)).toNat) % NN)).toNat
    = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt (x.toNat * y.toNat) (by norm_num : 0 < NN))
      (by norm_num)),
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num : 0 < NN)) (by norm_num))]

theorem accN_toNat (x y : ℕ → Word) (n : ℕ) :
    (accN x y n).toNat = (∑ j ∈ Finset.range n, (x j).toNat * (y j).toNat) % NN := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (amN (accN x y n) (x n) (y n)).toNat = _
    rw [amN_toNat, ih, Finset.sum_range_succ, Nat.add_mod _ ((x n).toNat * (y n).toNat) NN]

theorem addB_toNat (a : Word) : (addB a).toNat = (a.toNat + 113078212145816647310144923141015196444472885694415998171182047553749254144) % NN := by
  show (BitVec.ofNat 256 ((a.toNat + 113078212145816647310144923141015196444472885694415998171182047553749254144) % NN)).toNat = _
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num : 0 < NN)) (by norm_num))]

/-! ### The product of two elements, by coefficients -/

section quintic
variable {A : Type} [CommRing A]

/-- The product of two polynomials of degree four modulo `X^5 + X^2 - 1`, by coefficients. -/
def quin (x y : ℕ → A) : ℕ → A
  | 0 => x 0 * y 0 + (x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1) - x 4 * y 4
  | 1 => x 0 * y 1 + x 1 * y 0 + (x 2 * y 4 + x 3 * y 3 + x 4 * y 2)
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0 - (x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1) +
      (x 3 * y 4 + x 4 * y 3) + x 4 * y 4
  | 3 => x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 - (x 2 * y 4 + x 3 * y 3 + x 4 * y 2) +
      x 4 * y 4
  | 4 => x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0 - (x 3 * y 4 + x 4 * y 3)
  | _ => 0

/-- A polynomial of degree four at a point. -/
def ev (X : A) (x : ℕ → A) : A := x 0 + x 1 * X + x 2 * X ^ 2 + x 3 * X ^ 3 + x 4 * X ^ 4

/-- What the product leaves over `X^5 + X^2 - 1`. -/
def quo (X : A) (x y : ℕ → A) : A :=
  (x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1) + (x 2 * y 4 + x 3 * y 3 + x 4 * y 2) * X +
    (x 3 * y 4 + x 4 * y 3) * X ^ 2 + x 4 * y 4 * (X ^ 3 - 1)

theorem quin_ev (X : A) (x y : ℕ → A) :
    ev X x * ev X y = ev X (quin x y) + quo X x y * (X ^ 5 + X ^ 2 - 1) := by
  simp only [ev, quin, quo]; ring

/-- The product from the products of the low halves, of the high halves, and of their sums. -/
theorem quin_split (c : A) (xl xh yl yh : ℕ → A) (k : ℕ) :
    quin (fun i => xl i + c * xh i) (fun i => yl i + c * yh i) k =
      quin xl yl k + c * (quin (fun i => xl i + xh i) (fun i => yl i + yh i) k - quin xl yl k -
        quin xh yh k) + c ^ 2 * quin xh yh k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp only [quin]; ring
  | k + 5 => simp only [quin]; ring

end quintic

theorem quin_cast (x y : ℕ → ℤ) (k : ℕ) :
    ((quin x y k : ℤ) : F) = quin (fun i => (x i : F)) (fun i => (y i : F)) k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp only [quin]; push_cast; ring
  | k + 5 => simp only [quin]; push_cast

/-- Digits of seventeen bits: a coefficient of the product is within `2^38`. -/
theorem quin_bd {x y : ℕ → ℤ} (hx : ∀ i, i < 5 → 0 ≤ x i ∧ x i < 2 ^ 17)
    (hy : ∀ i, i < 5 → 0 ≤ y i ∧ y i < 2 ^ 17) (k : ℕ) :
    -(2 ^ 38) ≤ quin x y k ∧ quin x y k ≤ 2 ^ 38 := by
  have p : ∀ i j, i < 5 → j < 5 → 0 ≤ x i * y j ∧ x i * y j ≤ 2 ^ 34 := fun i j hi hj =>
    ⟨mul_nonneg (hx i hi).1 (hy j hj).1,
      (mul_le_mul (hx i hi).2.le (hy j hj).2.le (hy j hj).1 (by norm_num)).trans (by norm_num)⟩
  have h00 := p 0 0 (by norm_num) (by norm_num)
  have h01 := p 0 1 (by norm_num) (by norm_num)
  have h02 := p 0 2 (by norm_num) (by norm_num)
  have h03 := p 0 3 (by norm_num) (by norm_num)
  have h04 := p 0 4 (by norm_num) (by norm_num)
  have h10 := p 1 0 (by norm_num) (by norm_num)
  have h11 := p 1 1 (by norm_num) (by norm_num)
  have h12 := p 1 2 (by norm_num) (by norm_num)
  have h13 := p 1 3 (by norm_num) (by norm_num)
  have h14 := p 1 4 (by norm_num) (by norm_num)
  have h20 := p 2 0 (by norm_num) (by norm_num)
  have h21 := p 2 1 (by norm_num) (by norm_num)
  have h22 := p 2 2 (by norm_num) (by norm_num)
  have h23 := p 2 3 (by norm_num) (by norm_num)
  have h24 := p 2 4 (by norm_num) (by norm_num)
  have h30 := p 3 0 (by norm_num) (by norm_num)
  have h31 := p 3 1 (by norm_num) (by norm_num)
  have h32 := p 3 2 (by norm_num) (by norm_num)
  have h33 := p 3 3 (by norm_num) (by norm_num)
  have h34 := p 3 4 (by norm_num) (by norm_num)
  have h40 := p 4 0 (by norm_num) (by norm_num)
  have h41 := p 4 1 (by norm_num) (by norm_num)
  have h42 := p 4 2 (by norm_num) (by norm_num)
  have h43 := p 4 3 (by norm_num) (by norm_num)
  have h44 := p 4 4 (by norm_num) (by norm_num)
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp only [quin]; constructor <;> omega
  | k + 5 => simp only [quin]; constructor <;> norm_num

/-! ### The digits of a sum of sixteen products -/

/-- Five digits of 51 bits, by a function of the place. -/
def rowOf (a : ℕ → ℕ) : ℕ := row51 (a 0) (a 1) (a 2) (a 3) (a 4)

theorem rowOf_cast (a : ℕ → ℕ) : ((rowOf a : ℕ) : ℤ) = ev (2 ^ 51) (fun i => (a i : ℤ)) := by
  unfold rowOf row51 ev; push_cast; ring

theorem sum_bd (f : ℕ → ℤ) (B : ℤ) (h : ∀ j, j < 16 → -B ≤ f j ∧ f j ≤ B) :
    -(16 * B) ≤ ∑ j ∈ Finset.range 16, f j ∧ ∑ j ∈ Finset.range 16, f j ≤ 16 * B := by
  have h1 : ∑ j ∈ Finset.range 16, f j ≤ ∑ _j ∈ Finset.range 16, B :=
    Finset.sum_le_sum fun j hj => (h j (Finset.mem_range.mp hj)).2
  have h2 : ∑ _j ∈ Finset.range 16, (-B) ≤ ∑ j ∈ Finset.range 16, f j :=
    Finset.sum_le_sum fun j hj => (h j (Finset.mem_range.mp hj)).1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

/-- Sixteen products of numbers with digits of seventeen bits, summed by the modulus with the
constant: the digits of the result are the coefficients of the sum of the products modulo
`X^5 + X^2 - 1`, each with `2^42` added, and they do not carry. -/
theorem acc_digits {x y : ℕ → ℕ → ℕ} (hx : ∀ j i, j < 16 → i < 5 → x j i < 2 ^ 17)
    (hy : ∀ j i, j < 16 → i < 5 → y j i < 2 ^ 17) :
    ∃ L : ℕ → ℕ, (∑ j ∈ Finset.range 16, rowOf (x j) * rowOf (y j) + 113078212145816647310144923141015196444472885694415998171182047553749254144) % NN = rowOf L ∧
      ∀ k, L k < 2 ^ 51 ∧ (L k : ℤ) = ∑ j ∈ Finset.range 16,
        quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42 := by
  have hRb : ∀ k, -(2 ^ 42) ≤ ∑ j ∈ Finset.range 16,
      quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k ∧ ∑ j ∈ Finset.range 16,
      quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k ≤ 2 ^ 42 := fun k => by
    have h := sum_bd (fun j => quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k) (2 ^ 38)
      (fun j hj => quin_bd (fun i hi => ⟨Int.natCast_nonneg _, by exact_mod_cast hx j i hj hi⟩)
        (fun i hi => ⟨Int.natCast_nonneg _, by exact_mod_cast hy j i hj hi⟩) k)
    norm_num at h ⊢
    exact h
  have e1 : ∀ k, (((∑ j ∈ Finset.range 16,
      quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42).toNat : ℕ) : ℤ) =
      ∑ j ∈ Finset.range 16, quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42 :=
    fun k => Int.toNat_of_nonneg (by linarith [(hRb k).1])
  refine ⟨fun k => (∑ j ∈ Finset.range 16,
    quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42).toNat, ?_, fun k => ⟨?_, e1 k⟩⟩
  · apply Int.natCast_inj.mp
    rw [Int.natCast_mod, rowOf_cast, Nat.cast_add, Nat.cast_sum]
    simp only [Nat.cast_mul, rowOf_cast, quin_ev, e1]
    have e2 : ∑ j ∈ Finset.range 16, (ev (2 ^ 51) (quin (fun i => (x j i : ℤ))
        (fun i => (y j i : ℤ))) + quo (2 ^ 51) (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) *
        ((2 ^ 51) ^ 5 + (2 ^ 51) ^ 2 - 1)) + ((113078212145816647310144923141015196444472885694415998171182047553749254144 : ℕ) : ℤ) =
        ev (2 ^ 51) (fun k => ∑ j ∈ Finset.range 16,
          quin (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ)) k + 2 ^ 42) +
        (∑ j ∈ Finset.range 16, quo (2 ^ 51) (fun i => (x j i : ℤ)) (fun i => (y j i : ℤ))) *
          ((NN : ℕ) : ℤ) := by
      simp only [ev, Finset.sum_add_distrib, ← Finset.sum_mul]
      norm_num
      ring
    rw [e2, Int.add_mul_emod_self_right]
    have b0 := hRb 0
    have b1 := hRb 1
    have b2 := hRb 2
    have b3 := hRb 3
    have b4 := hRb 4
    refine Int.emod_eq_of_lt ?_ ?_
    · simp only [ev]; norm_num; omega
    · simp only [ev]; norm_num; omega
  · have b := hRb k
    have e := e1 k
    beta_reduce
    omega

/-! ### The word returned, from the digits -/

theorem dig0 (w : Word) : (w &&& 2251799813685247#256).toNat = w.toNat / 2 ^ 0 % 2 ^ 51 := by
  rw [BitVec.toNat_and, pow_zero, Nat.div_one]
  exact Nat.and_two_pow_sub_one_eq_mod _ 51

theorem digK (w : Word) (n : ℕ) : (w >>> n &&& 2251799813685247#256).toNat = w.toNat / 2 ^ n % 2 ^ 51 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 51

theorem digS (w : Word) (n : ℕ) :
    (w >>> n &&& 147573952589676347392#256).toNat = w.toNat / 2 ^ (n + 16) % 2 ^ 51 * 2 ^ 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (147573952589676347392#256 : Word).toNat = (2 ^ 51 - 1) * 2 ^ 16 from by decide, and_field,
    Nat.div_div_eq_div_mul, ← pow_add]

theorem digH (w : Word) (n : ℕ) :
    (w >>> n &&& 9671406556917029102682112#256).toNat = w.toNat / 2 ^ (n + 32) % 2 ^ 51 * 2 ^ 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (9671406556917029102682112#256 : Word).toNat = (2 ^ 51 - 1) * 2 ^ 32 from by decide, and_field,
    Nat.div_div_eq_div_mul, ← pow_add]

theorem digS0 (w : Word) : (w <<< 16 &&& 147573952589676347392#256).toNat = w.toNat / 2 ^ 0 % 2 ^ 51 * 2 ^ 16 := by
  rw [BitVec.toNat_and, show (147573952589676347392#256 : Word).toNat = (2 ^ 51 - 1) * 2 ^ 16 from by decide,
    and_field, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (2 : ℕ) ^ 256 = 2 ^ 240 * 2 ^ 16 from by norm_num, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by norm_num), pow_zero, Nat.div_one]
  congr 1
  omega

theorem digH0 (w : Word) : (w <<< 32 &&& 9671406556917029102682112#256).toNat = w.toNat / 2 ^ 0 % 2 ^ 51 * 2 ^ 32 := by
  rw [BitVec.toNat_and, show (9671406556917029102682112#256 : Word).toNat = (2 ^ 51 - 1) * 2 ^ 32 from by decide,
    and_field, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (2 : ℕ) ^ 256 = 2 ^ 224 * 2 ^ 32 from by norm_num, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by norm_num), pow_zero, Nat.div_one]
  congr 1
  omega

/-- One coefficient: the low product, the middle one less the two others, and the high one, with
the constant that keeps the difference above zero. -/
theorem coefW {lk st ht hd : Word} {L S H : ℕ} (e1 : lk.toNat = L) (e2 : st.toNat = S * 2 ^ 16)
    (e3 : ht.toNat = H * 2 ^ 32) (e4 : hd.toNat = H) (hL : L < 2 ^ 51) (hS : S < 2 ^ 51)
    (hH : H < 2 ^ 51) :
    ((lk + st + ht - (lk + hd) <<< 16 + 39304577376579862301281091584#256) % 2130706433#256).toNat =
      (L + S * 2 ^ 16 + H * 2 ^ 32 + 39304577376579862301281091584 - (L + H) * 2 ^ 16) % 2130706433 := by
  have ey : ((lk + hd) <<< 16).toNat = (L + H) * 2 ^ 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, add_toNat e1 e4 (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have ex : (lk + st + ht + 39304577376579862301281091584#256).toNat =
      L + S * 2 ^ 16 + H * 2 ^ 32 + 39304577376579862301281091584 :=
    add_toNat (add_toNat (add_toNat e1 e2 (by omega)) e3 (by omega)) (by decide) (by omega)
  rw [toNat_modP, sub_add_swap, sub_toNat (D := L + S * 2 ^ 16 + H * 2 ^ 32 +
    39304577376579862301281091584 - (L + H) * 2 ^ 16) ex ey (by omega)]

theorem rowOf_digits {n : ℕ} {L : ℕ → ℕ} (h : n = rowOf L) (hL : ∀ k, L k < 2 ^ 51) :
    n / 2 ^ 0 % 2 ^ 51 = L 0 ∧ n / 2 ^ 51 % 2 ^ 51 = L 1 ∧ n / 2 ^ 102 % 2 ^ 51 = L 2 ∧
      n / 2 ^ 153 % 2 ^ 51 = L 3 ∧ n / 2 ^ 204 % 2 ^ 51 = L 4 := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have h3 := hL 3
  have h4 := hL 4
  have s1 : ∀ a r : ℕ, a < 2 ^ 51 → (a + 2 ^ 51 * r) % 2 ^ 51 = a ∧ (a + 2 ^ 51 * r) / 2 ^ 51 = r :=
    fun a r ha => by omega
  subst h
  unfold rowOf
  rw [row51_nest]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_zero, Nat.div_one]; exact (s1 _ _ h0).1
  · rw [(s1 _ _ h0).2]; exact (s1 _ _ h1).1
  · rw [show (2 : ℕ) ^ 102 = 2 ^ 51 * 2 ^ 51 from by norm_num, ← Nat.div_div_eq_div_mul,
      (s1 _ _ h0).2, (s1 _ _ h1).2]
    exact (s1 _ _ h2).1
  · rw [show (2 : ℕ) ^ 153 = 2 ^ 51 * 2 ^ 51 * 2 ^ 51 from by norm_num,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (s1 _ _ h0).2, (s1 _ _ h1).2,
      (s1 _ _ h2).2]
    exact (s1 _ _ h3).1
  · rw [show (2 : ℕ) ^ 204 = 2 ^ 51 * 2 ^ 51 * 2 ^ 51 * 2 ^ 51 from by norm_num,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      (s1 _ _ h0).2, (s1 _ _ h1).2, (s1 _ _ h2).2, (s1 _ _ h3).2]
    exact Nat.mod_eq_of_lt h4

theorem or_regroup' (a b c d e : Word) :
    a ||| (b ||| (c ||| (d ||| e))) = a ||| b ||| (c ||| d) ||| e := by
  simp only [BitVec.or_assoc]

/-- The word returned, from the digits of the three sums. -/
theorem extOut_toNat {l h s : Word} {L H S : ℕ → ℕ} (hl : l.toNat = rowOf L)
    (hh : h.toNat = rowOf H) (hs : s.toNat = rowOf S) (hL : ∀ k, L k < 2 ^ 51)
    (hH : ∀ k, H k < 2 ^ 51) (hS : ∀ k, S k < 2 ^ 51) :
    (extOut l h s).toNat = lanes5
      ((L 0 + S 0 * 2 ^ 16 + H 0 * 2 ^ 32 + 39304577376579862301281091584 - (L 0 + H 0) * 2 ^ 16) % 2130706433)
      ((L 1 + S 1 * 2 ^ 16 + H 1 * 2 ^ 32 + 39304577376579862301281091584 - (L 1 + H 1) * 2 ^ 16) % 2130706433)
      ((L 2 + S 2 * 2 ^ 16 + H 2 * 2 ^ 32 + 39304577376579862301281091584 - (L 2 + H 2) * 2 ^ 16) % 2130706433)
      ((L 3 + S 3 * 2 ^ 16 + H 3 * 2 ^ 32 + 39304577376579862301281091584 - (L 3 + H 3) * 2 ^ 16) % 2130706433)
      ((L 4 + S 4 * 2 ^ 16 + H 4 * 2 ^ 32 + 39304577376579862301281091584 - (L 4 + H 4) * 2 ^ 16) % 2130706433) := by
  obtain ⟨l0, l1, l2, l3, l4⟩ := rowOf_digits hl hL
  obtain ⟨h0, h1, h2, h3, h4⟩ := rowOf_digits hh hH
  obtain ⟨s0, s1, s2, s3, s4⟩ := rowOf_digits hs hS
  unfold extOut
  rw [or_regroup']
  refine assemble ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact coefW ((dig0 l).trans l0) ((digS0 s).trans (congrArg (· * 2 ^ 16) s0))
      ((digH0 h).trans (congrArg (· * 2 ^ 32) h0)) ((dig0 h).trans h0) (hL 0) (hS 0) (hH 0)
  · exact coefW ((digK l 51).trans l1) ((digS s 35).trans (congrArg (· * 2 ^ 16) s1))
      ((digH h 19).trans (congrArg (· * 2 ^ 32) h1)) ((digK h 51).trans h1) (hL 1) (hS 1) (hH 1)
  · exact coefW ((digK l 102).trans l2) ((digS s 86).trans (congrArg (· * 2 ^ 16) s2))
      ((digH h 70).trans (congrArg (· * 2 ^ 32) h2)) ((digK h 102).trans h2) (hL 2) (hS 2) (hH 2)
  · exact coefW ((digK l 153).trans l3) ((digS s 137).trans (congrArg (· * 2 ^ 16) s3))
      ((digH h 121).trans (congrArg (· * 2 ^ 32) h3)) ((digK h 153).trans h3) (hL 3) (hS 3) (hH 3)
  · exact coefW ((digK l 204).trans l4) ((digS s 188).trans (congrArg (· * 2 ^ 16) s4))
      ((digH h 172).trans (congrArg (· * 2 ^ 32) h4)) ((digK h 204).trans h4) (hL 4) (hS 4) (hH 4)

/-! ### The word returned is the row's inner product with the weights -/

/-- A word's coefficients as an extension element, each taken modulo the prime. -/
def laneEF (v : Word) : EF :=
  ⟨((ln v 0 : ℕ) : F), ((ln v 1 : ℕ) : F), ((ln v 2 : ℕ) : F), ((ln v 3 : ℕ) : F),
    ((ln v 4 : ℕ) : F)⟩

/-- An extension element's coefficients, by place. -/
def cf (a : EF) : ℕ → F
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3
  | 4 => a.c4
  | _ => 0

theorem cf_mul (a b : EF) (k : ℕ) : cf (a * b) k = quin (cf a) (cf b) k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k + 5 => rfl

theorem cf_sum (f : ℕ → EF) (n k : ℕ) :
    cf (∑ j ∈ Finset.range n, f j) k = ∑ j ∈ Finset.range n, cf (f j) k := by
  match k with
  | 0 => exact sum_c0 f n
  | 1 => exact sum_c1 f n
  | 2 => exact sum_c2 f n
  | 3 => exact sum_c3 f n
  | 4 => exact sum_c4 f n
  | k + 5 => exact Finset.sum_const_zero.symm

theorem quin_congr {A : Type} [CommRing A] {x x' y y' : ℕ → A} (hx : ∀ i, i < 5 → x i = x' i)
    (hy : ∀ i, i < 5 → y i = y' i) (k : ℕ) : quin x y k = quin x' y' k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => simp only [quin, hx 0 (by norm_num), hx 1 (by norm_num), hx 2 (by norm_num), hx 3 (by norm_num), hx 4 (by norm_num), hy 0 (by norm_num), hy 1 (by norm_num), hy 2 (by norm_num), hy 3 (by norm_num), hy 4 (by norm_num)]
  | k + 5 => rfl

theorem ln_packed (e : EF) (i : ℕ) (hi : i < 5) : ((ln (packed e) i : ℕ) : F) = cf e i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := lanes_read (packed_lanes e) (lt32 _) (lt32 _) (lt32 _) (lt32 _)
  have hv := (packed e).isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h0
  rw [toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1 h2 h3 h4
  match i with
  | 0 =>
    show (((packed e).toNat / 2 ^ 224 % 2 ^ 32 : ℕ) : F) = e.c0
    rw [Nat.mod_eq_of_lt (by omega), h0, cast_val]
  | 1 => show (((packed e).toNat / 2 ^ 192 % 2 ^ 32 : ℕ) : F) = e.c1; rw [h1, cast_val]
  | 2 => show (((packed e).toNat / 2 ^ 160 % 2 ^ 32 : ℕ) : F) = e.c2; rw [h2, cast_val]
  | 3 => show (((packed e).toNat / 2 ^ 128 % 2 ^ 32 : ℕ) : F) = e.c3; rw [h3, cast_val]
  | 4 => show (((packed e).toNat / 2 ^ 96 % 2 ^ 32 : ℕ) : F) = e.c4; rw [h4, cast_val]

theorem cf_lane (v : Word) (i : ℕ) (hi : i < 5) : cf (laneEF v) i = ((ln v i : ℕ) : F) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

/-- The constants cancel: `2^42 (1 - 2^16 + 2^32)` and the last one sum to a multiple of the
prime. -/
theorem castBias : ((39304596265757567801756745728 : ℕ) : F) = 0 := by
  have h : (39304596265757567801756745728 : ℕ) = P * 18446744073709551616 := by norm_num [P]
  have hp : ((P : ℕ) : F) = 0 := ZMod.natCast_self P
  rw [h, Nat.cast_mul, hp, zero_mul]

theorem coef_final {L H S : ℕ} {lo hi mix : ℤ} (hL : (L : ℤ) = lo + 2 ^ 42)
    (hH : (H : ℤ) = hi + 2 ^ 42) (hS : (S : ℤ) = mix + 2 ^ 42) (bL : L < 2 ^ 51)
    (bH : H < 2 ^ 51) :
    ((L + S * 2 ^ 16 + H * 2 ^ 32 + 39304577376579862301281091584 - (L + H) * 2 ^ 16 : ℕ) : F) =
      (lo : F) + 2 ^ 16 * ((mix : F) - lo - hi) + (2 ^ 16) ^ 2 * (hi : F) := by
  have hZ : ((L + S * 2 ^ 16 + H * 2 ^ 32 + 39304577376579862301281091584 - (L + H) * 2 ^ 16 : ℕ) : ℤ) =
      lo + 2 ^ 16 * (mix - lo - hi) + (2 ^ 16) ^ 2 * hi +
        ((39304596265757567801756745728 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [hL, hH, hS]
    ring
  have hF := congrArg (Int.cast : ℤ → F) hZ
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast, castBias, add_zero] at hF
  exact hF

theorem rowMix_toNat (v : Word) : (rowLo v + rowHi v).toNat =
    rowOf (fun i => ln v i % 2 ^ 16 + ln v i / 2 ^ 16) := by
  have h0 := ln_lt v 0
  have h1 := ln_lt v 1
  have h2 := ln_lt v 2
  have h3 := ln_lt v 3
  have h4 := ln_lt v 4
  refine (add_toNat (rowLo_toNat v) (rowHi_toNat v) ?_).trans ?_
  · unfold row51; omega
  · unfold rowOf row51; ring

theorem cast_split (n : ℕ) :
    ((n : ℕ) : F) = ((n % 2 ^ 16 : ℕ) : F) + 2 ^ 16 * ((n / 2 ^ 16 : ℕ) : F) := by
  have h := congrArg (Nat.cast : ℕ → F) (Nat.mod_add_div n (2 ^ 16))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.symm

/-- A coefficient of the word returned is that of the sum of the sixteen products. -/
theorem ext_coef {v : ℕ → Word} {w : ℕ → EF} {L H S : ℕ → ℕ}
    (hL : ∀ k, L k < 2 ^ 51 ∧ (L k : ℤ) = ∑ j ∈ Finset.range 16,
      quin (fun i => ((ln (v j) i % 2 ^ 16 : ℕ) : ℤ)) (fun i => ((ln (packed (w j)) i % 2 ^ 16 : ℕ) : ℤ)) k + 2 ^ 42)
    (hH : ∀ k, H k < 2 ^ 51 ∧ (H k : ℤ) = ∑ j ∈ Finset.range 16,
      quin (fun i => ((ln (v j) i / 2 ^ 16 : ℕ) : ℤ)) (fun i => ((ln (packed (w j)) i / 2 ^ 16 : ℕ) : ℤ)) k + 2 ^ 42)
    (hS : ∀ k, S k < 2 ^ 51 ∧ (S k : ℤ) = ∑ j ∈ Finset.range 16,
      quin (fun i => ((ln (v j) i % 2 ^ 16 + ln (v j) i / 2 ^ 16 : ℕ) : ℤ))
        (fun i => ((ln (packed (w j)) i % 2 ^ 16 + ln (packed (w j)) i / 2 ^ 16 : ℕ) : ℤ)) k + 2 ^ 42)
    (k : ℕ) :
    ((L k + S k * 2 ^ 16 + H k * 2 ^ 32 + 39304577376579862301281091584 - (L k + H k) * 2 ^ 16 : ℕ) : F) =
      cf (∑ j ∈ Finset.range 16, laneEF (v j) * w j) k := by
  have e : ∀ j, cf (laneEF (v j) * w j) k =
      quin (fun i => ((ln (v j) i % 2 ^ 16 : ℕ) : F)) (fun i => ((ln (packed (w j)) i % 2 ^ 16 : ℕ) : F)) k +
      2 ^ 16 * (quin (fun i => ((ln (v j) i % 2 ^ 16 : ℕ) : F) + ((ln (v j) i / 2 ^ 16 : ℕ) : F))
        (fun i => ((ln (packed (w j)) i % 2 ^ 16 : ℕ) : F) +
          ((ln (packed (w j)) i / 2 ^ 16 : ℕ) : F)) k -
        quin (fun i => ((ln (v j) i % 2 ^ 16 : ℕ) : F)) (fun i => ((ln (packed (w j)) i % 2 ^ 16 : ℕ) : F)) k -
        quin (fun i => ((ln (v j) i / 2 ^ 16 : ℕ) : F)) (fun i => ((ln (packed (w j)) i / 2 ^ 16 : ℕ) : F)) k) +
      (2 ^ 16) ^ 2 * quin (fun i => ((ln (v j) i / 2 ^ 16 : ℕ) : F)) (fun i => ((ln (packed (w j)) i / 2 ^ 16 : ℕ) : F)) k := fun j => by
    rw [cf_mul, ← quin_split]
    refine quin_congr (fun i hi => ?_) (fun i hi => ?_) k
    · rw [cf_lane _ i hi]; exact cast_split _
    · rw [← ln_packed _ i hi]; exact cast_split _
  rw [coef_final (hL k).2 (hH k).2 (hS k).2 (hL k).1 (hH k).1, cf_sum,
    Finset.sum_congr rfl (fun j _ => e j)]
  simp only [Int.cast_sum, quin_cast, Int.cast_natCast, Nat.cast_add, Int.cast_add,
    Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The extension row's word is the row's inner product with the weights: of the sixteen elements
whose coefficients the row's words hold, each taken modulo the prime. -/
theorem extOut_packed {xlo xhi wl wh wm v : ℕ → Word} {w : ℕ → EF}
    (hxl : ∀ j, j < 16 → xlo j = rowLo (v j)) (hxh : ∀ j, j < 16 → xhi j = rowHi (v j))
    (hwl : ∀ j, j < 16 → wl j = rowLo (packed (w j)))
    (hwh : ∀ j, j < 16 → wh j = rowHi (packed (w j)))
    (hwm : ∀ j, j < 16 → wm j = rowLo (packed (w j)) + rowHi (packed (w j))) :
    extOut (addB (accN xlo wl 16)) (addB (accN xhi wh 16))
        (addB (accN (fun k => xlo k + xhi k) wm 16)) =
      packed (∑ j ∈ Finset.range 16, laneEF (v j) * w j) := by
  obtain ⟨L, hL, hLd⟩ := acc_digits (x := fun j i => ln (v j) i % 2 ^ 16)
    (y := fun j i => ln (packed (w j)) i % 2 ^ 16)
    (fun j i _ _ => lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))
    (fun j i _ _ => lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))
  obtain ⟨H, hH, hHd⟩ := acc_digits (x := fun j i => ln (v j) i / 2 ^ 16)
    (y := fun j i => ln (packed (w j)) i / 2 ^ 16)
    (fun j i _ _ => by have := ln_lt (v j) i; omega)
    (fun j i _ _ => by have := ln_lt (packed (w j)) i; omega)
  obtain ⟨S, hS, hSd⟩ := acc_digits (x := fun j i => ln (v j) i % 2 ^ 16 + ln (v j) i / 2 ^ 16)
    (y := fun j i => ln (packed (w j)) i % 2 ^ 16 + ln (packed (w j)) i / 2 ^ 16)
    (fun j i _ _ => by have := ln_lt (v j) i; omega)
    (fun j i _ _ => by have := ln_lt (packed (w j)) i; omega)
  have tl : (addB (accN xlo wl 16)).toNat = rowOf L := by
    rw [addB_toNat, accN_toNat, Nat.mod_add_mod, Finset.sum_congr rfl (fun j hj => by
      rw [hxl j (Finset.mem_range.mp hj), hwl j (Finset.mem_range.mp hj), rowLo_toNat,
        rowLo_toNat])]
    exact hL
  have th : (addB (accN xhi wh 16)).toNat = rowOf H := by
    rw [addB_toNat, accN_toNat, Nat.mod_add_mod, Finset.sum_congr rfl (fun j hj => by
      rw [hxh j (Finset.mem_range.mp hj), hwh j (Finset.mem_range.mp hj), rowHi_toNat,
        rowHi_toNat])]
    exact hH
  have ts : (addB (accN (fun k => xlo k + xhi k) wm 16)).toNat = rowOf S := by
    rw [addB_toNat, accN_toNat, Nat.mod_add_mod, Finset.sum_congr rfl (fun j hj => by
      rw [hxl j (Finset.mem_range.mp hj), hxh j (Finset.mem_range.mp hj),
        hwm j (Finset.mem_range.mp hj), rowMix_toNat, rowMix_toNat])]
    exact hS
  apply BitVec.eq_of_toNat_eq
  rw [extOut_toNat tl th ts (fun k => (hLd k).1) (fun k => (hHd k).1) (fun k => (hSd k).1),
    packed_lanes]
  exact lanes5_congr (val_of_cast (ext_coef hLd hHd hSd 0)) (val_of_cast (ext_coef hLd hHd hSd 1))
    (val_of_cast (ext_coef hLd hHd hSd 2)) (val_of_cast (ext_coef hLd hHd hSd 3))
    (val_of_cast (ext_coef hLd hHd hSd 4))

/-! ### The row in the call's data -/

/-- The sixteen words of the call's data at which a row's elements begin, twenty bytes apart. -/
def cdRow (cd : Array UInt8) (src : Word) : ℕ → Word
  | 0 => wordOfBytes (readBytes cd src.toNat 32)
  | 1 => wordOfBytes (readBytes cd (src + 20#256).toNat 32)
  | 2 => wordOfBytes (readBytes cd (src + 40#256).toNat 32)
  | 3 => wordOfBytes (readBytes cd (src + 60#256).toNat 32)
  | 4 => wordOfBytes (readBytes cd (src + 80#256).toNat 32)
  | 5 => wordOfBytes (readBytes cd (src + 100#256).toNat 32)
  | 6 => wordOfBytes (readBytes cd (src + 120#256).toNat 32)
  | 7 => wordOfBytes (readBytes cd (src + 140#256).toNat 32)
  | 8 => wordOfBytes (readBytes cd (src + 160#256).toNat 32)
  | 9 => wordOfBytes (readBytes cd (src + 180#256).toNat 32)
  | 10 => wordOfBytes (readBytes cd (src + 200#256).toNat 32)
  | 11 => wordOfBytes (readBytes cd (src + 220#256).toNat 32)
  | 12 => wordOfBytes (readBytes cd (src + 240#256).toNat 32)
  | 13 => wordOfBytes (readBytes cd (src + 260#256).toNat 32)
  | 14 => wordOfBytes (readBytes cd (src + 280#256).toNat 32)
  | 15 => wordOfBytes (readBytes cd (src + 300#256).toNat 32)
  | _ => 0

theorem rowU0_eq (v : Word) : rowU0 v = rowU v := by
  have e : v >>> 224 &&& 4294967295#256 = v >>> 224 := by
    apply BitVec.eq_of_toNat_eq
    have hv := v.isLt
    rw [toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  unfold rowU0 rowU
  rw [BitVec.and_assoc, BitVec.and_assoc, BitVec.and_assoc, BitVec.and_assoc, e]
  rfl

theorem ln_top (v : Word) (i : ℕ) (hi : i < 5) :
    ln (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256) i = ln v i := by
  have hv := v.isLt
  have e : (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256).toNat = v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 := by
    rw [BitVec.toNat_and, show (115792089237316195423570985008687907853269984665561335876943319670319585689600#256 : Word).toNat = (2 ^ 160 - 1) * 2 ^ 96 from by decide,
      and_field]
  unfold ln
  rw [e]
  match i with
  | 0 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 224 % 2 ^ 32 = v.toNat / 2 ^ 224 % 2 ^ 32
    rw [show (2 : ℕ) ^ 224 = 2 ^ 128 * 2 ^ 96 from by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]
    omega
  | 1 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 192 % 2 ^ 32 = v.toNat / 2 ^ 192 % 2 ^ 32
    rw [show (2 : ℕ) ^ 192 = 2 ^ 96 * 2 ^ 96 from by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]
    omega
  | 2 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 160 % 2 ^ 32 = v.toNat / 2 ^ 160 % 2 ^ 32
    rw [show (2 : ℕ) ^ 160 = 2 ^ 64 * 2 ^ 96 from by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]
    omega
  | 3 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 128 % 2 ^ 32 = v.toNat / 2 ^ 128 % 2 ^ 32
    rw [show (2 : ℕ) ^ 128 = 2 ^ 32 * 2 ^ 96 from by norm_num,
      Nat.mul_div_mul_right _ _ (by norm_num)]
    omega
  | 4 =>
    show v.toNat / 2 ^ 96 % 2 ^ 160 * 2 ^ 96 / 2 ^ 96 % 2 ^ 32 = v.toNat / 2 ^ 96 % 2 ^ 32
    rw [Nat.mul_div_cancel _ (by norm_num)]
    omega

theorem rowLo0_eq (v : Word) : rowLo0 v = rowLo v := by
  unfold rowLo0 rowLo; rw [rowU0_eq]

theorem rowHi0_eq (v : Word) : rowHi0 v = rowHi v := by
  unfold rowHi0 rowHi; rw [rowU0_eq]

/-- The bits below the five coefficients are not read. -/
theorem rowLo_top (v : Word) : rowLo (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256) = rowLo v := by
  apply BitVec.eq_of_toNat_eq
  rw [rowLo_toNat, rowLo_toNat, ln_top v 0 (by norm_num), ln_top v 1 (by norm_num),
    ln_top v 2 (by norm_num), ln_top v 3 (by norm_num), ln_top v 4 (by norm_num)]

theorem rowHi_top (v : Word) : rowHi (v &&& 115792089237316195423570985008687907853269984665561335876943319670319585689600#256) = rowHi v := by
  apply BitVec.eq_of_toNat_eq
  rw [rowHi_toNat, rowHi_toNat, ln_top v 0 (by norm_num), ln_top v 1 (by norm_num),
    ln_top v 2 (by norm_num), ln_top v 3 (by norm_num), ln_top v 4 (by norm_num)]

theorem xLo_eq (cd : Array UInt8) (src : Word) :
    ∀ j, j < 16 → xLo cd src j = rowLo (cdRow cd src j)
  | 0, _ => rowLo0_eq _
  | 1, _ => rowLo_top _
  | 2, _ => rowLo_top _
  | 3, _ => rowLo_top _
  | 4, _ => rowLo_top _
  | 5, _ => rowLo_top _
  | 6, _ => rowLo_top _
  | 7, _ => rowLo_top _
  | 8, _ => rowLo_top _
  | 9, _ => rowLo_top _
  | 10, _ => rowLo_top _
  | 11, _ => rowLo_top _
  | 12, _ => rowLo_top _
  | 13, _ => rowLo_top _
  | 14, _ => rowLo_top _
  | 15, _ => rowLo_top _
  | j + 16, h => absurd h (by omega)

theorem xHi_eq (cd : Array UInt8) (src : Word) :
    ∀ j, j < 16 → xHi cd src j = rowHi (cdRow cd src j)
  | 0, _ => rowHi0_eq _
  | 1, _ => rowHi_top _
  | 2, _ => rowHi_top _
  | 3, _ => rowHi_top _
  | 4, _ => rowHi_top _
  | 5, _ => rowHi_top _
  | 6, _ => rowHi_top _
  | 7, _ => rowHi_top _
  | 8, _ => rowHi_top _
  | 9, _ => rowHi_top _
  | 10, _ => rowHi_top _
  | 11, _ => rowHi_top _
  | 12, _ => rowHi_top _
  | 13, _ => rowHi_top _
  | 14, _ => rowHi_top _
  | 15, _ => rowHi_top _
  | j + 16, h => absurd h (by omega)

/-- What `fold16` returns for a row of extension elements, when the memory holds the weights'
layout: the inner product of the row's sixteen elements with the weights. -/
theorem fold16_ext_packed (cd : Array UInt8) (src ptr : Word) (m : Machine) {w : ℕ → EF}
    (hwl : ∀ j, j < 16 → wLoAt m ptr j = rowLo (packed (w j)))
    (hwh : ∀ j, j < 16 → wHiAt m ptr j = rowHi (packed (w j)))
    (hwm : ∀ j, j < 16 → wMixAt m ptr j = rowLo (packed (w j)) + rowHi (packed (w j))) :
    extOut (addB (accN (xLo cd src) (wLoAt m ptr) 16)) (addB (accN (xHi cd src) (wHiAt m ptr) 16))
        (addB (accN (fun k => xLo cd src k + xHi cd src k) (wMixAt m ptr) 16)) =
      packed (∑ j ∈ Finset.range 16, laneEF (cdRow cd src j) * w j) :=
  extOut_packed (xLo_eq cd src) (xHi_eq cd src) hwl hwh hwm

end ZkEvm
