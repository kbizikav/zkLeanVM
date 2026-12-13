module

public import ZkEvm.Pow

@[expose] public section

/-!
# The contracts' folding of a leaf: the weights

A leaf of sixteen values is folded at a point of four coordinates by its dot product with the
point's sixteen weights. `_computeDim4EqWeights` writes the weights (`dim4W`), each coordinate
splitting every weight before it in two: without the coordinate, and with it.
`_prepareRowWeights` and `_prepareBaseRadix80` lay the weights out for the dot product: the first
with 51 bits a coefficient, split in low and high parts, for a row of extension elements; the
second with 80 bits a coefficient, for a row of base-field elements. What is proved here is which
words they write, as functions of the weights (`rowLo`, `rowHi`, `radLo`, `radHi`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- A prefix's two weights by one more coordinate: without it, and with it. -/
def pairW (p b : Word) : List Word := [subW b (mulW b p), mulW b p]

/-- The sixteen weights of a point of four coordinates, as the contracts compute them. -/
def dim4W (p0 p1 p2 p3 : Word) : List Word :=
  ([subW (subW 26959946667150639794667015087019630673637144422540572481103610249216#256 p0)
      (subW p1 (mulW p0 p1)), subW p1 (mulW p0 p1), subW p0 (mulW p0 p1), mulW p0 p1].flatMap
    (pairW p2)).flatMap (pairW p3)

/-- A word stored at one place of a block of sixteen leaves the word at another. -/
theorem load_store_lit (M : Machine) {p : Word} (v : Word) {a b : ℕ}
    (hp : p.toNat + 512 ≤ 2 ^ 256) (h : (a + 32 ≤ b ∨ b + 32 ≤ a) ∧ a ≤ 480 ∧ b ≤ 480) :
    (M.store (p + BitVec.ofNat 256 b) v).load (p + BitVec.ofNat 256 a) =
      M.load (p + BitVec.ofNat 256 a) := by
  have ea : (p + BitVec.ofNat 256 a).toNat = p.toNat + a := toNat_addLit (by omega)
  have eb : (p + BitVec.ofNat 256 b).toNat = p.toNat + b := toNat_addLit (by omega)
  exact Machine.load_store_ne _ _ (by omega)

/-- A word stored further on in a block of sixteen leaves the block's first word. -/
theorem load_store_lit0 (M : Machine) {p : Word} (v : Word) {b : ℕ}
    (hp : p.toNat + 512 ≤ 2 ^ 256) (h : 32 ≤ b ∧ b ≤ 480) :
    (M.store (p + BitVec.ofNat 256 b) v).load p = M.load p := by
  have eb : (p + BitVec.ofNat 256 b).toNat = p.toNat + b := toNat_addLit (by omega)
  exact Machine.load_store_ne _ _ (by omega)

/-- A word stored in a block of sixteen leaves the free memory pointer. -/
theorem load_store_lit64 (M : Machine) {p : Word} (v : Word) {b : ℕ}
    (hp : 96 ≤ p.toNat ∧ p.toNat + 512 ≤ 2 ^ 256) (h : b ≤ 480) :
    (M.store (p + BitVec.ofNat 256 b) v).load 64#256 = M.load 64#256 := by
  have eb : (p + BitVec.ofNat 256 b).toNat = p.toNat + b := toNat_addLit (by omega)
  have c := c64
  exact Machine.load_store_ne _ _ (by omega)

/-- A word stored in a block of sixteen leaves the bytes outside the block. -/
theorem byte_store_lit (M : Machine) {p : Word} (v : Word) {b i : ℕ}
    (hp : p.toNat + 512 ≤ 2 ^ 256) (hi : i < p.toNat ∨ p.toNat + 512 ≤ i) (h : b ≤ 480) :
    (M.store (p + BitVec.ofNat 256 b) v).byte i = M.byte i := by
  have eb : (p + BitVec.ofNat 256 b).toNat = p.toNat + b := toNat_addLit (by omega)
  exact Machine.byte_store_ne _ _ (by omega)

set_option maxHeartbeats 4000000 in
/-- `_computeDim4EqWeights` takes 512 bytes at the free memory pointer and writes the sixteen
weights of its point there. -/
theorem fun_computeDim4EqWeights_spec (henv : env.self.funs = funs) {p0 p1 p2 p3 : Word} {Q : List Word → Machine → Prop}
    (hf : 128 ≤ free m) (hf2 : free m < 2 ^ 64)
    (h : ∀ m', (∀ i, i < 16 →
        m'.load (m.load 64#256 + BitVec.ofNat 256 (32 * i)) = (dim4W p0 p1 p2 p3).getD i 0) →
      m'.load 64#256 = m.load 64#256 + 512#256 →
      free m + 512 ≤ 2 ^ 32 →
      (∀ i, ¬(64 ≤ i ∧ i < 96) → ¬(free m ≤ i ∧ i < free m + 512) → m'.byte i = m.byte i) →
      Q [m.load 64#256] m') :
    SCall R env fun_computeDim4EqWeights [p0, p1, p2, p3] m Q := by
  refine SCall.intro ?_
  simp only [fun_computeDim4EqWeights, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x1 e1
  yul_run using henv
  refine usr_subLanes_spec ?_
  intro x2 e2
  yul_run using henv
  refine usr_subLanes_spec ?_
  intro x3 e3
  yul_run using henv
  refine usr_subLanes_48210_spec ?_
  rw [one_one]
  refine usr_subLanes_spec ?_
  intro x4 e4
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x5 e5
  yul_run using henv
  refine usr_subLanes_spec ?_
  intro x6 e6
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x7 e7
  yul_run using henv
  refine usr_subLanes_spec ?_
  intro x8 e8
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x9 e9
  yul_run using henv
  refine usr_subLanes_spec ?_
  intro x10 e10
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x11 e11
  yul_run using henv
  refine usr_subLanes_spec ?_
  intro x12 e12
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x13 e13
  yul_run using henv
  refine usr_subLanes_spec ?_
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x14 e14
  yul_run using henv
  refine usr_subLanes_spec ?_
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x15 e15
  yul_run using henv
  refine usr_subLanes_spec ?_
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x16 e16
  yul_run using henv
  refine usr_subLanes_spec ?_
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x17 e17
  yul_run using henv
  refine usr_subLanes_spec ?_
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x18 e18
  yul_run using henv
  refine usr_subLanes_spec ?_
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x19 e19
  yul_run using henv
  refine usr_subLanes_spec ?_
  yul_run using henv
  refine fun_mulPacked_spec ?_
  intro x20 e20
  yul_run using henv
  refine usr_subLanes_spec ?_
  yul_run using henv
  yul_vars
  rename_i t1 w0 hw0 t3 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  subst w0
  have hp : (m.load 64#256).toNat + 512 ≤ 2 ^ 256 := by
    rw [show (m.load 64#256).toNat = free m from rfl]
    omega
  have hp' : 96 ≤ (m.load 64#256).toNat ∧ (m.load 64#256).toNat + 512 ≤ 2 ^ 256 :=
    ⟨by rw [show (m.load 64#256).toNat = free m from rfl]; omega, hp⟩
  have c := c64
  refine h _ (fun i hi => ?_) ?_ ?_ (fun i h1 h2 => ?_)
  · interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero]
    · rw [load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), load_store_lit0 _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [load_store_lit _ _ hp (by decide), Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
    · rw [Machine.load_store]
      subst x20 x19 x18 x17 x16 x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1
      simp only [dim4W, pairW, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.getD_cons_succ, List.getD_cons_zero]
  · rw [load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide), load_store_lit64 _ _ hp' (by decide),
      Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rw [tooFar_iff, toNat_addLit (by omega), show (32 : Word).toNat = 32 from rfl] at f15
    show (m.load 64#256).toNat + 512 ≤ 2 ^ 32
    omega
  · have hi : i < (m.load 64#256).toNat ∨ (m.load 64#256).toNat + 512 ≤ i := by
      rw [show (m.load 64#256).toNat = free m from rfl]
      omega
    rw [byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide), byte_store_lit _ _ hp hi (by decide),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

/-! ## The weights made ready for a row of extension elements -/

/-- A weight's five coefficients, each in 51 bits of one word. -/
def rowU (a : Word) : Word :=
  a >>> 224 ||| (a >>> 141 &&& 9671406554665233583964160#256 |||
    (a >>> 58 &&& 21778071477869459260743057269646352711680#256 |||
      (a <<< 25 &&& 49039857296290461925819425820343606120203690818813296640#256 |||
        a <<< 108 &&&
          110427941522938011890812249387761013761759141914370936982075702215966720#256)))

/-- The low sixteen bits of each coefficient. -/
def rowLo (a : Word) : Word :=
  rowU a &&& 1684970955688207591599700103426228201667193062345075404698130907135#256

/-- The high bits of each coefficient. -/
def rowHi (a : Word) : Word :=
  rowU a >>> 16 &&& 1684970955688207591599700103426228201667193062345075404698130907135#256

theorem ofNat_mul96 (i : ℕ) : BitVec.ofNat 256 i * 96#256 = BitVec.ofNat 256 (96 * i) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

theorem ofNat_succ (i : ℕ) : BitVec.ofNat 256 i + 1#256 = BitVec.ofNat 256 (i + 1) := by
  rw [BitVec.ofNat_add]

/-- Where the `i`-th of sixteen words is. -/
theorem src_toNat {src : Word} {i : ℕ} (h : src.toNat + 512 < 2 ^ 256) (hi : i < 16) :
    (src + BitVec.ofNat 256 i <<< 5).toNat = src.toNat + 32 * i := by
  have e : (BitVec.ofNat 256 i <<< 5).toNat = 32 * i := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_add, e]
  omega

set_option maxHeartbeats 1600000 in
/-- `_prepareRowWeights` takes 1536 bytes at the free memory pointer and writes, for each of sixteen
weights, the low parts of its coefficients, the high parts, and their sum. -/
theorem fun_prepareRowWeights_spec {src : Word} {Q : List Word → Machine → Prop}
    (hf : 128 ≤ free m) (hf2 : free m < 2 ^ 64) (hs : 96 ≤ src.toNat ∧ src.toNat + 512 ≤ free m)
    (h : ∀ m', (∀ i, i < 16 → m'.load (m.load 64#256 + BitVec.ofNat 256 (96 * i)) = rowLo (m.load (src + BitVec.ofNat 256 i <<< 5)) ∧
        m'.load (m.load 64#256 + BitVec.ofNat 256 (96 * i) + 32#256) = rowHi (m.load (src + BitVec.ofNat 256 i <<< 5)) ∧
        m'.load (m.load 64#256 + BitVec.ofNat 256 (96 * i) + 64#256) = rowLo (m.load (src + BitVec.ofNat 256 i <<< 5)) + rowHi (m.load (src + BitVec.ofNat 256 i <<< 5))) →
      m'.load 64#256 = m.load 64#256 + 1536#256 →
      (∀ k, ¬(64 ≤ k ∧ k < 96) → ¬(free m ≤ k ∧ k < free m + 1536) → m'.byte k = m.byte k) →
      Q [m.load 64#256] m') :
    SCall R env fun_prepareRowWeights [src] m Q := by
  refine SCall.intro ?_
  simp only [fun_prepareRowWeights, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  rename_i t0 v1 h1 t1 v2 h2
  subst v1 v2
  have c := c64
  have hP : (m.load 64#256).toNat = free m := rfl
  have dA : ∀ j, j ≤ 16 → (m.load 64#256 + BitVec.ofNat 256 (96 * j)).toNat = free m + 96 * j :=
    fun j hj => by rw [toNat_addLit (by omega), hP]
  have dB : ∀ j, j < 16 → (m.load 64#256 + BitVec.ofNat 256 (96 * j) + 32#256).toNat = free m + 96 * j + 32 :=
    fun j hj => by rw [toNat_addLit (by rw [dA j (by omega)]; omega), dA j (by omega)]
  have dC : ∀ j, j < 16 → (m.load 64#256 + BitVec.ofNat 256 (96 * j) + 64#256).toNat = free m + 96 * j + 64 :=
    fun j hj => by rw [toNat_addLit (by rw [dA j (by omega)]; omega), dA j (by omega)]
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (i : ℕ) (w3 w4 w5 w6 w7 : Word),
      l = [src, m.load 64#256, BitVec.ofNat 256 i, w3, w4, w5, w6, w7] ∧ i ≤ 16 ∧
      (∀ j, j < i → m2.load (m.load 64#256 + BitVec.ofNat 256 (96 * j)) = rowLo (m.load (src + BitVec.ofNat 256 j <<< 5)) ∧
        m2.load (m.load 64#256 + BitVec.ofNat 256 (96 * j) + 32#256) = rowHi (m.load (src + BitVec.ofNat 256 j <<< 5)) ∧
        m2.load (m.load 64#256 + BitVec.ofNat 256 (96 * j) + 64#256) = rowLo (m.load (src + BitVec.ofNat 256 j <<< 5)) + rowHi (m.load (src + BitVec.ofNat 256 j <<< 5))) ∧
      m2.load 64#256 = m.load 64#256 + 1536#256 ∧
      ∀ k, ¬(64 ≤ k ∧ k < 96) → ¬(free m ≤ k ∧ k < free m + 1536) → m2.byte k = m.byte k)
    ⟨0, 0#256, 0#256, 0#256, 0#256, 0#256, rfl, Nat.zero_le _,
      fun j hj => absurd hj (Nat.not_lt_zero _), Machine.load_store _ _ _,
      fun k hk _ => Machine.byte_store_ne _ _ (by omega)⟩ ?_
  rintro l m2 ⟨i, w3, w4, w5, w6, w7, rfl, hi16, hdone, h64, hframe⟩
  have hiN : (BitVec.ofNat 256 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  yul_run
  · yul_vars
    rename_i hge
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hiN,
      show (16#256 : Word).toNat = 16 from rfl] at hge
    have hi : i = 16 := by omega
    subst hi
    exact h m2 hdone h64 hframe
  yul_vars
  rename_i v3 v4 v5 v6 v7 v2 hlt tf3 h3 h4 h5 h6 h7 tf4 tf5 tf6 h2
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hiN,
    show (16#256 : Word).toNat = 16 from rfl] at hlt
  have hsrc := src_toNat (src := src) (i := i) (by omega) hlt
  have ha : m2.load (src + BitVec.ofNat 256 i <<< 5) = m.load (src + BitVec.ofNat 256 i <<< 5) :=
    load_kept fun k _ _ => hframe k (by omega) (by omega)
  rw [ha] at h3
  rw [ofNat_mul96] at h4
  subst v3 v4 v5 v6 v7 v2
  rw [ofNat_succ]
  have e0 := dA i (by omega)
  have e1 := dB i hlt
  have e2 := dC i hlt
  refine fun _ => ⟨i + 1, _, _, _, _, _, rfl, hlt, fun j hj => ?_, ?_, fun k h1 h2 => ?_⟩
  · by_cases hji : j < i
    · have f0 := dA j (by omega)
      have f1 := dB j (by omega)
      have f2 := dC j (by omega)
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact hdone j hji
    · have e : j = i := by omega
      subst e
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store, Machine.load_store_ne _ _ (by omega), Machine.load_store, Machine.load_store]
      exact ⟨rfl, rfl, rfl⟩
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact h64
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]
    exact hframe k h1 h2

/-! ## The weights made ready for a row of base-field elements -/

/-- A weight's first three coefficients, each in 80 bits of one word. -/
def radLo (a : Word) : Word :=
  a >>> 224 ||| a >>> 112 &&& 5192296857325901808915867154513920#256 |||
    a &&& 6277101733925179126504886505003981583386072424808101969920#256

/-- A weight's last two coefficients, each in 80 bits of one word. -/
def radHi (a : Word) : Word :=
  a >>> 128 &&& 4294967295#256 ||| a >>> 16 &&& 5192296857325901808915867154513920#256

theorem ofNat_shl6 (i : ℕ) : BitVec.ofNat 256 i <<< 6 = BitVec.ofNat 256 (64 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 1600000 in
/-- `_prepareBaseRadix80` takes 1024 bytes at the free memory pointer and writes each of sixteen
weights in two words, a coefficient every 80 bits. -/
theorem fun_prepareBaseRadix80_spec {src : Word} {Q : List Word → Machine → Prop}
    (hf : 128 ≤ free m) (hf2 : free m < 2 ^ 64) (hs : 96 ≤ src.toNat ∧ src.toNat + 512 ≤ free m)
    (h : ∀ m', (∀ i, i < 16 → m'.load (m.load 64#256 + BitVec.ofNat 256 (64 * i)) = radLo (m.load (src + BitVec.ofNat 256 i <<< 5)) ∧
        m'.load (m.load 64#256 + BitVec.ofNat 256 (64 * i) + 32#256) = radHi (m.load (src + BitVec.ofNat 256 i <<< 5))) →
      m'.load 64#256 = m.load 64#256 + 1024#256 →
      (∀ k, ¬(64 ≤ k ∧ k < 96) → ¬(free m ≤ k ∧ k < free m + 1024) → m'.byte k = m.byte k) →
      Q [m.load 64#256] m') :
    SCall R env fun_prepareBaseRadix80 [src] m Q := by
  refine SCall.intro ?_
  simp only [fun_prepareBaseRadix80, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  rename_i t0 v1 h1 t1 v2 h2
  subst v1 v2
  have c := c64
  have hP : (m.load 64#256).toNat = free m := rfl
  have dA : ∀ j, j ≤ 16 → (m.load 64#256 + BitVec.ofNat 256 (64 * j)).toNat = free m + 64 * j :=
    fun j hj => by rw [toNat_addLit (by omega), hP]
  have dB : ∀ j, j < 16 → (m.load 64#256 + BitVec.ofNat 256 (64 * j) + 32#256).toNat = free m + 64 * j + 32 :=
    fun j hj => by rw [toNat_addLit (by rw [dA j (by omega)]; omega), dA j (by omega)]
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (i : ℕ) (w3 w4 : Word),
      l = [src, m.load 64#256, BitVec.ofNat 256 i, w3, w4] ∧ i ≤ 16 ∧
      (∀ j, j < i → m2.load (m.load 64#256 + BitVec.ofNat 256 (64 * j)) = radLo (m.load (src + BitVec.ofNat 256 j <<< 5)) ∧
        m2.load (m.load 64#256 + BitVec.ofNat 256 (64 * j) + 32#256) = radHi (m.load (src + BitVec.ofNat 256 j <<< 5))) ∧
      m2.load 64#256 = m.load 64#256 + 1024#256 ∧
      ∀ k, ¬(64 ≤ k ∧ k < 96) → ¬(free m ≤ k ∧ k < free m + 1024) → m2.byte k = m.byte k)
    ⟨0, 0#256, 0#256, rfl, Nat.zero_le _,
      fun j hj => absurd hj (Nat.not_lt_zero _), Machine.load_store _ _ _,
      fun k hk _ => Machine.byte_store_ne _ _ (by omega)⟩ ?_
  rintro l m2 ⟨i, w3, w4, rfl, hi16, hdone, h64, hframe⟩
  have hiN : (BitVec.ofNat 256 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  yul_run
  · yul_vars
    rename_i hge
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hiN,
      show (16#256 : Word).toNat = 16 from rfl] at hge
    have hi : i = 16 := by omega
    subst hi
    exact h m2 hdone h64 hframe
  yul_vars
  rename_i v3 v4 v2 hlt tf3 h3 h4 tf4 tf5 h2
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hiN,
    show (16#256 : Word).toNat = 16 from rfl] at hlt
  have hsrc := src_toNat (src := src) (i := i) (by omega) hlt
  have ha : m2.load (src + BitVec.ofNat 256 i <<< 5) = m.load (src + BitVec.ofNat 256 i <<< 5) :=
    load_kept fun k _ _ => hframe k (by omega) (by omega)
  rw [ha] at h3
  rw [ofNat_shl6] at h4
  subst v3 v4 v2
  rw [ofNat_succ]
  have e0 := dA i (by omega)
  have e1 := dB i hlt
  refine fun _ => ⟨i + 1, _, _, rfl, hlt, fun j hj => ?_, ?_, fun k h1 h2 => ?_⟩
  · by_cases hji : j < i
    · have f0 := dA j (by omega)
      have f1 := dB j (by omega)
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact hdone j hji
    · have e : j = i := by omega
      subst e
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store, Machine.load_store]
      exact ⟨rfl, rfl⟩
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
    exact h64
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
    exact hframe k h1 h2

end ZkEvm
