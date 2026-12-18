module

public import ZkEvm.Fold
public import ZkEvm.TableDot

@[expose] public section

/-!
# Leaf folding over extension-field rows

The verifier unrolls sixteen extension-field products. It accumulates the low halves,
the high halves and their sums modulo `2^255 + 2^102 - 1`, then reconstructs five coefficients.
A row of width 32 uses two such groups.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- A sum with a product, both by the modulus `2^255 + 2^102 - 1`, as the machine computes
them. -/
def amN (c x y : Word) : Word :=
  if 57896044618658097711785492504343953926634992337890884420641709609943377641471#256 = 0 then 0
  else BitVec.ofNat 256 ((c.toNat +
    (if 57896044618658097711785492504343953926634992337890884420641709609943377641471#256 = 0 then 0 else BitVec.ofNat 256 (x.toNat * y.toNat % (57896044618658097711785492504343953926634992337890884420641709609943377641471#256).toNat)).toNat) % (57896044618658097711785492504343953926634992337890884420641709609943377641471#256).toNat)

/-- `accumulate`, of an extension element: the three sums take the products of its low halves,
of its high halves, and of their sums with the weight's three words. -/
theorem usr_accumulate_spec {v w a b c : Word} {Q : List Word → Machine → Prop}
    (h : ∀ a' b' c', a' = amN a (rowLo v) (m.load w) → b' = amN b (rowHi v) (m.load (w + 32#256)) →
      c' = amN c (rowLo v + rowHi v) (m.load (w + 64#256)) → Q [a', b', c'] m) :
    SCall R env usr_accumulate [v, w, a, b, c] m Q := by
  refine SCall.intro ?_
  simp only [usr_accumulate, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  rename_i u lo hi a' b' c' hu hlo hhi _ ha _ hb _ hc
  subst u lo hi
  exact h a' b' c' ha hb hc

/-- The low halves of the sixteen elements of a row in the call's data. -/
def xLo (cd : Array UInt8) (src : Word) : ℕ → Word
  | 0 => rowLo (wordOfBytes (readBytes cd src.toNat 32))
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
  | 0 => rowHi (wordOfBytes (readBytes cd src.toNat 32))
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

/-- The three sums over sixteen extension elements, followed by digit recombination. -/
def extDot (cd : Array UInt8) (m : Machine) (src ptr : Word) : Word :=
  extOut (addB (accN (xLo cd src) (wLoAt m ptr) 16))
    (addB (accN (xHi cd src) (wHiAt m ptr) 16))
    (addB (accN (fun k => xLo cd src k + xHi cd src k) (wMixAt m ptr) 16))

set_option maxHeartbeats 8000000 in
/-- The unrolled sixteen-term extension dot product in the optimized verifier. -/
theorem fun_evaluateFinalRow16_spec (henv : env.self.funs = funs) {row off ptr : Word}
    {Q : List Word → Machine → Prop} (h : Q [extDot env.calldata m (row + off) ptr] m) :
    SCall R env fun_evaluateFinalRow16 [row, off, ptr] m Q := by
  refine SCall.intro ?_
  simp only [fun_evaluateFinalRow16, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  -- The first product is inlined. The following fifteen use the shared accumulator.
  iterate 15
    refine usr_accumulate_spec fun a b c ha hb hc => ?_
    intro l' hl'
    simp only [setList, Option.some.injEq] at hl'
    subst hl'
    yul_run using henv
  rename_i lo hlo hi hhi mix hmix d0 hd0 d1 hd1 d2 hd2 d3 hd3 d4 hd4 wr hwr
  yul_vars
  have elo : lo = addB (accN (xLo env.calldata (row + off)) (wLoAt m ptr) 16) := by
    simp only [accN, xLo, wLoAt, *]
    rfl
  have ehi : hi = addB (accN (xHi env.calldata (row + off)) (wHiAt m ptr) 16) := by
    simp only [accN, xHi, wHiAt, *]
    rfl
  have emix : mix = addB (accN (fun k => xLo env.calldata (row + off) k +
      xHi env.calldata (row + off) k) (wMixAt m ptr) 16) := by
    simp only [accN, xLo, xHi, wMixAt, *]
    rfl
  rw [extDot, ← elo, ← ehi, ← emix] at h
  subst wr d0 d1 d2 d3 d4
  exact h

/-- The 16-element extension branch checks the entire row, then returns its three-sum result. -/
theorem fun_foldLeaf_ext16_spec (henv : env.self.funs = funs) {row len off point ptr : Word}
    {Q : List Word → Machine → Prop}
    (h : off.toNat ≤ len.toNat → 320 ≤ len.toNat - off.toNat →
      Q [extDot env.calldata m (row + off) ptr] m) :
    SCall R env fun_foldLeaf [row, len, off, 16#256, point, ptr] m Q := by
  refine SCall.intro ?_
  refine fold_width (w := 16) rfl ?_
  refine SExecs.append (a := foldGuard 7 320) (b := (yesAt fun_foldLeaf.body 0).drop 3) ?_
  refine foldGuard_spec (by decide) (show 7 < 23 by decide) (by decide) fun ok hle hneed => ?_
  rw [andThen_next]
  yul_run using henv
  refine fun_evaluateFinalRow16_spec henv ?_
  intro y hy
  yul_run
  subst y
  exact h hle hneed

/-- Each half of a 32-element extension leaf is evaluated with its own sixteen weights. -/
theorem fun_foldLeaf_ext32_spec (henv : env.self.funs = funs) {row len off point ptr : Word}
    {Q : List Word → Machine → Prop}
    (h : off.toNat ≤ len.toNat → 640 ≤ len.toNat - off.toNat →
      Q [addW (extDot env.calldata m (row + off) ptr)
        (extDot env.calldata m (row + (off + 320#256)) (ptr + 1536#256))] m) :
    SCall R env fun_foldLeaf [row, len, off, 32#256, point, ptr] m Q := by
  refine SCall.intro ?_
  refine skip_width (w := 16) (show (32#256 : Word) ≠ 16#256 by decide) ?_
  refine fold_width (w := 32) rfl ?_
  refine SExecs.append (a := foldGuard 8 640) (b := (yesAt fun_foldLeaf.body 1).drop 3) ?_
  refine foldGuard_spec (by decide) (show 8 < 23 by decide) (by decide) fun ok hle hneed => ?_
  rw [andThen_next]
  yul_run using henv
  refine fun_evaluateFinalRow16_spec henv ?_
  intro y hy
  yul_run using henv
  refine fun_evaluateFinalRow16_spec henv ?_
  yul_run using henv
  refine fun_add_b_spec ?_
  intro z hz
  yul_run
  subst y
  subst_vars
  exact h hle hneed

end ZkEvm
