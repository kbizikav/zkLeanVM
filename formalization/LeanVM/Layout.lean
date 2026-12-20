module

public import LeanVM.Poly
public import LeanVMStatement.Verifier.Logup

@[expose] public section

/-!
# A table laid out in blocks

LogUp's fractions are one table: the memory's, the bytecode's, each bus's, one block after the
other, each block a power of two long at an offset that is a multiple of its length. The verifier
rebuilds the table's multilinear extension at a point from each block's extension at the point's
last coordinates, times `eqAtIndex` of the block's index on the first coordinates.

`seg pt n off T` is what the cells `off, off + 1, ...`, holding `T`, contribute to the value at
`pt` of the extension of a table of `2^n` cells. The whole table's value is its `seg` at offset 0
(`evalML_eq_seg`), `seg` splits along a concatenation (`seg_append`), and an aligned block's is
`eqAtIndex` times the block's own extension (`seg_block`).
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier

/-! ## The bits of an index in a block -/

theorem shiftRight_block_high {h s : ℕ} (hs : h ≤ s) (j : ℕ) {i : ℕ} (hi : i < 2 ^ h) :
    (j * 2 ^ h + i) >>> s = j >>> (s - h) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show s = h + (s - h) by omega, pow_add, ← Nat.div_div_eq_div_mul,
    show h + (s - h) - h = s - h by omega]
  congr 1
  rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hi, zero_add]

theorem shiftRight_block_low {h s : ℕ} (hs : s < h) (j i : ℕ) :
    ((j * 2 ^ h + i) >>> s) % 2 = (i >>> s) % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show h = (h - s - 1) + 1 + s by omega, pow_add, pow_succ, ← mul_assoc, add_comm,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), ← mul_assoc]
  omega

/-- The index `j 2^h + i` of cell `i` of block `j`: `eqAtIndex` on the first coordinates of the
block's index, times `eqAtIndex` on the last `h` of the cell's. -/
theorem eqAtIndex_block {pt : List EF} {h : ℕ} (hh : h ≤ pt.length) (j : ℕ) {i : ℕ}
    (hi : i < 2 ^ h) :
    eqAtIndex pt (j * 2 ^ h + i) pt.length
      = eqAtIndex pt j (pt.length - h) * eqAtIndex (lastN pt h) i h := by
  simp only [eqAtIndex, prod_eq]
  conv_lhs => rw [show pt.length = (pt.length - h) + h by omega, List.range_add, List.map_append,
    List.prod_append]
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
    have ha := List.mem_range.mp ha
    rw [shiftRight_block_high (by omega) j hi]
    rw [show pt.length - h + h - 1 - a - h = pt.length - h - 1 - a by omega]
  · rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
    have ha := List.mem_range.mp ha
    simp only [Function.comp_apply]
    rw [shiftRight_block_low (by omega) j i]
    rw [show pt.length - h + h - 1 - (pt.length - h + a) = h - 1 - a by omega]
    have hget : (lastN pt h).getD a 0 = pt.getD (pt.length - h + a) 0 := by
      simp [lastN, List.getD, List.getElem?_drop]
    rw [hget]

/-! ## Segments -/

/-- What the cells from `off`, holding `T`, contribute to the value at `pt` of the extension of
a table of `2^n` cells. -/
def seg (pt : List EF) (n : ℕ) : ℕ → List EF → EF
  | _, [] => 0
  | off, x :: xs => x * eqAtIndex pt off n + seg pt n (off + 1) xs

theorem seg_append (pt : List EF) (n : ℕ) : ∀ (A B : List EF) (off : ℕ),
    seg pt n off (A ++ B) = seg pt n off A + seg pt n (off + A.length) B
  | [], B, off => by simp [seg]
  | a :: A, B, off => by
    simp only [List.cons_append, seg, seg_append pt n A B (off + 1), List.length_cons]
    rw [show off + (A.length + 1) = off + 1 + A.length by omega]
    ring

theorem seg_replicate_zero (pt : List EF) (n : ℕ) : ∀ (k off : ℕ),
    seg pt n off (List.replicate k 0) = 0
  | 0, _ => rfl
  | k + 1, off => by simp [List.replicate_succ, seg, seg_replicate_zero pt n k]

/-- Inside block `j`: the block's index on the first coordinates, the cells on the last. -/
theorem seg_in_block {pt : List EF} {h : ℕ} (hh : h ≤ pt.length) (j : ℕ) :
    ∀ (B : List EF) (off : ℕ), off + B.length ≤ 2 ^ h →
      seg pt pt.length (j * 2 ^ h + off) B
        = eqAtIndex pt j (pt.length - h) * seg (lastN pt h) h off B
  | [], _, _ => by simp [seg]
  | x :: B, off, hlen => by
    simp only [List.length_cons] at hlen
    simp only [seg]
    rw [eqAtIndex_block hh j (by omega : off < 2 ^ h), add_assoc,
      seg_in_block hh j B (off + 1) (by omega)]
    ring

/-- **A table's value is its segment at offset 0**: the sum of its cells against `eqAtIndex`. -/
theorem evalML_eq_seg : ∀ (pt T : List EF), T.length = 2 ^ pt.length →
    evalMultilinearByEvals T pt = seg pt pt.length 0 T
  | [], T, hT => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hT)
    simp [evalML_nil, seg, eqAtIndex, prod_eq]
  | p :: rest, T, hT => by
    have h2 : T.length = 2 * 2 ^ rest.length := by
      rw [hT, List.length_cons, pow_succ, mul_comm]
    have hlo : (T.take (2 ^ rest.length)).length = 2 ^ rest.length := by
      rw [List.length_take]; omega
    have hhi : (T.drop (2 ^ rest.length)).length = 2 ^ rest.length := by
      rw [List.length_drop]; omega
    have hlast : lastN (p :: rest) rest.length = rest := by simp [lastN]
    have h0 := seg_in_block (pt := p :: rest) (h := rest.length) (by simp) 0
      (T.take (2 ^ rest.length)) 0 (by omega)
    have h1 := seg_in_block (pt := p :: rest) (h := rest.length) (by simp) 1
      (T.drop (2 ^ rest.length)) 0 (by omega)
    rw [hlast] at h0 h1
    have e0 : eqAtIndex (p :: rest) 0 ((p :: rest).length - rest.length) = 1 - p := by
      simp [eqAtIndex, prod_eq]
    have e1 : eqAtIndex (p :: rest) 1 ((p :: rest).length - rest.length) = p := by
      simp [eqAtIndex, prod_eq]
    rw [e0] at h0
    rw [e1] at h1
    simp only [zero_mul, one_mul, add_zero] at h0 h1
    conv_lhs => rw [← List.take_append_drop (2 ^ rest.length) T]
    rw [evalML_append p rest _ _ hlo hhi, evalML_eq_seg rest _ hlo, evalML_eq_seg rest _ hhi]
    conv_rhs => rw [← List.take_append_drop (2 ^ rest.length) T]
    rw [seg_append, hlo, zero_add, h0, h1]

/-- **An aligned block**: `eqAtIndex` of its index, times its own extension at the point's last
coordinates. -/
theorem seg_block {pt : List EF} {h : ℕ} (hh : h ≤ pt.length) (j : ℕ) {B : List EF}
    (hB : B.length = 2 ^ h) :
    seg pt pt.length (j * 2 ^ h) B
      = eqAtIndex pt j (pt.length - h) * evalMultilinearByEvals B (lastN pt h) := by
  have hlen : (lastN pt h).length = h := by simp [lastN]; omega
  have := seg_in_block hh j B 0 (by omega)
  rw [add_zero] at this
  rw [this, evalML_eq_seg (lastN pt h) B (by rw [hlen]; exact hB), hlen]

/-- The same, the offset a multiple of the block's length. -/
theorem seg_block' {pt : List EF} {h : ℕ} (hh : h ≤ pt.length) {off : ℕ} (hoff : 2 ^ h ∣ off)
    {B : List EF} (hB : B.length = 2 ^ h) :
    seg pt pt.length off B
      = eqAtIndex pt (off >>> h) (pt.length - h) * evalMultilinearByEvals B (lastN pt h) := by
  obtain ⟨j, rfl⟩ := hoff
  rw [mul_comm, seg_block hh j hB, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (Nat.two_pow_pos h)]

/-! ## Zeros then ones -/

theorem evalML_replicate_zero (pt : List EF) :
    evalMultilinearByEvals (List.replicate (2 ^ pt.length) 0) pt = 0 := by
  rw [evalML_eq_seg pt _ (by simp), seg_replicate_zero]

theorem mleOfZerosThenOnes_zero (pt : List EF) : mleOfZerosThenOnes 0 pt = 1 := by
  cases pt <;> simp [mleOfZerosThenOnes]

/-- `mleOfZerosThenOnes` is the extension of `z` zeros then ones. -/
theorem evalML_zerosThenOnes : ∀ (pt : List EF) (z : ℕ), z ≤ 2 ^ pt.length →
    evalMultilinearByEvals (List.replicate z 0 ++ List.replicate (2 ^ pt.length - z) 1) pt
      = mleOfZerosThenOnes z pt
  | [], z, hz => by
    simp only [List.length_nil, pow_zero] at hz
    obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    · simp [evalML_nil, mleOfZerosThenOnes]
    · simp [evalML_nil, mleOfZerosThenOnes]
  | p :: tail, z, hz => by
    have hpow : 2 ^ (p :: tail).length = 2 ^ tail.length + 2 ^ tail.length := by
      rw [List.length_cons, pow_succ]; omega
    rw [hpow] at hz ⊢
    have hones : evalMultilinearByEvals (List.replicate (2 ^ tail.length) 1) tail = 1 := by
      have := evalML_zerosThenOnes tail 0 (Nat.zero_le _)
      simpa [mleOfZerosThenOnes_zero] using this
    unfold mleOfZerosThenOnes
    by_cases h0 : z = 0
    · subst h0
      simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, ↓reduceIte, List.replicate_add]
      rw [evalML_append p tail _ _ (by simp) (by simp), hones]
      ring
    by_cases hfull : 2 * 2 ^ tail.length ≤ z
    · obtain rfl : z = 2 ^ tail.length + 2 ^ tail.length := by omega
      simp only [h0, hfull, ↓reduceIte, Nat.sub_self, List.replicate_zero, List.append_nil,
        List.replicate_add]
      rw [evalML_append p tail _ _ (by simp) (by simp), evalML_replicate_zero]
      ring
    by_cases hlow : z < 2 ^ tail.length
    · simp only [h0, hfull, hlow, ↓reduceIte]
      rw [show 2 ^ tail.length + 2 ^ tail.length - z = (2 ^ tail.length - z) + 2 ^ tail.length by
        omega, List.replicate_add, ← List.append_assoc,
        evalML_append p tail _ _ (by simp; omega) (by simp), hones,
        evalML_zerosThenOnes tail z (by omega)]
      ring
    · simp only [h0, hfull, hlow, ↓reduceIte]
      rw [show z = 2 ^ tail.length + (z - 2 ^ tail.length) by omega, List.replicate_add,
        List.append_assoc,
        show 2 ^ tail.length + 2 ^ tail.length - (2 ^ tail.length + (z - 2 ^ tail.length))
          = 2 ^ tail.length - (z - 2 ^ tail.length) by omega,
        evalML_append p tail _ _ (by simp) (by simp; omega), evalML_replicate_zero,
        evalML_zerosThenOnes tail (z - 2 ^ tail.length) (by omega)]
      rw [show 2 ^ tail.length + (z - 2 ^ tail.length) - 2 ^ tail.length = z - 2 ^ tail.length by
        omega]
      ring

/-! ## Tables given row by row -/

theorem evalML_ones (pt : List EF) :
    evalMultilinearByEvals (List.replicate (2 ^ pt.length) 1) pt = 1 := by
  have := evalML_zerosThenOnes pt 0 (Nat.zero_le _)
  simpa [mleOfZerosThenOnes_zero] using this

/-- A table whose rows are a constant plus a combination of other tables' rows: its extension is
the same combination of theirs. -/
theorem evalML_rows (pt : List EF) (κ s : EF) : ∀ (zs : List (EF × EF × List EF)),
    (∀ x ∈ zs, x.2.2.length = 2 ^ pt.length) →
    evalMultilinearByEvals ((List.range (2 ^ pt.length)).map fun row =>
        κ + s * (zs.map fun x => x.1 * x.2.2.getD row 0).sum) pt
      = κ + s * (zs.map fun x => x.1 * evalMultilinearByEvals x.2.2 pt).sum
  | [], _ => by
    have hlist : ((List.range (2 ^ pt.length)).map fun _ : ℕ => κ)
        = List.zipWith (fun a b => κ * a + 0 * b) (List.replicate (2 ^ pt.length) 1)
            (List.replicate (2 ^ pt.length) 1) := by
      apply List.ext_getElem <;> simp
    simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
    rw [hlist, evalML_zipWith _ _ _ _ _ (by simp), evalML_ones]
    ring
  | x :: zs, h => by
    have hT := h x (by simp)
    have ih := evalML_rows pt κ s zs (fun y hy => h y (by simp [hy]))
    have hlist : ((List.range (2 ^ pt.length)).map fun row =>
          κ + s * (((x :: zs).map fun x => x.1 * x.2.2.getD row 0).sum))
        = List.zipWith (fun a b => 1 * a + (s * x.1) * b)
            ((List.range (2 ^ pt.length)).map fun row =>
              κ + s * (zs.map fun x => x.1 * x.2.2.getD row 0).sum) x.2.2 := by
      apply List.ext_getElem
      · simp [hT]
      · intro i h₁ h₂
        have hi : i < x.2.2.length := by rw [hT]; simpa using h₁
        have hget : x.2.2.getD i 0 = x.2.2[i] := by simp [List.getD, hi]
        simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, List.map_cons,
          List.sum_cons, hget]
        ring
    rw [hlist, evalML_zipWith _ _ _ _ _ (by simp [hT]), ih]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem dotProduct_add' {α : Type} (v : α → EF) : ∀ (b : List EF) (data : List (EF × α)),
    Verifier.dotProduct b (data.map fun d => d.1 + v d.2)
      = Verifier.dotProduct b (data.map (·.1))
        + ((List.zip b data).map fun x => x.1 * v x.2.2).sum := by
  intro b
  induction b with
  | nil => intro data; simp [Verifier.dotProduct, sum_eq]
  | cons x b ih =>
    intro data
    cases data with
    | nil => simp [Verifier.dotProduct, sum_eq]
    | cons d data =>
      have := ih data
      simp only [Verifier.dotProduct, sum_eq, List.map_cons, List.zipWith_cons_cons,
        List.sum_cons, List.zip_cons_cons] at this ⊢
      rw [this]
      ring

/-- **A table of denominators**, row by row `gamma` less the fingerprint of a tuple whose
entries are a constant plus a table's row: its extension is `gamma` less the fingerprint of the
tuple of the tables' extensions. -/
theorem evalML_fp (gamma ds : EF) (betaEq pt : List EF) (data : List (EF × List EF))
    (hlen : ∀ d ∈ data, d.2.length = 2 ^ pt.length) :
    evalMultilinearByEvals ((List.range (2 ^ pt.length)).map fun row =>
        gamma - fingerPrint ds (data.map fun d => d.1 + d.2.getD row 0) betaEq) pt
      = gamma - fingerPrint ds (data.map fun d => d.1 + evalMultilinearByEvals d.2 pt) betaEq := by
  have hrow : (fun row : ℕ =>
        gamma - fingerPrint ds (data.map fun d => d.1 + d.2.getD row 0) betaEq)
      = fun row => (gamma - (Verifier.dotProduct betaEq (data.map (·.1)) + betaEq.getLastD 0 * ds))
        + (-1) * ((List.zip betaEq data).map fun x => x.1 * x.2.2.getD row 0).sum := by
    funext row
    rw [fingerPrint, dotProduct_add' (fun T : List EF => T.getD row 0)]
    ring
  rw [hrow, evalML_rows pt _ _ _ (fun x hx => hlen x.2 (List.of_mem_zip hx).2), fingerPrint,
    dotProduct_add' (fun T : List EF => evalMultilinearByEvals T pt)]
  ring

theorem ofBase_natToF_add (a b : ℕ) :
    EF.ofBase (natToF (a + b)) = EF.ofBase (natToF a) + EF.ofBase (natToF b) := by
  rw [natToF_eq, natToF_eq, natToF_eq, Nat.cast_add]
  exact map_add ofBaseHom _ _

theorem mleOfIndex_cons (p : EF) (rest : List EF) :
    mleOfIndex (p :: rest) = p * EF.ofBase (natToF (2 ^ rest.length)) + mleOfIndex rest := by
  simp only [mleOfIndex, sum_eq, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.sum_cons, List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.mp hi
  simp only [Function.comp_apply, List.getD_cons_succ]
  rw [show rest.length + 1 - 1 - (i + 1) = rest.length - 1 - i by omega]

/-- `mleOfIndex` is the extension of the table of the indices. -/
theorem evalML_index : ∀ pt : List EF,
    evalMultilinearByEvals ((List.range (2 ^ pt.length)).map fun i => EF.ofBase (natToF i)) pt
      = mleOfIndex pt
  | [] => by
    simp only [List.length_nil, pow_zero, List.range_one, List.map_cons, List.map_nil, evalML_nil,
      mleOfIndex, List.range_zero, sum_eq, List.sum_nil]
    rfl
  | p :: rest => by
    have ih := evalML_index rest
    have hsplit : (List.range (2 ^ (p :: rest).length)).map (fun i => EF.ofBase (natToF i))
        = ((List.range (2 ^ rest.length)).map fun i => EF.ofBase (natToF i))
          ++ ((List.range (2 ^ rest.length)).map fun row => EF.ofBase (natToF (2 ^ rest.length))
            + 1 * ([((1 : EF), ((0 : EF),
                (List.range (2 ^ rest.length)).map fun i => EF.ofBase (natToF i)))].map
              fun x => x.1 * x.2.2.getD row 0).sum) := by
      rw [List.length_cons, pow_succ, mul_two, List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.mp hi
      simp [List.getD, hi, ofBase_natToF_add]
    rw [hsplit, evalML_append p rest _ _ (by simp) (by simp), evalML_rows rest _ _ _ (by simp), ih]
    rw [mleOfIndex_cons]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [ih]
    ring

/-! ## A table of tables -/

theorem foldPairs_drop (r : EF) : ∀ (j : ℕ) (T : List EF),
    foldPairs r (T.drop (2 * j)) = (foldPairs r T).drop j
  | 0, T => by simp
  | j + 1, [] => by simp [foldPairs]
  | j + 1, [_] => by rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]; simp [foldPairs]
  | j + 1, a :: b :: T => by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [List.drop_succ_cons, foldPairs]
    exact foldPairs_drop r j T

theorem foldPairs_take (r : EF) : ∀ (j : ℕ) (T : List EF),
    foldPairs r (T.take (2 * j)) = (foldPairs r T).take j
  | 0, T => by simp [foldPairs]
  | j + 1, [] => by simp [foldPairs]
  | j + 1, [_] => by rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]; simp [foldPairs]
  | j + 1, a :: b :: T => by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [List.take_succ_cons, foldPairs, foldPairs_take r j T]

/-- A table of `2^(|pt| + |q|)` cells is a table of `2^|pt|` tables of `2^|q|` cells: its
extension at `pt ++ q` is, at `pt`, the extension of the table of their extensions at `q`. -/
theorem evalML_split (pt : List EF) : ∀ (q T : List EF), T.length = 2 ^ (pt.length + q.length) →
    evalMultilinearByEvals T (pt ++ q)
      = evalMultilinearByEvals ((List.range (2 ^ pt.length)).map fun row =>
          evalMultilinearByEvals ((T.drop (row * 2 ^ q.length)).take (2 ^ q.length)) q) pt := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro T hT
    have hlist : ((List.range (2 ^ pt.length)).map fun row =>
        evalMultilinearByEvals ((T.drop (row * 2 ^ ([] : List EF).length)).take
          (2 ^ ([] : List EF).length)) []) = T := by
      apply List.ext_getElem
      · simpa using hT.symm
      · intro i h₁ h₂
        simp [evalML_nil, List.take_one, List.head?_drop, List.getElem?_eq_getElem h₂]
    rw [hlist, List.append_nil]
  | append_singleton q r ih =>
    intro T hT
    have hlenT : T.length = 2 * 2 ^ (pt.length + q.length) := by
      rw [hT, List.length_append, List.length_singleton, ← add_assoc, pow_succ, mul_comm]
    rw [← List.append_assoc, evalML_snoc, ih (foldPairs r T) (by rw [length_foldPairs]; omega)]
    congr 1
    refine List.map_congr_left fun row _ => ?_
    rw [List.length_append, List.length_singleton, evalML_snoc,
      show row * 2 ^ (q.length + 1) = 2 * (row * 2 ^ q.length) by ring,
      show 2 ^ (q.length + 1) = 2 * 2 ^ q.length by ring, foldPairs_take, foldPairs_drop]

theorem dotProduct_flatMap (r : EF) : ∀ (L T : List EF), T.length % 2 = 0 →
    Verifier.dotProduct (L.flatMap fun v => [v * (1 - r), v * r]) T
      = Verifier.dotProduct L (foldPairs r T)
  | [], T, _ => by simp [Verifier.dotProduct, sum_eq]
  | v :: L, [], _ => by simp [Verifier.dotProduct, sum_eq, foldPairs]
  | v :: L, [_], h => by simp at h
  | v :: L, a :: b :: T, h => by
    have ih := dotProduct_flatMap r L T (by simp only [List.length_cons] at h; omega)
    simp only [Verifier.dotProduct, sum_eq, List.flatMap_cons, List.cons_append, List.nil_append,
      List.zipWith_cons_cons, List.sum_cons, foldPairs] at ih ⊢
    rw [ih]
    ring

/-- The `eq` table against a table is the table's extension. -/
theorem dotProduct_evalEq : ∀ (q T : List EF), T.length = 2 ^ q.length →
    Verifier.dotProduct (evalEq q) T = evalMultilinearByEvals T q := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro T hT
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hT)
    simp [evalEq, Verifier.dotProduct, sum_eq, evalML_nil]
  | append_singleton q r ih =>
    intro T hT
    have hlenT : T.length = 2 * 2 ^ q.length := by
      rw [hT, List.length_append, List.length_singleton, pow_succ, mul_comm]
    have heq : evalEq (q ++ [r]) = (evalEq q).flatMap fun v => [v * (1 - r), v * r] := by
      simp [evalEq, List.foldl_append]
    rw [heq, dotProduct_flatMap r _ T (by omega), ih _ (by rw [length_foldPairs]; omega),
      evalML_snoc]

end LeanVM
