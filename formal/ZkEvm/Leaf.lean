module

public import ZkEvm.BaseLeaf
public import ZkEvm.ExtensionDot
public import ZkLeanVM.Terminal.Whir

@[expose] public section

/-! The two extension-field folding branches of the optimized WHIR verifier. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

/-- The extension element whose five coefficients are at byte `q` of the call's data. -/
def extAtBE (cd : Array UInt8) (q : ℕ) : EF :=
  ⟨(u32be cd (q + 4 * 0) : ℕ), (u32be cd (q + 4 * 1) : ℕ), (u32be cd (q + 4 * 2) : ℕ),
    (u32be cd (q + 4 * 3) : ℕ), (u32be cd (q + 4 * 4) : ℕ)⟩

/-- A row of `n` extension elements at byte `p` of the call's data. -/
def extRow (cd : Array UInt8) (p n : ℕ) : List EF :=
  (List.range n).map fun j => extAtBE cd (p + 20 * j)

theorem ln_cd (cd : Array UInt8) (q i : ℕ) (hi : i < 5) :
    ln (wordOfBytes (readBytes cd q 32)) i = u32be cd (q + 4 * i) := by
  have h := lane_be cd q (t := i) (by omega)
  unfold ln
  rw [← h, show 224 - 32 * i = 32 * (7 - i) from by omega]

theorem lane_cd (cd : Array UInt8) (q : ℕ) : laneEF (wordOfBytes (readBytes cd q 32)) = extAtBE cd q := by
  simp only [laneEF, extAtBE, ln_cd cd q 0 (by norm_num), ln_cd cd q 1 (by norm_num),
    ln_cd cd q 2 (by norm_num), ln_cd cd q 3 (by norm_num), ln_cd cd q 4 (by norm_num)]

theorem cdRow_lane (cd : Array UInt8) (src : Word) (hs : src.toNat + 320 ≤ 2 ^ 256) :
    ∀ j, j < 16 → laneEF (cdRow cd src j) = extAtBE cd (src.toNat + 20 * j)
  | 0, _ => lane_cd cd _
  | 1, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 2, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 3, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 4, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 5, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 6, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 7, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 8, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 9, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 10, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 11, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 12, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 13, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 14, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | 15, _ => by simp only [cdRow]; rw [toNat_addLit (by omega)]; exact lane_cd cd _
  | j + 16, h => absurd h (by omega)

def RowW (m : Machine) (ptr : Word) (w : ℕ → EF) : Prop :=
  ∀ j, j < 16 → wLoAt m ptr j = rowLo (packed (w j)) ∧
    wHiAt m ptr j = rowHi (packed (w j)) ∧
    wMixAt m ptr j = rowLo (packed (w j)) + rowHi (packed (w j))

theorem shl5 (i : ℕ) : (BitVec.ofNat 256 i <<< 5 : Word) = BitVec.ofNat 256 (32 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The weights from the four-coordinate table have the order used by
the verifier. The three words at each index feed the three accumulators. -/
theorem rowW_of {m1 m2 : Machine} {src ptr : Word} {p0 p1 p2 p3 : EF}
    (hsrc : ∀ i, i < 16 → m1.load (src + BitVec.ofNat 256 (32 * i)) =
      (dim4W (packed p0) (packed p1) (packed p2) (packed p3)).getD i 0)
    (hrow : ∀ i, i < 16 →
      m2.load (ptr + BitVec.ofNat 256 (96 * i)) = rowLo (m1.load (src + BitVec.ofNat 256 i <<< 5)) ∧
      m2.load (ptr + BitVec.ofNat 256 (96 * i) + 32#256) =
        rowHi (m1.load (src + BitVec.ofNat 256 i <<< 5)) ∧
      m2.load (ptr + BitVec.ofNat 256 (96 * i) + 64#256) =
        rowLo (m1.load (src + BitVec.ofNat 256 i <<< 5)) +
          rowHi (m1.load (src + BitVec.ofNat 256 i <<< 5))) :
    RowW m2 ptr (eqWeight [p0, p1, p2, p3]) := by
  intro j hj
  have h := hrow j hj
  rw [shl5, hsrc j hj, dim4_weight] at h
  interval_cases j <;> simpa only [wLoAt, wHiAt, wMixAt, Nat.reduceMul, BitVec.add_zero] using h

theorem extDot_eq {cd : Array UInt8} {m : Machine} {src ptr : Word} {w : ℕ → EF}
    (hw : RowW m ptr w) (hs : src.toNat + 320 ≤ 2 ^ 256) :
    extDot cd m src ptr = packed (∑ j ∈ Finset.range 16, extAtBE cd (src.toNat + 20 * j) * w j) := by
  rw [fold16_ext_packed cd src ptr m (w := w) (fun j hj => (hw j hj).1)
    (fun j hj => (hw j hj).2.1) (fun j hj => (hw j hj).2.2)]
  exact congrArg packed (Finset.sum_congr rfl fun j hj => by
    rw [cdRow_lane cd src hs j (Finset.mem_range.mp hj)])

theorem extRow_eval (cd : Array UInt8) (p : ℕ) (q : List EF) :
    evalMultilinearByEvals (extRow cd p (2 ^ q.length)) q =
      ∑ j ∈ Finset.range (2 ^ q.length), extAtBE cd (p + 20 * j) * eqWeight q j := by
  rw [extRow, ← dotProduct_evalEq q _ (by simp), ← Logup.length_evalEq q]
  exact (scalar_dot _ (fun i => extAtBE cd (p + 20 * i))).symm

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

theorem fun_foldLeaf_ext16 (henv : env.self.funs = funs) {q : List EF}
    {row len off point ptr : Word} {Q : List Word → Machine → Prop} (hq : q.length = 4)
    (hw : RowW m ptr (eqWeight q)) (hspan : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat ≤ len.toNat → 320 ≤ len.toNat - off.toNat →
      Q [packed (evalMultilinearByEvals (extRow env.calldata (row.toNat + off.toNat) 16) q)] m) :
    SCall R env fun_foldLeaf [row, len, off, 16#256, point, ptr] m Q := by
  refine fun_foldLeaf_ext16_spec henv fun lo size => ?_
  have he := extRow_eval env.calldata (row.toNat + off.toNat) q
  rw [hq, show (2 : ℕ) ^ 4 = 16 from rfl] at he
  have add : (row + off).toNat = row.toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [extDot_eq hw (by omega), add, ← he]
  exact h lo size

/-- The optimized 32-element branch uses disjoint weight arrays for its
two halves. Both arrays include the first coordinate's weight. -/
theorem fun_foldLeaf_ext32 (henv : env.self.funs = funs) {q : List EF}
    {row len off point ptr : Word} {Q : List Word → Machine → Prop} (hq : q.length = 5)
    (hw : RowW m ptr (eqWeight q))
    (hw' : RowW m (ptr + 1536#256) (fun i => eqWeight q (16 + i)))
    (hspan : row.toNat + len.toNat < 2 ^ 256)
    (h : off.toNat ≤ len.toNat → 640 ≤ len.toNat - off.toNat →
      Q [packed (evalMultilinearByEvals (extRow env.calldata (row.toNat + off.toNat) 32) q)] m) :
    SCall R env fun_foldLeaf [row, len, off, 32#256, point, ptr] m Q := by
  refine fun_foldLeaf_ext32_spec henv fun lo size => ?_
  have he := extRow_eval env.calldata (row.toNat + off.toNat) q
  rw [hq, show (2 : ℕ) ^ 5 = 16 + 16 from rfl, Finset.sum_range_add] at he
  have add : (row + off).toNat = row.toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have next : (row + (off + 320#256)).toNat = row.toNat + off.toNat + 320 := by
    rw [← add_assoc, toNat_addLit (by omega), add]
  rw [extDot_eq hw (by omega), extDot_eq hw' (by omega), add, next, addW_packed]
  simp only [Nat.mul_add, Nat.reduceMul, ← Nat.add_assoc] at he
  rw [← he]
  exact h lo size

end ZkEvm
