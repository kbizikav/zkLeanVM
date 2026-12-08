module

public import ZkLeanVM.Vm.PoseidonStep

@[expose] public section

/-!
# An extension operation

The row of an extension operation is a step of the VM (`ext_step`). The group of rows that
answers it holds, row by row, the terms of the operation's elements and what is accumulated from
the row to the group's end (`ext_row`), so the first row's accumulator is the operation's value
(`ext_group`), and it is the extension element at the result.

An extension element is five base-field cells; the table's constraints are on these coordinates
(`coords`), and their product (`quinticMul`) is the extension's (`quinticMul_coords`).
-/

namespace ZkLeanVM.Vm

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup

/-! ## An extension element's coordinates -/

/-- The five coordinates of an extension element, each in the extension. -/
def coords (X : EF) : List EF :=
  [EF.ofBase X.c0, EF.ofBase X.c1, EF.ofBase X.c2, EF.ofBase X.c3, EF.ofBase X.c4]

theorem coords_ext {X Y : EF} (h : ∀ k < 5, (coords X).getD k 0 = (coords Y).getD k 0) :
    X = Y := by
  have h0 : EF.ofBase X.c0 = EF.ofBase Y.c0 := h 0 (by norm_num)
  have h1 : EF.ofBase X.c1 = EF.ofBase Y.c1 := h 1 (by norm_num)
  have h2 : EF.ofBase X.c2 = EF.ofBase Y.c2 := h 2 (by norm_num)
  have h3 : EF.ofBase X.c3 = EF.ofBase Y.c3 := h 3 (by norm_num)
  have h4 : EF.ofBase X.c4 = EF.ofBase Y.c4 := h 4 (by norm_num)
  cases X
  cases Y
  simp only [EF.mk.injEq]
  exact ⟨of_cast h0, of_cast h1, of_cast h2, of_cast h3, of_cast h4⟩

/-- **The product of the coordinates is the extension's product.** -/
theorem quinticMul_coords (X Y : EF) : quinticMul (coords X) (coords Y) = coords (X * Y) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := X
  obtain ⟨b0, b1, b2, b3, b4⟩ := Y
  have hm : (EF.mk a0 a1 a2 a3 a4 * EF.mk b0 b1 b2 b3 b4 : EF)
      = ⟨a0 * b0 + (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) - a4 * b4,
        a0 * b1 + a1 * b0 + (a2 * b4 + a3 * b3 + a4 * b2),
        a0 * b2 + a1 * b1 + a2 * b0 - (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1)
          + (a3 * b4 + a4 * b3) + a4 * b4,
        a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 - (a2 * b4 + a3 * b3 + a4 * b2) + a4 * b4,
        a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 - (a3 * b4 + a4 * b3)⟩ := rfl
  rw [hm]
  simp only [quinticMul, coords, List.getD_cons_zero, List.getD_cons_succ, ofBase_add,
    ofBase_mul, ofBase_sub]

theorem coords_getD_add (X Y : EF) (k : ℕ) :
    (coords (X + Y)).getD k 0 = (coords X).getD k 0 + (coords Y).getD k 0 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := X
  obtain ⟨b0, b1, b2, b3, b4⟩ := Y
  have hm : (EF.mk a0 a1 a2 a3 a4 + EF.mk b0 b1 b2 b3 b4 : EF)
      = ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4⟩ := rfl
  rw [hm]
  rcases k with _ | _ | _ | _ | _ | k <;> simp [coords]

theorem coords_getD_sub (X Y : EF) (k : ℕ) :
    (coords (X - Y)).getD k 0 = (coords X).getD k 0 - (coords Y).getD k 0 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := X
  obtain ⟨b0, b1, b2, b3, b4⟩ := Y
  have hm : (EF.mk a0 a1 a2 a3 a4 - EF.mk b0 b1 b2 b3 b4 : EF)
      = ⟨a0 - b0, a1 - b1, a2 - b2, a3 - b3, a4 - b4⟩ := rfl
  rw [hm]
  rcases k with _ | _ | _ | _ | _ | k <;> simp [coords]

theorem coords_getD_one (k : ℕ) : (coords 1).getD k 0 = if k = 0 then 1 else 0 := by
  rcases k with _ | _ | _ | _ | _ | k <;> rfl

theorem coords_getD_ofBase (a : F) (k : ℕ) :
    (coords (EF.ofBase a)).getD k 0 = if k = 0 then EF.ofBase a else 0 := by
  rcases k with _ | _ | _ | _ | _ | k <;> rfl

theorem getD_map_range {G : ℕ → EF} {n k : ℕ} (hk : k < n) :
    ((List.range n).map G).getD k 0 = G k := by
  simp [List.getD, hk]

/-- A list of five entries that are an element's coordinates. -/
theorem map_range_eq_coords {G : ℕ → EF} {Z : EF} (h : ∀ k < 5, G k = (coords Z).getD k 0) :
    (List.range 5).map G = coords Z := by
  have hr : List.range 5 = [0, 1, 2, 3, 4] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, coords, List.cons.injEq, and_true]
  exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num)⟩

/-! ## The accumulator's constraints -/

namespace Ext

/-- Five cells of a row. -/
def slice (xs : List EF) (start : ℕ) : List EF :=
  (List.range 5).map fun k => xs.getD (start + k) 0

/-- The first operand: its five cells, or the first alone for a base-field operand. -/
def vATilde (f : List EF) : List EF :=
  (List.range 5).map fun k =>
    if k = 0 then (slice f 14).getD 0 0 else (slice f 14).getD k 0 * (1 - f.getD 0 0)

/-- The next row's accumulator, or 0 at a group's end. -/
def accTail (n : List EF) : List EF := (slice n 8).map (· * (1 - n.getD 1 0))

def eEq (f : List EF) : List EF :=
  (List.range 5).map fun k =>
    (quinticMul (vATilde f) (slice f 19)).getD k 0 + (quinticMul (vATilde f) (slice f 19)).getD k 0
      - (vATilde f).getD k 0 - (slice f 19).getD k 0 + (if k = 0 then 1 else 0)

/-- The next row's accumulator, or 1 at a group's end. -/
def accTailOrOne (n : List EF) : List EF :=
  (List.range 5).map fun k =>
    if k = 0 then (slice n 8).getD 0 0 * (1 - n.getD 1 0) + n.getD 1 0
    else (slice n 8).getD k 0 * (1 - n.getD 1 0)

/-- The extension-operation table's constraints on the accumulator. -/
structure Acc (f n : List EF) : Prop where
  add : ∀ k < 5, ((slice f 8).getD k 0
    - ((vATilde f).getD k 0 + (slice f 19).getD k 0 + (accTail n).getD k 0)) * f.getD 3 0 = 0
  dot : ∀ k < 5, ((slice f 8).getD k 0
    - ((quinticMul (vATilde f) (slice f 19)).getD k 0 + (accTail n).getD k 0)) * f.getD 4 0 = 0
  eq : ∀ k < 5, ((slice f 8).getD k 0
    - (quinticMul (eEq f) (accTailOrOne n)).getD k 0) * f.getD 5 0 = 0
  res : ∀ k < 5, ((slice f 8).getD k 0 - (slice f 24).getD k 0) * f.getD 1 0 = 0

/-- The constraints, but the bus's two columns. -/
def rest (f n : List EF) : List EF :=
  [f.getD 0 0, f.getD 1 0, f.getD 3 0, f.getD 4 0, f.getD 5 0].map (fun x => x * (1 - x)) ++
  (List.range 5).map (fun k => ((slice f 8).getD k 0
    - ((vATilde f).getD k 0 + (slice f 19).getD k 0 + (accTail n).getD k 0)) * f.getD 3 0) ++
  (List.range 5).map (fun k => ((slice f 8).getD k 0
    - ((quinticMul (vATilde f) (slice f 19)).getD k 0 + (accTail n).getD k 0)) * f.getD 4 0) ++
  (List.range 5).map (fun k => ((slice f 8).getD k 0
    - (quinticMul (eEq f) (accTailOrOne n)).getD k 0) * f.getD 5 0) ++
  (List.range 5).map (fun k => ((slice f 8).getD k 0 - (slice f 24).getD k 0) * f.getD 1 0) ++
  [ (1 - n.getD 1 0) * (f.getD 2 0 - (n.getD 2 0 + 1)),
    (1 - n.getD 1 0) * (f.getD 0 0 - n.getD 0 0),
    (1 - n.getD 1 0) * (f.getD 3 0 - n.getD 3 0),
    (1 - n.getD 1 0) * (f.getD 4 0 - n.getD 4 0),
    (1 - n.getD 1 0) * (f.getD 5 0 - n.getD 5 0),
    (1 - n.getD 1 0) * (n.getD 6 0 - f.getD 6 0 - (f.getD 0 0 + (1 - f.getD 0 0) * const 5)),
    (1 - n.getD 1 0) * (n.getD 7 0 - f.getD 7 0 - const 5),
    n.getD 1 0 * (f.getD 2 0 - 1) ]

theorem constraints_eq (f n b : List EF) :
    extensionConstraints f n b
      = busColumns (mult f) (aux2 f) [f.getD 6 0, f.getD 7 0, f.getD 13 0] b ++ rest f n := by
  simp only [extensionConstraints, rest, slice, vATilde, accTail, eEq, accTailOrOne, mult, aux2,
    List.append_assoc]

theorem acc_of {f n b : List EF}
    (h : ∀ k, 2 ≤ k → k < 35 → (extensionConstraints f n b).getD k 0 = 0) : Acc f n := by
  have hl : (rest f n).length = 33 := by simp [rest]
  have hz : ∀ x ∈ rest f n, x = 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h (i + 2) (by omega) (by omega)
    rw [constraints_eq] at this
    have e : (busColumns (mult f) (aux2 f) [f.getD 6 0, f.getD 7 0, f.getD 13 0] b
        ++ rest f n).getD (i + 2) 0 = (rest f n).getD i 0 := rfl
    rw [e, List.getD_eq_getElem _ _ hi] at this
    exact this
  exact ⟨fun k hk => hz _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))))),
    fun k hk => hz _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))),
    fun k hk => hz _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))),
    fun k hk => hz _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))⟩

end Ext

/-! ## A row of the group -/

/-- The extension element at five cells of a row. -/
def el (g : List F) (s : ℕ) : EF :=
  ⟨g.getD s 0, g.getD (s + 1) 0, g.getD (s + 2) 0, g.getD (s + 3) 0, g.getD (s + 4) 0⟩

/-- A term with what the rest of the group gives: their product for `eq`, else their sum. -/
def combine (op : ExtensionOp) (term tail : EF) : EF :=
  match op with
  | .eq => term * tail
  | _ => term + tail

/-- A row's first operand: one cell, for a base-field operand. -/
def aElem (base : Bool) (g : List F) : EF := if base then EF.ofBase (g.getD 14 0) else el g 14

theorem slice_castRow {N : ℕ} (g : List F) {s : ℕ} (hs : s + 4 < N) :
    Ext.slice (castRow N g) s = coords (el g s) :=
  map_range_eq_coords fun k hk => by
    rw [getD_castRow _ (by omega)]
    interval_cases k <;> rfl

theorem accTail_getD (n : List EF) (k : ℕ) :
    (Ext.accTail n).getD k 0 = (Ext.slice n 8).getD k 0 * (1 - n.getD 1 0) := by
  have := List.getD_map (l := Ext.slice n 8) (d := 0) (n := k)
    (fun x : EF => x * (1 - n.getD 1 0))
  simp only [zero_mul] at this
  exact this

theorem vATilde_castRow (g : List F) (base : Bool)
    (hb : (castRow 29 g).getD 0 0 = ((if base then 1 else 0 : ℕ) : EF)) :
    Ext.vATilde (castRow 29 g) = coords (aElem base g) := by
  refine map_range_eq_coords fun k hk => ?_
  rw [slice_castRow g (by norm_num), hb]
  cases base
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, sub_zero, mul_one, aElem]
    interval_cases k <;> rfl
  · simp only [↓reduceIte, Nat.cast_one, sub_self, mul_zero, aElem]
    rw [coords_getD_ofBase]
    interval_cases k <;> rfl

/-- **A row's accumulator**: the row's term, with the next row's accumulator unless the group
ends. -/
theorem ext_row {g g' : List F} {base : Bool} {op : ExtensionOp}
    (hacc : Ext.Acc (castRow 29 g) (castRow 13 g'))
    (hb : (castRow 29 g).getD 0 0 = ((if base then 1 else 0 : ℕ) : EF))
    (ha : (castRow 29 g).getD 3 0 = ((if op = .add then 1 else 0 : ℕ) : EF))
    (hd : (castRow 29 g).getD 4 0 = ((if op = .dotProduct then 1 else 0 : ℕ) : EF))
    (he : (castRow 29 g).getD 5 0 = ((if op = .eq then 1 else 0 : ℕ) : EF)) :
    ((castRow 13 g').getD 1 0 = 1 → el g 8 = op.term (aElem base g) (el g 19))
      ∧ ((castRow 13 g').getD 1 0 = 0 →
        el g 8 = combine op (op.term (aElem base g) (el g 19)) (el g' 8)) := by
  have s8 := slice_castRow (N := 29) g (s := 8) (by norm_num)
  have s19 := slice_castRow (N := 29) g (s := 19) (by norm_num)
  have n8 := slice_castRow (N := 13) g' (s := 8) (by norm_num)
  have vA := vATilde_castRow g base hb
  cases op with
  | add =>
    have ha' : (castRow 29 g).getD 3 0 = 1 := by simpa using ha
    have key : ∀ k < 5, (coords (el g 8)).getD k 0 = (coords (aElem base g)).getD k 0
        + (coords (el g 19)).getD k 0
        + (coords (el g' 8)).getD k 0 * (1 - (castRow 13 g').getD 1 0) := fun k hk => by
      have := hacc.add k hk
      rw [s8, vA, s19, accTail_getD, n8, ha', mul_one] at this
      linear_combination this
    constructor
    · intro hs
      refine coords_ext fun k hk => ?_
      show _ = (coords (aElem base g + el g 19)).getD k 0
      rw [coords_getD_add, key k hk, hs]
      ring
    · intro hs
      refine coords_ext fun k hk => ?_
      show _ = (coords (aElem base g + el g 19 + el g' 8)).getD k 0
      rw [coords_getD_add, coords_getD_add, key k hk, hs]
      ring
  | dotProduct =>
    have hd' : (castRow 29 g).getD 4 0 = 1 := by simpa using hd
    have key : ∀ k < 5, (coords (el g 8)).getD k 0 = (coords (aElem base g * el g 19)).getD k 0
        + (coords (el g' 8)).getD k 0 * (1 - (castRow 13 g').getD 1 0) := fun k hk => by
      have := hacc.dot k hk
      rw [s8, vA, s19, quinticMul_coords, accTail_getD, n8, hd', mul_one] at this
      linear_combination this
    constructor
    · intro hs
      refine coords_ext fun k hk => ?_
      show _ = (coords (aElem base g * el g 19)).getD k 0
      rw [key k hk, hs]
      ring
    · intro hs
      refine coords_ext fun k hk => ?_
      show _ = (coords (aElem base g * el g 19 + el g' 8)).getD k 0
      rw [coords_getD_add, key k hk, hs]
      ring
  | eq =>
    have he' : (castRow 29 g).getD 5 0 = 1 := by simpa using he
    have hE : Ext.eEq (castRow 29 g)
        = coords (ExtensionOp.term .eq (aElem base g) (el g 19)) :=
      map_range_eq_coords fun k hk => by
        rw [vA, s19, quinticMul_coords]
        show _ = (coords (aElem base g * el g 19 + aElem base g * el g 19 - aElem base g
          - el g 19 + 1)).getD k 0
        rw [coords_getD_add, coords_getD_sub, coords_getD_sub, coords_getD_add, coords_getD_one]
    have key : ∀ Z : EF, Ext.accTailOrOne (castRow 13 g') = coords Z →
        el g 8 = ExtensionOp.term .eq (aElem base g) (el g 19) * Z := fun Z hZ =>
      coords_ext fun k hk => by
        have := hacc.eq k hk
        rw [s8, hE, hZ, quinticMul_coords, he', mul_one] at this
        linear_combination this
    constructor
    · intro hs
      have hZ : Ext.accTailOrOne (castRow 13 g') = coords 1 :=
        map_range_eq_coords fun k hk => by
          rw [n8, hs, coords_getD_one]
          interval_cases k <;> simp
      exact (key 1 hZ).trans (mul_one _)
    · intro hs
      have hZ : Ext.accTailOrOne (castRow 13 g') = coords (el g' 8) :=
        map_range_eq_coords fun k hk => by
          rw [n8, hs]
          interval_cases k <;> simp
      exact key _ hZ

/-! ## Reading an extension element -/

theorem read_of_reads {m : Memory} {base : F} {x : EF} (hx : x = EF.ofBase base) {k : ℕ}
    {val : EF} {v : F} (hval : val = EF.ofBase v)
    (hr : Reads m (EF.ofBase (natToF k) + x) val) : m.read (base + natToF k) = some v := by
  obtain ⟨a, v', ha, hv, hrd⟩ := hr
  have ha' : a = base + natToF k := of_cast (by rw [ofBase_add, ← ha, hx]; ring)
  have hv' : v' = v := of_cast (hv.symm.trans hval)
  rw [← ha', ← hv']
  exact hrd

theorem add_natToF_zero (α : F) : α + natToF 0 = α :=
  of_cast (by rw [ofBase_add, ofBase_natToF, Nat.cast_zero, add_zero])

theorem readEF_of {m : Memory} {α : F} (v : ℕ → F)
    (h : ∀ k < 5, m.read (α + natToF k) = some (v k)) :
    m.readEF α = some ⟨v 0, v 1, v 2, v 3, v 4⟩ := by
  have h0 : m.read α = some (v 0) := by
    have := h 0 (by norm_num)
    rwa [add_natToF_zero] at this
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  show (do
    let c0 ← m.read α
    let c1 ← m.read (α + natToF 1)
    let c2 ← m.read (α + natToF 2)
    let c3 ← m.read (α + natToF 3)
    let c4 ← m.read (α + natToF 4)
    pure (⟨c0, c1, c2, c3, c4⟩ : EF) : Option EF) = _
  rw [h0, h1, h2, h3, h4]
  rfl

/-! ## The value of a group -/

theorem extValue_one (m : Memory) (op : ExtensionOp) (base : Bool) (a b : F) (i : ℕ)
    {vs : List F} {v0 : F} {A B : EF}
    (hAb : base = true → m.readSlice (a + natToF i) 5 = some vs
      ∧ m.read (a + natToF i) = some v0 ∧ A = EF.ofBase v0)
    (hAe : base = false → m.readEF (a + natToF (5 * i)) = some A)
    (hB : m.readEF (b + natToF (5 * i)) = some B) :
    extensionOpValue m op base a b i 1 = some (op.term A B) := by
  rw [extensionOpValue]
  cases base <;> simp_all

theorem extValue_succ (m : Memory) (op : ExtensionOp) (base : Bool) (a b : F) (i n : ℕ)
    {vs : List F} {v0 : F} {A B tail : EF}
    (hAb : base = true → m.readSlice (a + natToF i) 5 = some vs
      ∧ m.read (a + natToF i) = some v0 ∧ A = EF.ofBase v0)
    (hAe : base = false → m.readEF (a + natToF (5 * i)) = some A)
    (hB : m.readEF (b + natToF (5 * i)) = some B)
    (ht : extensionOpValue m op base a b (i + 1) (n + 1) = some tail) :
    extensionOpValue m op base a b i (n + 2) = some (combine op (op.term A B) tail) := by
  rw [extensionOpValue]
  cases base <;> cases op <;> simp_all [combine]

/-! ## The group -/

theorem Ext.mem_a (f : List EF) {k : ℕ} (hk : k < 5) :
    memT (EF.ofBase (natToF k) + f.getD 6 0) (f.getD (14 + k) 0) ∈ Ext.looks f :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem Ext.mem_b (f : List EF) {k : ℕ} (hk : k < 5) :
    memT (EF.ofBase (natToF k) + f.getD 7 0) (f.getD (19 + k) 0) ∈ Ext.looks f :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem Ext.mem_r (f : List EF) {k : ℕ} (hk : k < 5) :
    memT (EF.ofBase (natToF k) + f.getD 13 0) (f.getD (24 + k) 0) ∈ Ext.looks f :=
  List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

theorem nx_lt {h r : ℕ} (hr : r < 2 ^ h) : nx h r < 2 ^ h := by
  unfold nx
  split_ifs <;> omega

variable {T : Trace} {program : Program}

/-- The five cells an extension-operation row reads at one of its addresses. -/
theorem ext_cells (h : T.Ok program.bytecode) (L : Legit T program) {ρ : ℕ} (hρ : ρ < 2 ^ T.hx)
    {α : F} {idx s : ℕ} (hs : s + 4 < 29) (hx : (T.xRow ρ).getD idx 0 = EF.ofBase α)
    (hmem : ∀ k < 5, memT (EF.ofBase (natToF k) + (T.xRow ρ).getD idx 0)
      ((T.xRow ρ).getD (s + k) 0) ∈ Ext.looks (T.xRow ρ)) :
    ∀ k < 5, T.memory.read (α + natToF k) = some ((T.ext ρ).getD (s + k) 0) := fun k hk =>
  read_of_reads hx (getD_castRow _ (by omega))
    (reads_of h.logMemory_le (L.ext_mem ρ hρ _ (hmem k hk)))

/-- Row `ρ` is of a group of kind `base` and operation `op`. -/
def Grp (T : Trace) (ρ : ℕ) (base : Bool) (op : ExtensionOp) : Prop :=
  (T.xRow ρ).getD 0 0 = ((if base then 1 else 0 : ℕ) : EF)
    ∧ (T.xRow ρ).getD 3 0 = ((if op = .add then 1 else 0 : ℕ) : EF)
    ∧ (T.xRow ρ).getD 4 0 = ((if op = .dotProduct then 1 else 0 : ℕ) : EF)
    ∧ (T.xRow ρ).getD 5 0 = ((if op = .eq then 1 else 0 : ℕ) : EF)

/-- What a row of a group reads of its two operands. -/
theorem ext_operands (h : T.Ok program.bytecode) (L : Legit T program) {ρ : ℕ}
    (hρ : ρ < 2 ^ T.hx) {base : Bool} {a b : F} {i : ℕ}
    (h6 : (T.xRow ρ).getD 6 0 = EF.ofBase (a + natToF (if base then i else 5 * i)))
    (h7 : (T.xRow ρ).getD 7 0 = EF.ofBase (b + natToF (5 * i))) :
    (base = true → T.memory.readSlice (a + natToF i) 5
        = some ((List.range 5).map fun k => (T.ext ρ).getD (14 + k) 0)
      ∧ T.memory.read (a + natToF i) = some ((T.ext ρ).getD 14 0)
      ∧ aElem base (T.ext ρ) = EF.ofBase ((T.ext ρ).getD 14 0))
    ∧ (base = false → T.memory.readEF (a + natToF (5 * i)) = some (aElem base (T.ext ρ)))
    ∧ T.memory.readEF (b + natToF (5 * i)) = some (el (T.ext ρ) 19) := by
  have rA := ext_cells h L hρ (s := 14) (by norm_num) h6 (fun k hk => Ext.mem_a _ hk)
  have rB := ext_cells h L hρ (s := 19) (by norm_num) h7 (fun k hk => Ext.mem_b _ hk)
  refine ⟨fun hbase => ?_, fun hbase => ?_, readEF_of _ rB⟩
  · subst hbase
    refine ⟨readSlice_of _ 5 rA, ?_, rfl⟩
    have := rA 0 (by norm_num)
    rw [add_natToF_zero] at this
    exact this
  · subst hbase
    exact readEF_of _ rA

/-- **The value of a group from one of its rows**: with `n + 1` elements left, the row's
accumulator is the operation's value over them. -/
theorem ext_group (h : T.Ok program.bytecode) (L : Legit T program) {base : Bool}
    {op : ExtensionOp} {a b : F} : ∀ (n ρ i : ℕ), n + 1 < P → ρ < 2 ^ T.hx →
    (T.xRow ρ).getD 2 0 = ((n + 1 : ℕ) : EF) → Grp T ρ base op →
    (T.xRow ρ).getD 6 0 = EF.ofBase (a + natToF (if base then i else 5 * i)) →
    (T.xRow ρ).getD 7 0 = EF.ofBase (b + natToF (5 * i)) →
    extensionOpValue T.memory op base a b i (n + 1) = some (el (T.ext ρ) 8) := by
  have hP : P = 2130706433 := rfl
  intro n
  induction n with
  | zero =>
    intro ρ i hn hρ hlen hG h6 h7
    have A := h.extAir hρ
    obtain ⟨b', hb'⟩ := h.ext_air ρ hρ
    have hacc : Ext.Acc (castRow 29 (T.ext ρ)) (castRow 13 (T.ext (nx T.hx ρ))) := Ext.acc_of hb'
    have hν := nx_lt (h := T.hx) hρ
    obtain ⟨hAb, hAe, hB⟩ := ext_operands h L hρ h6 h7
    obtain ⟨L', hL1, hL2, eL'⟩ := h.ext_len' hν
    have e1 := A.len_next
    rw [T.xNext_getD (i := 1) (by norm_num), T.xNext_getD (i := 2) (by norm_num), hlen, eL']
      at e1
    have hs : (T.xRow (nx T.hx ρ)).getD 1 0 = 1 := by
      rcases mul_eq_zero.mp e1 with h0 | h0
      · linear_combination -h0
      · exfalso
        have hz : ((L' : ℕ) : EF) = 0 := by
          push_cast at h0
          linear_combination -h0
        exact absurd (natCast_eq_zero hz (by omega)) (by omega)
    have hrow := (ext_row hacc hG.1 hG.2.1 hG.2.2.1 hG.2.2.2).1
      ((T.xNext_getD (i := 1) (by norm_num) ρ).trans hs)
    rw [hrow]
    exact extValue_one _ _ _ _ _ _ hAb hAe hB
  | succ n ih =>
    intro ρ i hn hρ hlen hG h6 h7
    have A := h.extAir hρ
    obtain ⟨b', hb'⟩ := h.ext_air ρ hρ
    have hacc : Ext.Acc (castRow 29 (T.ext ρ)) (castRow 13 (T.ext (nx T.hx ρ))) := Ext.acc_of hb'
    have hν := nx_lt (h := T.hx) hρ
    obtain ⟨hAb, hAe, hB⟩ := ext_operands h L hρ h6 h7
    -- the group goes on
    have e2 := A.len_end
    rw [T.xNext_getD (i := 1) (by norm_num), hlen] at e2
    have hs : (T.xRow (nx T.hx ρ)).getD 1 0 = 0 := by
      rcases mul_eq_zero.mp e2 with h0 | h0
      · exact h0
      · exfalso
        have hz : ((n + 1 : ℕ) : EF) = 0 := by
          push_cast at h0 ⊢
          linear_combination h0
        exact absurd (natCast_eq_zero hz (by omega)) (by omega)
    have e1 := A.len_next
    rw [T.xNext_getD (i := 1) (by norm_num), T.xNext_getD (i := 2) (by norm_num), hs, hlen,
      sub_zero, one_mul] at e1
    have hlen' : (T.xRow (nx T.hx ρ)).getD 2 0 = ((n + 1 : ℕ) : EF) := by
      push_cast at e1 ⊢
      linear_combination -e1
    -- with the same flags
    have fl : ∀ {i : ℕ} (_ : i < 13),
        (1 - (T.xNext ρ).getD 1 0) * ((T.xRow ρ).getD i 0 - (T.xNext ρ).getD i 0) = 0 →
        (T.xRow (nx T.hx ρ)).getD i 0 = (T.xRow ρ).getD i 0 := by
      intro i hi e
      rw [T.xNext_getD (i := 1) (by norm_num), T.xNext_getD hi, hs, sub_zero, one_mul] at e
      linear_combination -e
    have hG' : Grp T (nx T.hx ρ) base op :=
      ⟨(fl (by norm_num) A.be_next).trans hG.1, (fl (by norm_num) A.add_next).trans hG.2.1,
        (fl (by norm_num) A.dot_next).trans hG.2.2.1,
        (fl (by norm_num) A.eq_next).trans hG.2.2.2⟩
    -- at the next addresses
    have eA := A.idxA_next
    rw [T.xNext_getD (i := 1) (by norm_num), T.xNext_getD (i := 6) (by norm_num), hs, sub_zero,
      one_mul, hG.1, h6, const_eq] at eA
    have h6' : (T.xRow (nx T.hx ρ)).getD 6 0
        = EF.ofBase (a + natToF (if base then i + 1 else 5 * (i + 1))) := by
      cases base
      · simp only [Bool.false_eq_true, ↓reduceIte] at eA ⊢
        rw [ofBase_add, ofBase_natToF] at eA ⊢
        push_cast at eA ⊢
        linear_combination eA
      · simp only [↓reduceIte] at eA ⊢
        rw [ofBase_add, ofBase_natToF] at eA ⊢
        push_cast at eA ⊢
        linear_combination eA
    have eB := A.idxB_next
    rw [T.xNext_getD (i := 1) (by norm_num), T.xNext_getD (i := 7) (by norm_num), hs, sub_zero,
      one_mul, h7, const_eq] at eB
    have h7' : (T.xRow (nx T.hx ρ)).getD 7 0 = EF.ofBase (b + natToF (5 * (i + 1))) := by
      rw [ofBase_add, ofBase_natToF] at eB ⊢
      push_cast at eB ⊢
      linear_combination eB
    have ht := ih (nx T.hx ρ) (i + 1) (by omega) hν hlen' hG' h6' h7'
    have hrow := (ext_row hacc hG.1 hG.2.1 hG.2.2.1 hG.2.2.2).2
      ((T.xNext_getD (i := 1) (by norm_num) ρ).trans hs)
    rw [hrow]
    exact extValue_succ _ _ _ _ _ _ _ hAb hAe hB ht

/-- **An extension operation's row is a step.** -/
theorem ext_step (permute : List F → List F) (h : T.Ok program.bytecode)
    (hsize : program.code.size = 2 ^ T.lb) (L : Legit T program) {r : ℕ} (hr : r < 2 ^ T.he)
    {args : PrecompileArgs} {res : MemOrFpOrConstant} {size : ℕ} {op : ExtensionOp} {base : Bool}
    {n : List EF} {j : ℕ} {reg reg' : Registers}
    (hrow : RowOk T.memory (T.eRow r) n (Instruction.extensionOp args res size op base).columns j
      reg reg')
    (hwf : size < 2 ^ 24) :
    step permute T.memory reg (.extensionOp args res size op base) = some reg' := by
  have hP : P = 2130706433 := rfl
  rw [columns_ext] at hrow
  obtain ⟨va, vb, vc, hv, hvc, ea, eb, ec, hpre, hreg'⟩ :=
    hrow.pre (args := args) (c' := res) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨r', hr', heq, hstart, e0, e3, e4, e5, e2⟩ :=
    h.match_ext hsize L hr hrow.instr.aux2 hwf hpre
  -- the group has an element
  obtain ⟨Ln, hL1, hL2, eL⟩ := h.ext_len' hr'
  have hsz : size = Ln := natCast_inj (e2.symm.trans eL) (by omega) (by omega)
  obtain ⟨n', rfl⟩ : ∃ n', size = n' + 1 := ⟨size - 1, by omega⟩
  -- its addresses are the call's
  have h6 : (T.xRow r').getD 6 0 = EF.ofBase va :=
    (show (T.xRow r').getD 6 0 = Exec.nuA (T.eRow r) from congrArg (·.getD 0 0) heq).trans ea
  have h7 : (T.xRow r').getD 7 0 = EF.ofBase vb :=
    (show (T.xRow r').getD 7 0 = Exec.nuB (T.eRow r) from congrArg (·.getD 1 0) heq).trans eb
  have h13 : (T.xRow r').getD 13 0 = EF.ofBase vc :=
    (show (T.xRow r').getD 13 0 = Exec.nuC (T.eRow r) from congrArg (·.getD 2 0) heq).trans ec
  have h6' : (T.xRow r').getD 6 0 = EF.ofBase (va + natToF (if base then 0 else 5 * 0)) := by
    rw [h6]
    cases base <;> simp [add_natToF_zero]
  have h7' : (T.xRow r').getD 7 0 = EF.ofBase (vb + natToF (5 * 0)) := by
    rw [h7, Nat.mul_zero, add_natToF_zero]
  have hval := ext_group h L n' r' 0 (by omega) hr' e2 ⟨e0, e3, e4, e5⟩ h6' h7'
  -- and its value is at the result
  obtain ⟨b', hb'⟩ := h.ext_air r' hr'
  have hacc : Ext.Acc (castRow 29 (T.ext r')) (castRow 13 (T.ext (nx T.hx r'))) := Ext.acc_of hb'
  have hres : el (T.ext r') 8 = el (T.ext r') 24 := coords_ext fun k hk => by
    have := hacc.res k hk
    rw [slice_castRow _ (by norm_num), slice_castRow _ (by norm_num),
      show (castRow 29 (T.ext r')).getD 1 0 = 1 from hstart, mul_one] at this
    linear_combination this
  have rR := ext_cells h L hr' (s := 24) (by norm_num) h13 (fun k hk => Ext.mem_r _ hk)
  have hout : T.memory.readEF vc = some (el (T.ext r') 24) := readEF_of _ rR
  rw [hreg']
  simp [step, hv, hvc, hval, hout, hres]

end ZkLeanVM.Vm
