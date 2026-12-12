module

public meta import Lean.Elab.Tactic.RCases
public import ZkLeanVM.Guest.Logic

@[expose] public section

/-!
# What a precompile asks of the memory

`Guest.Holds` leaves a Poseidon call and an extension operation as the statement's step. Here
they are read: a Poseidon call asks of the sixteen cells of its output what the permutation
gives of its two inputs (`Pos`, `holds_poseidon`); an extension operation asks of the five cells
of its result the operation's value over its operands (`extVal`, `holds_ext`).
-/

namespace ZkLeanVM.Guest

open ZkStatement

variable (permute : List F → List F) (m : Memory)

/-! ## Cells in a row -/

/-- The `n` cells from `a`. -/
def cells (a : F) (n : ℕ) : List F := (List.range n).map fun i => cell m (a + natToF i)

/-- The `n` cells from `a` are in the memory. -/
def InN (a : F) (n : ℕ) : Prop := ∀ i < n, In m (a + natToF i)

theorem cells_succ (a : F) (n : ℕ) : cells m a (n + 1) = cells m a n ++ [cell m (a + natToF n)] := by
  simp [cells, List.range_succ]

theorem inN_succ (a : F) (n : ℕ) : InN m a (n + 1) ↔ InN m a n ∧ In m (a + natToF n) :=
  ⟨fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩, fun h i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h.1 i hi
    · exact h.2⟩

theorem readSlice_eq_some (a : F) : ∀ (n : ℕ) (l : List F),
    m.readSlice a n = some l ↔ InN m a n ∧ cells m a n = l
  | 0, l => by simp [Memory.readSlice, InN, cells, eq_comm]
  | n + 1, l => by
    simp only [Memory.readSlice, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, readSlice_eq_some a n, read_eq_some, inN_succ, cells_succ]
    constructor
    · rintro ⟨r, ⟨h1, rfl⟩, x, ⟨h2, rfl⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩

/-- The extension element at the five cells from `a`. -/
def ef (a : F) : EF := ⟨cell m a, cell m (a + 1), cell m (a + 2), cell m (a + 3), cell m (a + 4)⟩

/-- The five cells from `a` are in the memory. -/
def In5 (a : F) : Prop := In m a ∧ In m (a + 1) ∧ In m (a + 2) ∧ In m (a + 3) ∧ In m (a + 4)

theorem readEF_eq_some {a : F} {v : EF} : m.readEF a = some v ↔ In5 m a ∧ ef m a = v := by
  simp only [Memory.readEF, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq, read_eq_some, In5, ef]
  constructor
  · rintro ⟨_, ⟨h0, rfl⟩, _, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, _, ⟨h3, rfl⟩, _, ⟨h4, rfl⟩, rfl⟩
    exact ⟨⟨h0, h1, h2, h3, h4⟩, rfl⟩
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, rfl⟩
    exact ⟨_, ⟨h0, rfl⟩, _, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, _, ⟨h3, rfl⟩, _, ⟨h4, rfl⟩, rfl⟩

/-! ## A precompile's two arguments -/

def pOk (fp : F) : PrecompileArgs → Prop
  | .fpRelative _ _ => True
  | .values a b => aOk m fp a ∧ aOk m fp b

def pVal (fp : F) : PrecompileArgs → F × F
  | .fpRelative x y => (fp + x, fp + y)
  | .values a b => (aVal m fp a, aVal m fp b)

theorem pValue_eq_some {fp : F} {v : F × F} (args : PrecompileArgs) :
    args.value m fp = some v ↔ pOk m fp args ∧ pVal m fp args = v := by
  cases args with
  | fpRelative x y => simp [PrecompileArgs.value, pOk, pVal]
  | values a b =>
    simp only [PrecompileArgs.value, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq, aValue_eq_some, pOk, pVal]
    constructor
    · rintro ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩

/-! ## A Poseidon call -/

/-- Where the two halves of a call's left input are. -/
def leftOf (a : F) : Option F → F × F
  | some offset => (offset, a)
  | none => (a, a + 4)

/-- A call's input: the left one's two halves, and the right one. -/
def posInput (a b : F) (left : Option F) : List F :=
  cells m (leftOf a left).1 4 ++ cells m (leftOf a left).2 4 ++ cells m b 8

/-- **What a Poseidon call asks**, of inputs at `a` and `b` and an output at `c`: the cells are
in the memory, and the output's first cells are the permutation's of the input, or its
compression's. -/
def Pos (a b c : F) (half : Bool) (left : Option F) (permuteOnly : Bool) : Prop :=
  InN m (leftOf a left).1 4 ∧ InN m (leftOf a left).2 4 ∧ InN m b 8 ∧ InN m c 16
    ∧ (if permuteOnly then
        prefixEq (if half then 8 else 16) (cells m c 16) (permute (posInput m a b left))
      else prefixEq (if half then 4 else 8) (cells m c 16)
        (List.zipWith (· + ·) (permute (posInput m a b left)) (posInput m a b left))) = true

theorem holds_poseidon (fp : F) (args : PrecompileArgs) (res : MemOrFpOrConstant)
    (half : Bool) (left : Option F) (permuteOnly : Bool) :
    Holds permute m fp (.poseidon16 args res half left permuteOnly)
      ↔ pOk m fp args ∧ cOk m fp res
        ∧ Pos permute m (pVal m fp args).1 (pVal m fp args).2 (cVal m fp res) half left
          permuteOnly := by
  simp only [Holds, step, Option.bind_eq_bind, Option.pure_def, Option.isSome_iff_exists,
    Option.bind_eq_some_iff, pValue_eq_some, cValue_eq_some, readSlice_eq_some, Pos, posInput,
    Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨r, ab, ⟨hp, rfl⟩, c, ⟨hc, rfl⟩, h⟩
    cases left <;> dsimp only [leftOf] at h ⊢ <;>
      obtain ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, _, ⟨h3, rfl⟩, _, ⟨h4, rfl⟩, h, -⟩ := h <;>
      exact ⟨hp, hc, h1, h2, h3, h4, h⟩
  · rintro ⟨hp, hc, h⟩
    cases left <;> dsimp only [leftOf] at h ⊢ <;>
      obtain ⟨h1, h2, h3, h4, h⟩ := h <;>
      exact ⟨_, _, ⟨hp, rfl⟩, _, ⟨hc, rfl⟩, _, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, _, ⟨h3, rfl⟩,
        _, ⟨h4, rfl⟩, h, rfl⟩

/-! ## An extension operation -/

/-- An operation's left operand at `i`: an extension element, or a base cell. -/
def extA (baseA : Bool) (a : F) (i : ℕ) : EF :=
  if baseA then EF.ofBase (cell m (a + natToF i)) else ef m (a + natToF (5 * i))

def extAOk (baseA : Bool) (a : F) (i : ℕ) : Prop :=
  if baseA then InN m (a + natToF i) 5 ∧ In m (a + natToF i) else In5 m (a + natToF (5 * i))

/-- **The value of an extension operation** over `n` elements from `i`. -/
def extVal (op : ExtensionOp) (baseA : Bool) (a b : F) : ℕ → ℕ → EF
  | _, 0 => 0
  | i, n + 1 =>
    match n with
    | 0 => op.term (extA m baseA a i) (ef m (b + natToF (5 * i)))
    | k + 1 =>
      match op with
      | .eq => op.term (extA m baseA a i) (ef m (b + natToF (5 * i)))
          * extVal op baseA a b (i + 1) (k + 1)
      | _ => op.term (extA m baseA a i) (ef m (b + natToF (5 * i)))
          + extVal op baseA a b (i + 1) (k + 1)

/-- The operands of an extension operation are in the memory. -/
def extOk (baseA : Bool) (a b : F) : ℕ → ℕ → Prop
  | _, 0 => False
  | i, n + 1 => extAOk m baseA a i ∧ In5 m (b + natToF (5 * i))
      ∧ (n = 0 ∨ extOk baseA a b (i + 1) n)

/-- An operation's left operand at `i`, read. -/
def readA (baseA : Bool) (a : F) (i : ℕ) : Option EF :=
  if baseA then (do
    let _ ← m.readSlice (a + natToF i) 5
    let v ← m.read (a + natToF i)
    pure (EF.ofBase v))
  else m.readEF (a + natToF (5 * i))

theorem readA_eq_some {baseA : Bool} {a : F} {i : ℕ} {va : EF} :
    readA m baseA a i = some va ↔ extAOk m baseA a i ∧ extA m baseA a i = va := by
  cases baseA
  · simp [readA, extAOk, extA, readEF_eq_some]
  · simp only [readA, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, readSlice_eq_some, read_eq_some, extAOk, extA]
    constructor
    · rintro ⟨_, ⟨h1, -⟩, _, ⟨h2, rfl⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩

theorem extensionOpValue_succ (op : ExtensionOp) (baseA : Bool) (a b : F) (i n : ℕ) :
    extensionOpValue m op baseA a b i (n + 1)
      = (readA m baseA a i).bind fun va => (m.readEF (b + natToF (5 * i))).bind fun vb =>
        match n with
        | 0 => some (op.term va vb)
        | k + 1 => (extensionOpValue m op baseA a b (i + 1) (k + 1)).bind fun tail =>
          some (match op with
            | .eq => op.term va vb * tail
            | _ => op.term va vb + tail) := by
  cases baseA <;> cases n <;> rfl

theorem extensionOpValue_eq_some (op : ExtensionOp) (baseA : Bool) (a b : F) :
    ∀ (n i : ℕ) (v : EF), extensionOpValue m op baseA a b i n = some v
      ↔ extOk m baseA a b i n ∧ extVal m op baseA a b i n = v
  | 0, i, v => by simp [extensionOpValue, extOk]
  | n + 1, i, v => by
    rw [extensionOpValue_succ]
    simp only [Option.bind_eq_some_iff, readA_eq_some, readEF_eq_some]
    cases n with
    | zero =>
      simp only [Option.some.injEq, extOk, extVal, true_or, and_true]
      constructor
      · rintro ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩
        exact ⟨⟨h1, h2⟩, rfl⟩
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        exact ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, rfl⟩
    | succ k =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq,
        extensionOpValue_eq_some op baseA a b (k + 1) (i + 1), extOk, extVal,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
      constructor
      · rintro ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, _, ⟨h3, rfl⟩, rfl⟩
        exact ⟨⟨h1, h2, h3⟩, by cases op <;> rfl⟩
      · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
        exact ⟨_, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, _, ⟨h3, rfl⟩, by cases op <;> rfl⟩

theorem holds_ext (fp : F) (args : PrecompileArgs) (res : MemOrFpOrConstant) (size : ℕ)
    (op : ExtensionOp) (baseA : Bool) :
    Holds permute m fp (.extensionOp args res size op baseA)
      ↔ pOk m fp args ∧ cOk m fp res
        ∧ extOk m baseA (pVal m fp args).1 (pVal m fp args).2 0 size ∧ In5 m (cVal m fp res)
        ∧ ef m (cVal m fp res)
          = extVal m op baseA (pVal m fp args).1 (pVal m fp args).2 0 size := by
  simp only [Holds, step, Option.bind_eq_bind, Option.pure_def, Option.isSome_iff_exists,
    Option.bind_eq_some_iff, pValue_eq_some, cValue_eq_some, extensionOpValue_eq_some,
    readEF_eq_some, Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨r, ab, ⟨hp, rfl⟩, c, ⟨hc, rfl⟩, _, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h, -⟩
    exact ⟨hp, hc, h1, h2, h⟩
  · rintro ⟨hp, hc, h1, h2, h⟩
    exact ⟨_, _, ⟨hp, rfl⟩, _, ⟨hc, rfl⟩, _, ⟨h1, rfl⟩, _, ⟨h2, rfl⟩, h, rfl⟩

/-! ## One element

Most extension operations are of one element. -/

theorem natToF_zero : natToF 0 = 0 := rfl

theorem extVal_one (op : ExtensionOp) (baseA : Bool) (a b : F) :
    extVal m op baseA a b 0 1 = op.term (extA m baseA a 0) (ef m b) := by
  simp [extVal, natToF_zero]

theorem extA_ef (a : F) : extA m false a 0 = ef m a := by simp [extA, natToF_zero]

theorem extA_base (a : F) : extA m true a 0 = EF.ofBase (cell m a) := by
  simp [extA, natToF_zero]

/-- `sem_simp` unfolds `Holds` of a precompile to the statement's step: these read it. -/
theorem step_poseidon_isSome (fp : F) (args : PrecompileArgs) (res : MemOrFpOrConstant)
    (half : Bool) (left : Option F) (permuteOnly : Bool) :
    (step permute m ⟨0, fp⟩ (.poseidon16 args res half left permuteOnly)).isSome = true
      ↔ pOk m fp args ∧ cOk m fp res
        ∧ Pos permute m (pVal m fp args).1 (pVal m fp args).2 (cVal m fp res) half left
          permuteOnly :=
  holds_poseidon permute m fp args res half left permuteOnly

theorem step_ext_isSome (fp : F) (args : PrecompileArgs) (res : MemOrFpOrConstant) (size : ℕ)
    (op : ExtensionOp) (baseA : Bool) :
    (step permute m ⟨0, fp⟩ (.extensionOp args res size op baseA)).isSome = true
      ↔ pOk m fp args ∧ cOk m fp res
        ∧ extOk m baseA (pVal m fp args).1 (pVal m fp args).2 0 size ∧ In5 m (cVal m fp res)
        ∧ ef m (cVal m fp res)
          = extVal m op baseA (pVal m fp args).1 (pVal m fp args).2 0 size :=
  holds_ext permute m fp args res size op baseA

-- With this file, `sem_simp` also reads an operand's being in the memory (`aOk`, `cOk`), which
-- leaves nothing of a constant's.
attribute [guest_code] step_poseidon_isSome step_ext_isSome pOk pVal aOk cOk extVal_one extA_ef
  extA_base ExtensionOp.term

/-! ## Cells in a row, again -/

theorem cells_add (a : F) (j k : ℕ) :
    cells m a (j + k) = cells m a j ++ cells m (a + natToF j) k := by
  simp only [cells, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, natToF_eq, Nat.cast_add, add_assoc]

theorem cells_eight (a : F) : cells m a 8 = [cell m a, cell m (a + 1), cell m (a + 2),
    cell m (a + 3), cell m (a + 4), cell m (a + 5), cell m (a + 6), cell m (a + 7)] := by
  simp only [cells, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, show natToF 0 = 0 from rfl, show natToF 1 = 1 from rfl,
    show natToF 2 = 2 from rfl, show natToF 3 = 3 from rfl, show natToF 4 = 4 from rfl,
    show natToF 5 = 5 from rfl, show natToF 6 = 6 from rfl, show natToF 7 = 7 from rfl, add_zero]

theorem length_cells (a : F) (n : ℕ) : (cells m a n).length = n := by simp [cells]

theorem take_cells_append (a : F) (n : ℕ) (l : List F) : (cells m a n ++ l).take n = cells m a n :=
  List.take_left' (length_cells m a n)

theorem drop_cells_append (a : F) (n : ℕ) (l : List F) : (cells m a n ++ l).drop n = l :=
  List.drop_left' (length_cells m a n)

theorem cells_five (a : F) : cells m a 5 = (ef m a).toList := by
  simp only [cells, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, show natToF 0 = 0 from rfl, show natToF 1 = 1 from rfl,
    show natToF 2 = 2 from rfl, show natToF 3 = 3 from rfl, show natToF 4 = 4 from rfl, add_zero,
    ef, EF.toList]

/-- Two copies of five cells, the second from the fourth, are one of eight. -/
theorem cells_eight_of_ef {a c a' c' : F} (hc : c' = c + 3) (ha : a' = a + 3)
    (h : ef m c = ef m a) (h' : ef m c' = ef m a') : cells m c 8 = cells m a 8 := by
  subst hc ha
  simp only [ef, EF.mk.injEq] at h h'
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨-, -, h5, h6, h7⟩ := h'
  have e : ∀ x : F, x + 3 + 2 = x + 5 ∧ x + 3 + 3 = x + 6 ∧ x + 3 + 4 = x + 7 := fun x =>
    ⟨by rw [add_assoc]; rfl, by rw [add_assoc]; rfl, by rw [add_assoc]; rfl⟩
  rw [(e c).1, (e a).1] at h5
  rw [(e c).2.1, (e a).2.1] at h6
  rw [(e c).2.2, (e a).2.2] at h7
  rw [cells_eight, cells_eight, h0, h1, h2, h3, h4, h5, h6, h7]

/-- A permutation's first half, as the sponge keeps it. -/
theorem pos_half {a b c : F} (h : Pos permute m a b c true none true) :
    cells m c 8 = (permute (cells m a 8 ++ cells m b 8)).take 8 := by
  have h := h.2.2.2.2
  simp only [↓reduceIte, prefixEq, beq_iff_eq, posInput, leftOf] at h
  rw [cells_add m c 8 8, List.take_left' (by simp [cells])] at h
  rw [h, cells_add m a 4 4]
  rfl

/-- A permutation, whole. -/
theorem pos_full {a b c : F} (h : Pos permute m a b c false none true) :
    cells m c 16 = (permute (cells m a 8 ++ cells m b 8)).take 16 := by
  have h := h.2.2.2.2
  simp only [↓reduceIte, Bool.false_eq_true, prefixEq, beq_iff_eq, posInput, leftOf] at h
  rw [List.take_of_length_le (by simp [cells])] at h
  rw [h, cells_add m a 4 4]
  rfl

/-! ## The guest's hash of a slice -/

/-- **The hash of a slice** (`slice_hash`): the sponge over chunks of eight cells, `k` and a
last, from a state; the digest is the second half of the last permutation. -/
def sliceHash : ℕ → List F → List F → List F
  | 0, s, cs => ((permute (s ++ cs)).take 16).drop 8
  | k + 1, s, cs => sliceHash k ((permute (s ++ cs.take 8)).take 8) (cs.drop 8)

/-- The hash of the cells at `L`, from the Poseidon calls a guest makes for it: the states are
in a row from `s`, and the last permutation is at `o`. -/
theorem sliceHash_pos : ∀ (k : ℕ) (s L o : F),
    (∀ j < k, Pos permute m (s + natToF (8 * j)) (L + natToF (8 * j)) (s + natToF (8 * (j + 1)))
      true none true) →
    Pos permute m (s + natToF (8 * k)) (L + natToF (8 * k)) o false none true →
    sliceHash permute k (cells m s 8) (cells m L (8 * k + 8)) = cells m (o + 8) 8
  | 0, s, L, o, _, hl => by
    simp only [Nat.mul_zero, show natToF 0 = 0 from rfl, add_zero] at hl
    rw [sliceHash, Nat.mul_zero, Nat.zero_add, ← pos_full permute m hl, cells_add m o 8 8,
      drop_cells_append]
    rfl
  | k + 1, s, L, o, h, hl => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, show natToF 0 = 0 from rfl, add_zero, Nat.zero_add, Nat.mul_one,
      show natToF 8 = 8 from rfl] at h0
    have e : ∀ (x : F) (j : ℕ), x + 8 + natToF (8 * j) = x + natToF (8 * (j + 1)) := fun x j => by
      rw [add_assoc, show 8 * (j + 1) = 8 + 8 * j by ring, natToF_eq (8 + 8 * j), Nat.cast_add,
        ← natToF_eq, ← natToF_eq]
      rfl
    rw [sliceHash, show 8 * (k + 1) + 8 = 8 + (8 * k + 8) by ring, cells_add, take_cells_append,
      drop_cells_append, ← pos_half permute m h0]
    exact sliceHash_pos k (s + 8) (L + 8) o
      (fun j hj => by simpa only [e] using h (j + 1) (by omega)) (by simpa only [e] using hl)

/-- **The sponge's half state after `k` chunks** of eight cells (`absorb_n_hashes_const`): what
`sliceHash` does before its last permutation. -/
def absorbHalf : ℕ → List F → List F → List F
  | 0, s, _ => s
  | k + 1, s, cs => absorbHalf k ((permute (s ++ cs.take 8)).take 8) (cs.drop 8)

theorem absorbHalf_pos : ∀ (k : ℕ) (s L : F),
    (∀ j < k, Pos permute m (s + natToF (8 * j)) (L + natToF (8 * j)) (s + natToF (8 * (j + 1)))
      true none true) →
    absorbHalf permute k (cells m s 8) (cells m L (8 * k)) = cells m (s + natToF (8 * k)) 8
  | 0, s, L, _ => by
    rw [absorbHalf, Nat.mul_zero, show natToF 0 = (0 : F) from rfl, add_zero]
  | k + 1, s, L, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, show natToF 0 = 0 from rfl, add_zero, Nat.zero_add, Nat.mul_one,
      show natToF 8 = 8 from rfl] at h0
    have e : ∀ (x : F) (j : ℕ), x + 8 + natToF (8 * j) = x + natToF (8 * (j + 1)) := fun x j => by
      rw [add_assoc, show 8 * (j + 1) = 8 + 8 * j by ring, natToF_eq (8 + 8 * j), Nat.cast_add,
        ← natToF_eq, ← natToF_eq]
      rfl
    rw [← e s k, absorbHalf, show 8 * (k + 1) = 8 + 8 * k by ring, cells_add, take_cells_append,
      drop_cells_append, ← pos_half permute m h0]
    exact absorbHalf_pos k (s + 8) (L + 8) fun j hj => by simpa only [e] using h (j + 1) (by omega)

/-- **Chunks absorbed into a half state** (`absorb_n_hashes_const`): `k` chunks at `L` into
the state at `s`, the states in a row after it, the last at `new`. -/
def HalfAbsorbed (k : ℕ) (s L new : F) : Prop :=
  new = s + natToF (8 * k)
    ∧ cells m new 8 = absorbHalf permute k (cells m s 8) (cells m L (8 * k))

theorem halfAbsorbed_of {k : ℕ} {s L new : F} (hn : new = s + natToF (8 * k))
    (h : ∀ j < k, Pos permute m (s + natToF (8 * j)) (L + natToF (8 * j))
      (s + natToF (8 * (j + 1))) true none true) : HalfAbsorbed permute m k s L new :=
  ⟨hn, by rw [hn]; exact (absorbHalf_pos permute m k s L h).symm⟩

/-- Chunks absorbed, then more: the chunks one after the other. -/
theorem absorbHalf_add : ∀ (a b : ℕ) (s cs : List F), absorbHalf permute (a + b) s cs
    = absorbHalf permute b (absorbHalf permute a s (cs.take (8 * a))) (cs.drop (8 * a))
  | 0, b, s, cs => by
    rw [Nat.zero_add, Nat.mul_zero, List.take_zero, List.drop_zero, absorbHalf]
  | a + 1, b, s, cs => by
    rw [show a + 1 + b = a + b + 1 by omega, absorbHalf, absorbHalf_add a b, absorbHalf,
      show 8 * (a + 1) = 8 + 8 * a by omega, List.take_take, List.drop_take, List.drop_drop,
      Nat.min_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The hash of a slice is its chunks but the last absorbed, then the last permutation's
second half. -/
theorem sliceHash_eq : ∀ (k : ℕ) (s cs : List F), sliceHash permute k s cs
    = ((permute (absorbHalf permute k s (cs.take (8 * k)) ++ cs.drop (8 * k))).take 16).drop 8
  | 0, s, cs => by rw [sliceHash, Nat.mul_zero, List.take_zero, List.drop_zero, absorbHalf]
  | k + 1, s, cs => by
    have e : (cs.take (8 + 8 * k)).drop 8 = (cs.drop 8).take (8 * k) := by
      rw [List.drop_take, Nat.add_sub_cancel_left]
    rw [sliceHash, sliceHash_eq k, absorbHalf, show 8 * (k + 1) = 8 + 8 * k by omega,
      List.take_take, List.drop_drop, Nat.min_eq_left (by omega), e]

theorem natToF_add (a b : ℕ) : natToF (a + b) = natToF a + natToF b := by
  rw [natToF_eq, natToF_eq, natToF_eq, Nat.cast_add]

theorem natToF_mul (a b : ℕ) : natToF (a * b) = natToF a * natToF b := by
  rw [natToF_eq, natToF_eq, natToF_eq, Nat.cast_mul]

theorem HalfAbsorbed.zero (s L : F) : HalfAbsorbed permute m 0 s L s :=
  ⟨by rw [Nat.mul_zero, natToF_zero, add_zero], by rw [absorbHalf]⟩

/-- Chunks absorbed, then the chunks after them into the state they left. -/
theorem HalfAbsorbed.append {a b : ℕ} {s L mid new : F} (h1 : HalfAbsorbed permute m a s L mid)
    (h2 : HalfAbsorbed permute m b mid (L + natToF (8 * a)) new) :
    HalfAbsorbed permute m (a + b) s L new := by
  refine ⟨by rw [h2.1, h1.1, add_assoc, ← natToF_add, Nat.mul_add], ?_⟩
  rw [h2.2, h1.2, absorbHalf_add, Nat.mul_add, cells_add, take_cells_append, drop_cells_append]

/-! ## The guest's sponge -/

theorem add_natToF_mul (c : ℕ) (x : F) (j : ℕ) :
    x + natToF c + natToF (c * j) = x + natToF (c * (j + 1)) := by
  rw [add_assoc, show c * (j + 1) = c + c * j by ring, natToF_eq (c + c * j), Nat.cast_add,
    ← natToF_eq, ← natToF_eq]

/-- **The sponge's state after `k` chunks** of eight cells (`_absorb_chunks`): a chunk replaces
the rate, and the state is permuted. -/
def absorb : ℕ → List F → List F → List F
  | 0, st, _ => st
  | k + 1, st, cs => absorb k ((permute (st.take 8 ++ cs.take 8)).take 16) (cs.drop 8)

/-- Chunks absorbed one by one, as the Poseidon calls say: the state at `s` and the chunk at
`L` into the state at `c`, that one and the next chunk into the state at `c + 16`, and on. -/
def Absorbs : ℕ → F → F → F → Prop
  | 0, _, _, _ => True
  | k + 1, s, L, c => Pos permute m s L c false none true ∧ Absorbs k c (L + 8) (c + 16)

theorem Absorbs.state : ∀ {k : ℕ} {s L c : F}, Absorbs permute m (k + 1) s L c →
    cells m (c + natToF (16 * k)) 16
      = absorb permute (k + 1) (cells m s 16) (cells m L (8 * (k + 1)))
  | 0, s, L, c, h => by
    rw [show natToF (16 * 0) = (0 : F) from rfl, add_zero, pos_full permute m h.1, absorb, absorb,
      cells_add m s 8 8, take_cells_append,
      List.take_of_length_le (l := cells m L (8 * (0 + 1))) (by rw [length_cells])]
  | k + 1, s, L, c, h => by
    have e : c + 16 + natToF (16 * k) = c + natToF (16 * (k + 1)) := add_natToF_mul 16 c k
    rw [← e, Absorbs.state h.2]
    conv_rhs => rw [absorb]
    rw [show 8 * (k + 1 + 1) = 8 + 8 * (k + 1) by ring, cells_add m L 8, take_cells_append,
      drop_cells_append, cells_add m s 8 8, take_cells_append, ← pos_full permute m h.1]
    rfl

/-- **Chunks read from the transcript and absorbed** (`fs_receive_chunks`): `tp` is where the
state at `fs` says the transcript is read from; the state at `new` is the sponge's after the
`k` chunks there, and says the transcript is read from after them. -/
def Received (k : ℕ) (fs new tp : F) : Prop :=
  tp = cell m (fs + 16) ∧ cells m new 16 = absorb permute k (cells m fs 16) (cells m tp (8 * k))
    ∧ cell m (new + 16) = tp + natToF (8 * k)

theorem received_of {k : ℕ} {s new tp C : F} (h : Absorbs permute m (k + 1) s tp C)
    (hn : new = C + natToF (16 * k))
    (hl : cell m (C + natToF (16 * (k + 1))) = tp + natToF (8 * (k + 1)))
    (ht : tp = cell m (s + 16)) : Received permute m (k + 1) s new tp := by
  have e : C + 16 + natToF (16 * k) = C + natToF (16 * (k + 1)) := add_natToF_mul 16 C k
  refine ⟨ht, by rw [hn]; exact Absorbs.state permute m h, ?_⟩
  rw [hn, add_right_comm, e, hl]

/-- **A duplex** (`fs_duplex`, `z` the zeros): the chunk `z` replaces the rate, and the state
is permuted. -/
def duplex (z st : List F) : List F := (permute (st.take 8 ++ z)).take 16

/-- **The rates of `k` states**, a duplex between two (`fs_sample_chunks`). -/
def rates (z : List F) : ℕ → List F → List F
  | 0, _ => []
  | k + 1, st => st.drop 8 ++ rates z k (duplex permute z st)

/-- Rates sampled one by one, as the Poseidon calls and the copies say: the state at `s` is
permuted with the zeros at `8` into the state at `c`, whose rate is copied at `S`; that one
into the state at `c + 16`, its rate at `S + 8`; and on. -/
def Samples : ℕ → F → F → F → Prop
  | 0, _, _, _ => True
  | k + 1, s, S, c => Pos permute m s 8 c false none true ∧ cells m S 8 = cells m (c + 8) 8
      ∧ Samples k c (S + 8) (c + 16)

theorem pos_duplex {s c : F} (h : Pos permute m s 8 c false none true) :
    cells m c 16 = duplex permute (cells m 8 8) (cells m s 16) := by
  rw [pos_full permute m h, duplex, cells_add m s 8 8, take_cells_append]

theorem drop_cells (a : F) : (cells m a 16).drop 8 = cells m (a + 8) 8 := by
  rw [cells_add m a 8 8, drop_cells_append]
  rfl

theorem Samples.rates : ∀ {k : ℕ} {s S c : F}, Samples permute m k s S c →
    cells m S (8 * k)
      = Guest.rates permute (cells m 8 8) k (duplex permute (cells m 8 8) (cells m s 16))
  | 0, _, _, _, _ => rfl
  | k + 1, s, S, c, h => by
    rw [show 8 * (k + 1) = 8 + 8 * k by ring, cells_add m S 8, h.2.1, Guest.rates,
      ← pos_duplex permute m h.1, drop_cells]
    exact congrArg _ (Samples.rates h.2.2)

theorem Samples.state : ∀ {k : ℕ} {s S c : F}, Samples permute m (k + 1) s S c →
    cells m (c + natToF (16 * k)) 16 = (duplex permute (cells m 8 8))^[k + 1] (cells m s 16)
  | 0, s, S, c, h => by
    rw [show natToF (16 * 0) = (0 : F) from rfl, add_zero, pos_duplex permute m h.1]
    rfl
  | k + 1, s, S, c, h => by
    have e : c + 16 + natToF (16 * k) = c + natToF (16 * (k + 1)) := add_natToF_mul 16 c k
    rw [← e, Samples.state h.2.2, pos_duplex permute m h.1, ← Function.iterate_succ_apply]

/-- **Rates sampled** (`fs_sample_chunks`): the `k` chunks at `S` are the rates of the state at
`fs` and of the `k - 1` after it, a duplex between two; the state at `new` is the last of them,
and reads the transcript where the first does. -/
def Sampled (k : ℕ) (fs new S : F) : Prop :=
  cells m S (8 * k) = rates permute (cells m 8 8) k (cells m fs 16)
    ∧ cells m new 16 = (duplex permute (cells m 8 8))^[k - 1] (cells m fs 16)
    ∧ cell m (new + 16) = cell m (fs + 16)

theorem sampled_zero {fs new S : F} (h : new = fs) : Sampled permute m 0 fs new S := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem sampled_one {fs new S : F} (h : new = fs) (hS : S = fs + 8) :
    Sampled permute m 1 fs new S := by
  subst h hS
  exact ⟨by rw [rates, rates, List.append_nil, drop_cells], rfl, rfl⟩

theorem sampled_of {k : ℕ} {fs new S C : F} (h0 : cells m S 8 = cells m (fs + 8) 8)
    (h : Samples permute m (k + 1) fs (S + 8) C) (hn : new = C + natToF (16 * k))
    (hl : cell m (C + natToF (16 * (k + 1))) = cell m (fs + 16)) :
    Sampled permute m (k + 2) fs new S := by
  have e : C + 16 + natToF (16 * k) = C + natToF (16 * (k + 1)) := add_natToF_mul 16 C k
  refine ⟨?_, by rw [hn]; exact Samples.state permute m h, ?_⟩
  · rw [show 8 * (k + 2) = 8 + 8 * (k + 1) by ring, cells_add m S 8, h0, rates, drop_cells]
    exact congrArg _ (Samples.rates permute m h)
  · rw [hn, add_right_comm, e, hl]

/-- **Proof of work** (`fs_grinding`): with no bits asked, the state is as it was. If not, a
chunk is read from the transcript and absorbed, into the state at `mid`; the first element of
its rate has `b` low bits zero; and the state at `new` is the duplex of that one, reading the
transcript where it does. -/
def Ground (b : ℕ) (fs new : F) : Prop :=
  (b = 0 → new = fs) ∧ (b ≠ 0 → ∃ mid, Received permute m 1 fs mid (cell m (fs + 16))
    ∧ (cell m (mid + 8)).val % 2 ^ b = 0
    ∧ cells m new 16 = duplex permute (cells m 8 8) (cells m mid 16)
    ∧ cell m (new + 16) = cell m (mid + 16))

/-- **A commitment read** (`parse_whir_commitment_const`): its root, one chunk at `root`; the
points out of the domain, `nOod` extension elements sampled, at `points`; and the answers at
them, read at `evals`, what pads their last chunk being zero. -/
def Committed (nOod : ℕ) (fs new root points evals : F) : Prop :=
  ∃ s1 s2, Received permute m 1 fs s1 root
    ∧ Sampled permute m ((5 * nOod + 7) / 8) s1 s2 points
    ∧ Received permute m ((5 * nOod + 7) / 8) s2 new evals
    ∧ ∀ i, 5 * nOod ≤ i → i < 8 * ((5 * nOod + 7) / 8) → cell m (evals + natToF i) = 0

/-! ## A call -/

/-- **The function at `pc` returns to its caller, in a run**: wherever the run is at its first
instruction, it is later where its frame says. Of one run, and not of all: a function that jumps
by a value it is given need not return on every value. -/
def Returns (program : Program) (m : Memory) (n : ℕ) (pc : F) : Prop := ∀ (d : ℕ) (fp : F),
  After permute program m n d ⟨pc, fp⟩ →
    ∃ d', After permute program m n d' ⟨cell m fp, cell m (fp + 1)⟩

/-! ## The facts, one by one -/

open Lean Elab Tactic Meta

meta instance : Inhabited RCases.RCasesPatt := ⟨.clear .missing⟩

/-- The pattern for one instruction's facts: those that only say a cell is in the memory are
cleared, the others named. With `mem`, that the address an instruction reads through is in the
memory is kept (the guest's range checks are made of it), with `m` after the name. -/
meta partial def factPat (mem : Bool) (base : String) (ty : Expr) :
    StateM Nat RCases.RCasesPatt := do
  if let some (a, b) := ty.and? then
    return .tuple .missing [← factPat mem base a, ← factPat mem base b]
  else if mem && ty.isAppOfArity ``In 2 && !ty.appArg!.isFVar
      && !(ty.appArg!.isAppOfArity ``HAdd.hAdd 6 && (ty.appArg!.getArg! 4).isFVar) then
    return .one .missing (Name.mkSimple s!"{base}m")
  else if [``In, ``InN, ``In5, ``extOk].any ty.getAppFn.isConstOf then
    return .clear .missing
  else
    let i ← get
    set (i + 1)
    return .one .missing (Name.mkSimple (if i = 0 then base else s!"{base}_{i}"))

meta partial def semPat (mem : Bool) (h : Name) (base : String) (ty : Expr) (i : Nat) :
    RCases.RCasesPatt :=
  if let some (a, b) := ty.and? then
    let (pa, k) := (factPat mem s!"{base}{i}" a).run 0
    .tuple .missing [pa, semPat mem h base b (if k = 0 then i else i + 1)]
  else
    .one .missing h

/-- Takes what `sem_simp` left in `h` apart: the `i`-th instruction's equation is `ei` (an
instruction that leaves none is not counted), or `xi` after `with x`; what says a cell is in
the memory is cleared, and `h` is what follows the last. With `sem_split_mem`, that the address
the `i`-th instruction reads through is in the memory is kept, as `xim`. -/
elab "sem_split " h:ident " with " x:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← inferType (← getLocalDeclFromUserName h.getId).toExpr)
  replaceMainGoal (← RCases.rcases #[(none, h)]
    (semPat false h.getId x.getId.eraseMacroScopes.toString ty 0) (← getMainGoal))

@[inherit_doc tacticSem_split_With_]
elab "sem_split_mem " h:ident " with " x:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← inferType (← getLocalDeclFromUserName h.getId).toExpr)
  replaceMainGoal (← RCases.rcases #[(none, h)]
    (semPat true h.getId x.getId.eraseMacroScopes.toString ty 0) (← getMainGoal))

/-- `sem_split h with e`. -/
macro "sem_split " h:ident : tactic => `(tactic| sem_split $h with $(mkIdent `e))

end ZkLeanVM.Guest
