module

@[expose] public section

/-!
# ABI round trips for the two hand-written memory codecs

The input to the encoder is an arbitrary word per field and an arbitrary
payload per dynamic field. The first word of a dynamic field is its length.
Treating the rest as opaque also covers the padded final word of a bytes
buffer. Offsets on the wire are byte offsets. The layout numbers a whole
dynamic field as one segment, independently of its runtime size.
-/

namespace ZkSolidity.Wire

structure Data where
  head : Nat → Nat
  tail : Nat → List Nat

inductive Segment
  | word (field : Nat)
  | block (field : Nat)
  | offset (words : Nat)
  | rel (base target : Nat)
  deriving DecidableEq, Repr

abbrev Layout := List Segment

def size (d : Data) : Segment → Nat
  | .block i => 1 + (d.tail i).length
  | _ => 1

def position (w : Layout) (d : Data) (idx : Nat) : Nat :=
  ((w.take idx).map (size d)).sum

def emit (w : Layout) (d : Data) : Segment → List Nat
  | .word i => [d.head i]
  | .block i => d.head i :: d.tail i
  | .offset n => [32 * n]
  | .rel a b => [32 * (position w d b - position w d a)]

def encode (w : Layout) (d : Data) : List Nat := w.flatMap (emit w d)

inductive Kind where
  | scalar
  | array
  | bytes
  deriving Repr, DecidableEq

def Kind.words (kind : Kind) (head : Nat) : Nat :=
  match kind with
  | .scalar => 1
  | .array => 1 + head
  | .bytes => 1 + (head + 31) / 32

/-- Each step loads a relative byte offset from the current tuple head.
The final displacement names the word or the start of the dynamic array. -/
structure Path where
  through : List Nat
  slot : Nat
  kind : Kind
  deriving Repr

def follow (buf : List Nat) (base : Nat) : List Nat → Option Nat
  | [] => some base
  | k :: rest => do
    let x ← buf[base+k]?
    follow buf (base + x / 32) rest

def recover (buf : List Nat) (p : Path) : Option (List Nat) := do
  let atWord ← follow buf 0 p.through
  let start := atWord + p.slot
  let head ← buf[start]?
  pure ((buf.drop start).take (p.kind.words head))

def fixed : Segment → Bool
  | .block _ => false
  | _ => true

/-- A constant displacement cannot skip a segment of unknown width. -/
def step (w : Layout) (i n : Nat) : Option Segment := do
  guard (((w.drop i).take n).all fixed)
  w[i+n]?

def destination (w : Layout) (i : Nat) : Segment → Option Nat
  | .rel a b => if a = i ∧ i ≤ b then some b else none
  | .offset n => if ((w.drop i).take n).all fixed ∧ i+n ≤ w.length then some (i+n) else none
  | _ => none

def resolve (w : Layout) (i : Nat) : List Nat → Option Nat
  | [] => some i
  | k :: rest => do
    let b ← destination w i (← step w i k)
    resolve w b rest

def target (w : Layout) (p : Path) : Option Segment := do
  let i ← resolve w 0 p.through
  step w i p.slot

def expected (i : Nat) (kind : Kind) : Segment :=
  if kind = .scalar then .word i else .block i

def field (d : Data) (i : Nat) (kind : Kind) : List Nat :=
  if kind = .scalar then [d.head i] else d.head i :: d.tail i

/-- Length words in the caller's memory use bytes for the challenger
buffer and element counts for every other array. -/
def Sized (d : Data) (i : Nat) (kind : Kind) : Prop :=
  kind.words (d.head i) = (field d i kind).length

def correct (w : Layout) (paths : List Path) : Bool :=
  paths.zipIdx.all fun (p, i) => decide (target w p = some (expected i p.kind))

private theorem width (w : Layout) (d : Data) (xs : Layout) :
    (xs.flatMap (emit w d)).length = (xs.map (size d)).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    cases e <;> simp [emit, size, Nat.add_comm]

private theorem lookup {w : Layout} {i : Nat} {e : Segment}
    (atIndex : w[i]? = some e) (d : Data) :
    ∃ rest, (encode w d).drop (position w d i) = emit w d e ++ rest := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
  refine ⟨(w.drop (i+1)).flatMap (emit w d), ?_⟩
  have split : w = w.take i ++ (w[i] :: w.drop (i+1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  unfold encode position
  conv => lhs; arg 2; arg 2; rw [split]
  rw [List.flatMap_append, ← width w, List.drop_left, List.flatMap_cons]

private theorem fixed_pos {w : Layout} {d : Data} {i n : Nat}
    (hf : ((w.drop i).take n).all fixed) (hi : i+n ≤ w.length) :
    position w d (i+n) = position w d i + n := by
  have one : ((w.drop i).take n).map (size d) =
      ((w.drop i).take n).map (fun _ => 1) := by
    apply List.map_congr_left
    intro s hs
    have := List.all_eq_true.mp hf s hs
    cases s <;> simp_all only [fixed, size, Bool.false_eq_true]
  have sum_one (l : Layout) : (l.map (fun _ => 1)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]
  rw [position, List.take_add, List.map_append, List.sum_append, one, sum_one, List.length_take,
    List.length_drop, Nat.min_eq_left (by omega)]
  rfl

private theorem locate {w : Layout} {i n : Nat} {e : Segment} (h : step w i n = some e)
    (d : Data) :
    ∃ rest, (encode w d).drop (position w d i + n) = emit w d e ++ rest := by
  have hf : ((w.drop i).take n).all fixed := by
    by_cases ok : ((w.drop i).take n).all fixed
    · exact ok
    · simp [step, guard, ok] at h
      cases h
  have he : w[i+n]? = some e := by simpa [step, guard, hf] using h
  have hi : i+n < w.length := (List.getElem?_eq_some_iff.mp he).choose
  rw [← fixed_pos hf (Nat.le_of_lt hi)]
  exact lookup he d


private theorem follow_eq {w : Layout} {i j : Nat} {path : List Nat}
    (ok : resolve w i path = some j) (d : Data) :
    follow (encode w d) (position w d i) path = some (position w d j) := by
  induction path generalizing i with
  | nil =>
    cases ok
    rfl
  | cons k path ih =>
    rw [resolve] at ok
    obtain ⟨e, he, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, jump, rest⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨tail, first⟩ := locate he d
    have load : (encode w d)[position w d i + k]? = (emit w d e).head? := by
      rw [← List.head?_drop, first]
      cases e <;> rfl
    rw [follow, load]
    cases e with
    | word _ | block _ => cases jump
    | rel a t =>
      simp [destination] at jump
      obtain ⟨⟨rfl, le⟩, rfl⟩ := jump
      have mono : position w d a ≤ position w d t := by
        have h : t = a + (t - a) := by omega
        conv => rhs; rw [position, h, List.take_add, List.map_append, List.sum_append]
        exact Nat.le_add_right _ _
      simpa only [emit, List.head?_cons, Option.bind_eq_bind, Option.bind_some,
        Nat.mul_div_cancel_left _ (by decide : 0 < 32), Nat.add_sub_of_le mono] using ih rest
    | offset n =>
      simp [destination] at jump
      obtain ⟨⟨hf, hi⟩, rfl⟩ := jump
      simpa only [emit, List.head?_cons, Option.bind_eq_bind, Option.bind_some,
        Nat.mul_div_cancel_left _ (by decide : 0 < 32), fixed_pos (List.all_eq_true.mpr hf) hi] using ih rest

/-- Every field is read from the actual sequence of ABI words, for all
payload lengths. The conclusion includes every word of the payload. -/
theorem round_trip {w : Layout} {paths : List Path} (ok : correct w paths) (d : Data)
    {p : Path} {i : Nat} (atField : (p, i) ∈ paths.zipIdx) :
    Sized d i p.kind → recover (encode w d) p = some (field d i p.kind) := by
  intro len
  unfold Sized at len
  have h : target w p = some (expected i p.kind) :=
    of_decide_eq_true (List.all_eq_true.mp ok (p, i) atField)
  obtain ⟨j, steps, last⟩ := Option.bind_eq_some_iff.mp h
  have start : position w d 0 = 0 := rfl
  have path := follow_eq steps d
  rw [start] at path
  obtain ⟨tail, payload⟩ := locate last d
  have emits : emit w d (expected i p.kind) = field d i p.kind := by
    cases hd : p.kind <;> rfl
  have first : (encode w d)[position w d j + p.slot]? = some (d.head i) := by
    rw [← List.head?_drop, payload, emits]
    cases hd : p.kind <;> rfl
  simp only [recover, path, Option.bind_eq_bind, Option.bind_some, first, payload, emits, len,
    List.take_left]
  rfl

end ZkSolidity.Wire
