module

public import Std.Data.TreeMap
public import ZkLeanVM.Terminal.Final

@[expose] public section

/-!
# Reading a Keccak commitment from the recorded oracle queries

The tree hashes internal children as 30 big-endian bytes and two zeros. Leaves
use four big-endian bytes per field element. Reject non-canonical encodings before
descending, including the sibling which the extractor does not visit.
-/

namespace ZkLeanVM.Extract.HashLog

open ZkStatement ZkStatement.Verifier ZkLeanVM.Terminal
open ZkLeanVM.Fs (Word)

private theorem pack_limbs (a b c d : F)
    (ha : a.val < 2^30) (hb : b.val < 2^30) (hc : c.val < 2^30) (hd : d.val < 2^30) :
    limbs4 (natOfBE (beOfNat 15 (pack4 [a, b, c, d]))) = [a, b, c, d] := by
  rw [natOfBE_beOfNat]
  have lt : pack4 [a, b, c, d] < 256 ^ 15 := by
    norm_num [pack4] at *
    omega
  rw [Nat.mod_eq_of_lt lt]
  simp only [limbs4, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.cons.injEq, and_true]
  suffices ∀ y : F, ∀ i : ℕ, (pack4 [a, b, c, d] / 2 ^ (30 * (3 - i))) % 2 ^ 30 = y.val →
      natToF (pack4 [a, b, c, d] / 2 ^ (30 * (3 - i)) % 2 ^ 30) = y by
    refine ⟨this _ 0 ?_, this _ 1 ?_, this _ 2 ?_, this _ 3 ?_⟩ <;>
      norm_num [pack4] at * <;> omega
  intro y i e
  exact Fin.ext (by rw [e]; exact Nat.mod_eq_of_lt y.isLt)

theorem encode_decode {v : List F} {w : List UInt8} (h : decode240 v = some w) :
    encode240 w = v := by
  obtain ⟨size, fit, rfl⟩ := decode240_eq h
  obtain ⟨a, b, c, d, e, f, g, i, rfl⟩ := exists_eight size
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at fit
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hi⟩ := fit
  rw [encode240_eq, List.append_assoc,
    List.take_left' (length_beOfNat _ _), List.drop_left' (length_beOfNat _ _),
    List.take_left' (length_beOfNat _ _)]
  exact congrArg₂ List.append (pack_limbs a b c d ha hb hc hd) (pack_limbs e f g i he hf hg hi)

def scalars : List UInt8 → List F
  | a :: b :: c :: d :: rest => natToF (natOfBE [a, b, c, d]) :: scalars rest
  | _ => []

private theorem scalars_spec (xs : List F) : scalars (xs.flatMap beBytes) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change natToF (natOfBE (beOfNat 4 x.val)) :: scalars (xs.flatMap beBytes) = x :: xs
    have bound : x.val < 256 ^ 4 := x.isLt.trans (by decide : P < 256 ^ 4)
    rw [ih, natOfBE_beOfNat, Nat.mod_eq_of_lt bound]
    exact congrArg (· :: xs) (Fin.ext (Nat.mod_eq_of_lt x.isLt))

def leaf (input : List UInt8) : Option (List F) :=
  let xs := scalars input.tail
  if input = 0 :: xs.flatMap beBytes then some xs else none

theorem leaf_iff {input : List UInt8} {xs : List F} :
    leaf input = some xs ↔ input = 0 :: xs.flatMap beBytes := by
  refine ⟨?_, fun h => by simp [leaf, h, scalars_spec]⟩
  unfold leaf
  simp only
  split
  · next eq => intro same; cases same; exact eq
  · simp

def children (input : List UInt8) : Option (List F × List F) :=
  let left := encode240 (input.tail.take 32)
  let right := encode240 (input.tail.drop 32)
  match decode240 left, decode240 right with
  | some l, some r => if input = 1 :: l ++ r then some (left, right) else none
  | _, _ => none

theorem children_iff {input : List UInt8} {left right : List F} :
    children input = some (left, right) ↔ ∃ l r, decode240 left = some l ∧
      decode240 right = some r ∧ input = 1 :: l ++ r := by
  constructor
  · unfold children
    simp only
    split
    · next l r hl hr =>
      split
      · next tag => intro hit; cases hit; exact ⟨l, r, hl, hr, tag⟩
      · simp
    · simp
  · rintro ⟨l, r, hl, hr, rfl⟩
    simp [children, List.take_left' (length_of_decode240 hl),
      List.drop_left' (length_of_decode240 hl), encode_decode hl, encode_decode hr, hl, hr]

abbrev Index := Std.TreeMap (List F) (List UInt8)

def index (log : HLog) : Index :=
  log.foldr (fun e m => m.insert (encode240 e.2) e.1) ∅

theorem index_size (log : HLog) : (index log).size ≤ log.length := by
  induction log with
  | nil => simp [index]
  | cons e log ih =>
    exact Std.TreeMap.size_insert_le (t := index log) |>.trans (Nat.add_le_add_right ih 1)

variable {log E : HLog}

private theorem lookup (ok : NoAcc E) (sub : ∀ e ∈ log, e ∈ E)
    {root : List F} {x : List UInt8} :
    (index log)[root]? = some x ↔ ∃ d, (x, d) ∈ log ∧ encode240 d = root := by
  induction log with
  | nil => simp [index]
  | cons e log ih =>
    change ((index log).insert (encode240 e.2) e.1)[root]? = some x ↔ _
    simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
    split
    · next key =>
      constructor
      · intro same
        rw [← Option.some.inj same]
        exact ⟨e.2, List.mem_cons_self .., key⟩
      · rintro ⟨d, mem, eq⟩
        have same := ok.encode_inj e (sub _ (List.mem_cons_self ..))
          (x, d) (sub _ mem) (key.trans eq.symm)
        exact congrArg some (congrArg Prod.fst same)
    · next ne =>
      rw [ih (fun p hp => sub p (List.mem_cons_of_mem _ hp))]
      refine ⟨fun ⟨d, mem, eq⟩ => ⟨d, List.mem_cons_of_mem _ mem, eq⟩, ?_⟩
      rintro ⟨d, mem, eq⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · contradiction
      exact ⟨d, mem, eq⟩

/-- One lookup per level and one for the leaf. -/
def word (m : Index) (root : List F) : Word := fun h j => descend m root h j
where
  descend (m : Index) (root : List F) : ℕ → ℕ → Option (List F)
    | 0, j => if j = 0 then m[root]?.bind leaf else none
    | h + 1, j => m[root]?.bind fun bytes => (children bytes).bind fun pair =>
      if j < 2 ^ h then descend m pair.1 h j else descend m pair.2 h (j - 2 ^ h)

/-- A terminal proof fixes its leaf width. Check the size with one byte
of lookahead before decoding any field elements from an untrusted query. -/
def leafAtWidth (cells : ℕ) (input : List UInt8) : Option (List F) :=
  let size := 4 * cells + 1
  if (input.take (size + 1)).length = size then leaf input else none

private theorem leafAtWidth_eq (cells : ℕ) (input : List UInt8) :
    leafAtWidth cells input = (leaf input).filter (fun xs => xs.length == cells) := by
  simp only [leafAtWidth, List.length_take]
  cases h : leaf input with
  | none => simp
  | some xs =>
    have len : input.length = 4 * xs.length + 1 := by
      rw [leaf_iff.mp h, List.length_cons, length_flatMap_beBytes]
    by_cases size : xs.length = cells
    · simp [Option.filter, len, size]
    · rw [ite_eq_right (by omega)]
      simp [Option.filter, size]

def read (cells : ℕ) (m : Index) (root : List F) : ℕ → ℕ → ℕ × Option (List F)
  | 0, j => if j = 0 then (1, m[root]?.bind (leafAtWidth cells)) else (0, none)
  | h + 1, j =>
    match m[root]?.bind children with
    | none => (1, none)
    | some (l, r) =>
      let next := if j < 2 ^ h then read cells m l h j else read cells m r h (j - 2 ^ h)
      (next.1 + 1, next.2)

theorem lookups (cells : ℕ) (m : Index) (root : List F) (h j : ℕ) :
    (read cells m root h j).1 ≤ h + 1 := by
  induction h generalizing root j with
  | zero => rw [read]; split <;> simp
  | succ h ih =>
    rw [read]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · split <;> exact Nat.succ_le_succ (ih _ _)

/-- Even with a malformed log, early rejection gives exactly the same
leaf as the unrestricted lookup followed by the verifier's width check. -/
theorem read_eq (cells : ℕ) (m : Index) (root : List F) (h j : ℕ) :
    (read cells m root h j).2 = (word m root h j).filter (fun xs => xs.length == cells) := by
  unfold word
  induction h generalizing root j with
  | zero =>
    rw [read, word.descend]
    split
    · cases m[root]? <;> simp [leafAtWidth_eq]
    · rfl
  | succ h ih =>
    rw [read, word.descend]
    cases m[root]? with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases children x with
      | none => rfl
      | some pair =>
        obtain ⟨l, r⟩ := pair
        simp only [Option.bind_some]
        split <;> exact ih _ _

def wordAtWidth (cells : ℕ) (m : Index) (root : List F) : Word :=
  fun h j => (read cells m root h j).2

theorem word_sound (ok : NoAcc E) (sub : ∀ e ∈ log, e ∈ E)
    {root : List F} {h j : ℕ} {xs : List F} (hit : word (index log) root h j = some xs) :
    Opens log root h j xs ∧ j < 2 ^ h := by
  unfold word at hit
  induction h generalizing root j with
  | zero =>
    rw [word.descend] at hit
    split at hit
    · next hj =>
      obtain ⟨x, entry, leafOk⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨d, mem, rfl⟩ := (lookup ok sub).mp entry
      rw [leaf_iff.mp leafOk] at mem
      subst j
      exact ⟨.leaf mem, by decide⟩
    · contradiction
  | succ h ih =>
    rw [word.descend] at hit
    obtain ⟨x, entry, next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨d, mem, rfl⟩ := (lookup ok sub).mp entry
    obtain ⟨⟨left, right⟩, pair, go⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨l, r, hl, hr, rfl⟩ := children_iff.mp pair
    split at go
    · obtain ⟨path, lt⟩ := ih go
      exact ⟨.left path lt hl hr mem, by rw [pow_succ]; omega⟩
    · obtain ⟨path, lt⟩ := ih go
      exact ⟨by simpa only [Nat.sub_add_cancel (by omega : 2 ^ h ≤ j)] using
        Opens.right path lt hl hr mem, by rw [pow_succ]; omega⟩

theorem word_complete (ok : NoAcc E) (sub : ∀ e ∈ log, e ∈ E)
    {root : List F} {h j : ℕ} {xs : List F} (path : Opens log root h j xs) :
    word (index log) root h j = some xs := by
  unfold word
  induction path with
  | leaf mem =>
    rw [word.descend, ite_eq_left rfl, (lookup ok sub).mpr ⟨_, mem, rfl⟩, Option.bind_some]
    exact leaf_iff.mpr rfl
  | left _ lt hl hr mem ih =>
    rw [word.descend, (lookup ok sub).mpr ⟨_, mem, rfl⟩, Option.bind_some,
      children_iff.mpr ⟨_, _, hl, hr, rfl⟩, Option.bind_some, ite_eq_left lt]
    exact ih
  | right _ _ hl hr mem ih =>
    rw [word.descend, (lookup ok sub).mpr ⟨_, mem, rfl⟩, Option.bind_some,
      children_iff.mpr ⟨_, _, hl, hr, rfl⟩, Option.bind_some, ite_eq_right (by omega),
      Nat.add_sub_cancel]
    exact ih

theorem word_eq (ok : NoAcc E) (sub : ∀ e ∈ log, e ∈ E) (root : List F) :
    word (index log) root = Terminal.wordIn log root := by
  funext h j
  cases hit : word (index log) root h j with
  | some xs => exact (wordIn_of_opens ok sub (word_sound ok sub hit).1).symm
  | none =>
    cases w : Terminal.wordIn log root h j with
    | none => rfl
    | some xs =>
      have eq := word_complete ok sub (opens_of_wordIn w)
      rw [hit] at eq
      contradiction

end ZkLeanVM.Extract.HashLog
