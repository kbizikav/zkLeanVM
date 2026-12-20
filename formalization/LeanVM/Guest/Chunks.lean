module

public meta import Lean.Meta.Tactic.Simp
public import LeanVM.Guest.Logic

@[expose] public section

/-!
# A program of a real size, read in chunks

`Guest/Tiny` reads a program by a lemma for each instruction; a real guest has `2^17`. Here a
program is the concatenation of chunks of 256 instructions (`ofChunks`), an instruction is in
its chunk (`ofChunks_get`), and the simp set `guest_code` reads the instruction at a numeral by
a simproc that takes it from the chunk's definition (`readCode`), the kernel checking that
there; a jump's target is read as a number by another (`readVal`).
`tools/gen_program.py --chunks` writes the chunks.
-/

namespace LeanVM.Guest

open LeanVMStatement

/-- The instruction at `n`, in chunks of 256. -/
def look (cs : List (Array Instruction)) (n : ℕ) : Option Instruction :=
  (cs[n / 256]?).bind (·[n % 256]?)

/-- The program of chunks of instructions, one after another. -/
def ofChunks (cs : List (Array Instruction)) : Program := ⟨(cs.flatMap Array.toList).toArray⟩

theorem flat_get (cs : List (Array Instruction)) (hs : ∀ c ∈ cs, c.size = 256) : ∀ n,
    (cs.flatMap Array.toList)[n]? = (cs[n / 256]?).bind (·[n % 256]?) := by
  induction cs with
  | nil => intro n; simp
  | cons c cs ih =>
    intro n
    have hc : c.toList.length = 256 := by simpa using hs c (by simp)
    rw [List.flatMap_cons]
    by_cases hn : n < 256
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
      simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = 256 + k := ⟨n - 256, by omega⟩
      rw [List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left,
        ih (fun c h => hs c (List.mem_cons_of_mem _ h))]
      have e1 : (256 + k) / 256 = k / 256 + 1 := by omega
      have e2 : (256 + k) % 256 = k % 256 := by omega
      rw [e1, e2, List.getElem?_cons_succ]

/-- **An instruction of a program in chunks is read in its chunk.** -/
theorem ofChunks_get {cs : List (Array Instruction)} (hs : cs.all (·.size == 256) = true)
    (n : ℕ) (x : Instruction) (h : look cs n = some x) : (ofChunks cs).code[n]? = some x := by
  rw [← h, look, ← flat_get cs (by simpa using hs) n]
  simp [ofChunks]
theorem ofChunks_size {cs : List (Array Instruction)} (hs : cs.all (·.size == 256) = true) :
    (ofChunks cs).code.size = 256 * cs.length := by
  have hs' : ∀ c ∈ cs, c.size = 256 := by simpa using hs
  clear hs
  simp only [ofChunks, List.size_toArray]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, ih fun c h => hs' c (List.mem_cons_of_mem _ h),
      Array.length_toList, hs' c (by simp), List.length_cons]
    omega

open Lean Meta

/-- The `i`-th element of a list given by its elements, as the elaborator leaves a long one:
in pieces named by `have`. -/
meta partial def listNth (e : Expr) (i : Nat) : Option Expr :=
  match e with
  | .letE _ _ v b _ => listNth (b.instantiate1 v) i
  | .mdata _ e => listNth e i
  | _ =>
    match_expr e with
    | List.cons _ a tl => if i = 0 then some a else listNth tl (i - 1)
    | _ => none

/-- The `i`-th element of an array given by its elements. -/
meta def arrayNth (e : Expr) (i : Nat) : Option Expr :=
  match_expr e with
  | List.toArray _ l => listNth l i
  | _ => none

/-- **The instruction at a program counter**, of a program `X.program` given in chunks `X.c0`,
`X.c1`, … with `X.code_at` (`ofChunks_get`): read off the chunk's definition, the kernel
checking it there. -/
simproc [guest_code] readCode (GetElem?.getElem? (LeanVMStatement.Program.code _) _) := fun e => do
  let_expr GetElem?.getElem? _ _ _ _ _ coll idx := e | return .continue
  let some n := idx.nat? | return .continue
  let_expr LeanVMStatement.Program.code p := coll | return .continue
  let .const pname _ := p | return .continue
  let pre := pname.getPrefix
  let some ci := (← getEnv).find? (pre ++ Name.mkSimple s!"c{n / 256}") | return .continue
  let some v := ci.value? | return .continue
  let some x := arrayNth v (n % 256) | return .continue
  let r ← mkAppM ``Option.some #[x]
  return .done { expr := r, proof? := mkApp3 (mkConst (pre ++ `code_at)) idx x (← mkEqRefl r) }

/-- **A field element given by a number below `P`, as a number**: a jump's target read as a
program counter. -/
simproc [guest_code] readVal (Fin.val (_ : LeanVMStatement.F)) := fun e => do
  let_expr Fin.val _ x := e | return .continue
  let some n := x.nat? | return .continue
  unless n < 2130706433 do return .continue
  let r := mkNatLit n
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

/-! ## Addresses

An address is a cell's content or the frame, and a number: the sums of numbers are computed and
a number is put last, so that an address has one form (with `add_assoc`). -/

/-- **A sum of two field elements given by numbers, as one.** -/
simproc [guest_code] addLit ((_ : LeanVMStatement.F) + _) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ a b := e | return .continue
  let some x := a.nat? | return .continue
  let some y := b.nat? | return .continue
  let r ← mkNumeral (mkConst ``LeanVMStatement.F) ((x + y) % 2130706433)
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

/-- **A number before what is not one goes after it.** -/
simproc [guest_code] swapLit ((_ : LeanVMStatement.F) + _) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ a b := e | return .continue
  if a.nat?.isNone || b.nat?.isSome then return .continue
  return .visit { expr := ← mkAppM ``HAdd.hAdd #[b, a], proof? := ← mkAppM ``add_comm #[a, b] }

/-- **A number in the field, as a field element given by a number.** -/
simproc [guest_code] natToFLit (LeanVMStatement.natToF _) := fun e => do
  let_expr LeanVMStatement.natToF x := e | return .continue
  let some n := x.nat? | return .continue
  let r ← mkNumeral (mkConst ``LeanVMStatement.F) (n % 2130706433)
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

attribute [guest_code] add_assoc

end LeanVM.Guest
