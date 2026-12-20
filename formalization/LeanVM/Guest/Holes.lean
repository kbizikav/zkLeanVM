module

public meta import Lean.Meta.Tactic.Simp
public import LeanVM.Guest.Chunks

@[expose] public section

/-!
# A program in chunks, with some instructions left as parameters

A compiled program can hold constants that the compiler took from other programs: the node
holds the capacities of the two step programs it reads. A proof about its code should hold
whatever those constants are, so that it holds for the node of any two step programs.

`withHoles` puts other instructions at some program counters of a program. A program
`X.program k` of chunks `X.c0`, `X.c1`, … with the instructions `X.holes k` put in has its
instructions read by the simproc `readHole` in the simp set `guest_code`, as `readCode` reads
those of a program without holes: from `X.holes k` at a hole (`X.hole_at`), else from the chunk
(`X.code_at`), the kernel checking either.
`tools/gen_program.py --chunks DIR --holes CAPS.json` writes such a program.
-/

namespace LeanVM.Guest

open LeanVMStatement

/-- The instructions of `base`, with those at the program counters of `hs` replaced. -/
def withHoles (base : Array Instruction) (hs : List (ℕ × Instruction)) : Array Instruction :=
  Array.ofFn fun i : Fin base.size => (hs.lookup i.1).getD base[i]

theorem withHoles_size (base : Array Instruction) (hs : List (ℕ × Instruction)) :
    (withHoles base hs).size = base.size :=
  Array.size_ofFn

theorem withHoles_get {base : Array Instruction} {hs : List (ℕ × Instruction)} {n : ℕ}
    (h : hs.lookup n = none) : (withHoles base hs)[n]? = base[n]? := by
  by_cases hn : n < base.size
  · simp [withHoles, hn, h]
  · simp [withHoles, hn]

theorem withHoles_get_hole {base : Array Instruction} {hs : List (ℕ × Instruction)} {n : ℕ}
    {x : Instruction} (hn : n < base.size) (h : hs.lookup n = some x) :
    (withHoles base hs)[n]? = some x := by
  simp [withHoles, hn, h]

/-- **An instruction of a program in chunks with holes, not at a hole**, is the chunk's. Stated
of any `p` equal to the program, so that a generated program's lemma only instantiates it. -/
theorem withHoles_code_at {p : Program} {cs : List (Array Instruction)} {hs : List (ℕ × Instruction)}
    (hp : p = ⟨withHoles (ofChunks cs).code hs⟩) (hsz : cs.all (·.size == 256) = true) (n : ℕ)
    (x : Instruction) (h : look cs n = some x) (hn : hs.lookup n = none) : p.code[n]? = some x := by
  subst hp
  exact (withHoles_get hn).trans (ofChunks_get hsz n x h)

/-- **An instruction of a program in chunks with holes, at a hole**, is the one put there. -/
theorem withHoles_hole_at {p : Program} {cs : List (Array Instruction)} {hs : List (ℕ × Instruction)}
    (hp : p = ⟨withHoles (ofChunks cs).code hs⟩) (hsz : cs.all (·.size == 256) = true) (n : ℕ)
    (x : Instruction) (hn : Nat.blt n (256 * cs.length) = true) (h : hs.lookup n = some x) :
    p.code[n]? = some x := by
  subst hp
  exact withHoles_get_hole ((ofChunks_size hsz).symm ▸ Nat.blt_eq.mp hn) h

theorem withHoles_code_size {p : Program} {cs : List (Array Instruction)}
    {hs : List (ℕ × Instruction)} (hp : p = ⟨withHoles (ofChunks cs).code hs⟩)
    (hsz : cs.all (·.size == 256) = true) : p.code.size = 256 * cs.length := by
  subst hp
  exact (withHoles_size _ _).trans (ofChunks_size hsz)

open Lean Meta

/-- The holes `(pc, instruction)` of a list given by its elements. -/
meta partial def holesOf (e : Expr) : List (Nat × Expr) :=
  match e with
  | .letE _ _ v b _ => holesOf (b.instantiate1 v)
  | .mdata _ e => holesOf e
  | _ =>
    match_expr e with
    | List.cons _ a tl =>
      match_expr a with
      | Prod.mk _ _ n x => match n.nat? with
        | some n => (n, x) :: holesOf tl
        | none => holesOf tl
      | _ => holesOf tl
    | _ => []

/-- **The instruction at a program counter**, of a program `X.program k` given in chunks with
the holes `X.holes k`: at a hole the instruction put there (`X.hole_at`, which takes the hole's
program counter to be below `256 * X.chunks.length` by `Nat.blt`), else the chunk's
(`X.code_at`), the kernel checking that the program counter is a hole or not. -/
simproc [guest_code] readHole (GetElem?.getElem? (LeanVMStatement.Program.code _) _) := fun e => do
  let_expr GetElem?.getElem? _ _ _ _ _ coll idx := e | return .continue
  let some n := idx.nat? | return .continue
  let_expr LeanVMStatement.Program.code p := coll | return .continue
  let .app (.const pname _) k := p | return .continue
  let pre := pname.getPrefix
  let some hi := (← getEnv).find? (pre ++ `holes) | return .continue
  let some hv := hi.value? | return .continue
  let holes := holesOf (hv.beta #[k])
  if let some (_, x) := holes.find? (·.1 == n) then
    let r ← mkAppM ``Option.some #[x]
    let lt ← mkEqRefl (mkConst ``Bool.true)
    return .done { expr := r, proof? := mkAppN (mkConst (pre ++ `hole_at)) #[k, idx, x, lt, ← mkEqRefl r] }
  let some ci := (← getEnv).find? (pre ++ Name.mkSimple s!"c{n / 256}") | return .continue
  let some v := ci.value? | return .continue
  let some x := arrayNth v (n % 256) | return .continue
  let r ← mkAppM ``Option.some #[x]
  let none_ ← mkAppOptM ``Option.none #[mkConst ``LeanVMStatement.Instruction]
  return .done { expr := r, proof? := mkAppN (mkConst (pre ++ `code_at)) #[k, idx, x, ← mkEqRefl r, ← mkEqRefl none_] }

end LeanVM.Guest
