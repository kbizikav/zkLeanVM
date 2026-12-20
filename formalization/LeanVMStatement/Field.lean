module

@[expose] public section

/-!
# The fields

KoalaBear `F = Z/p`, `p = 2^31 - 2^24 + 1`, and its extension `EF = F[X]/(X^5 + X^2 - 1)`, as the
Rust has them (`leanvm/crates/backend/koala-bear`: `KoalaBear`, `QuinticExtensionFieldKB`,
`quintic_extension/extension.rs`: "Irreducible polynomial: X^5 + X^2 - 1").

Only Lean's core is imported: this file is part of the statement.
-/

namespace LeanVMStatement

/-- The KoalaBear prime, `2^31 - 2^24 + 1`. -/
def P : Nat := 2130706433

instance : NeZero P := ⟨by decide⟩

/-- The base field: the integers modulo `P`, with `Fin`'s modular `+`, `-` and `*`. -/
abbrev F : Type := Fin P

/-- `n` in the field. -/
def natToF (n : Nat) : F := ⟨n % P, Nat.mod_lt _ (by decide)⟩

/-- `a ^ n`, by squaring. -/
def F.pow (a : F) (n : Nat) : F :=
  if _h : n = 0 then 1
  else
    let half := F.pow (a * a) (n / 2)
    if n % 2 = 1 then a * half else half
termination_by n
decreasing_by omega

/-- The inverse of a nonzero element (`a ^ (P - 2)`); 0 for 0. -/
def F.inv (a : F) : F := a.pow (P - 2)

/-- The extension field's elements, by their coefficients on `1, X, X^2, X^3, X^4`: the order in
which the VM's memory holds them (five consecutive cells). -/
structure EF where
  c0 : F
  c1 : F
  c2 : F
  c3 : F
  c4 : F
  deriving DecidableEq, Repr

namespace EF

/-- A base-field element in the extension. -/
def ofBase (a : F) : EF := ⟨a, 0, 0, 0, 0⟩

instance : Zero EF := ⟨ofBase 0⟩
instance : One EF := ⟨ofBase 1⟩

instance : Add EF := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩⟩
instance : Sub EF := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩⟩

/-- The product modulo `X^5 + X^2 - 1`: with `d_k` the coefficient of `X^k` in the product of the
two polynomials, `X^5 = 1 - X^2`, `X^6 = X - X^3`, `X^7 = X^2 - X^4` and `X^8 = X^3 + X^2 - 1`. -/
instance : Mul EF := ⟨fun a b =>
  let d0 := a.c0 * b.c0
  let d1 := a.c0 * b.c1 + a.c1 * b.c0
  let d2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let d3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let d4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let d5 := a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1
  let d6 := a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2
  let d7 := a.c3 * b.c4 + a.c4 * b.c3
  let d8 := a.c4 * b.c4
  ⟨d0 + d5 - d8, d1 + d6, d2 - d5 + d7 + d8, d3 - d6 + d8, d4 - d7⟩⟩

instance : Neg EF := ⟨fun a => 0 - a⟩

/-- `a ^ n`, by squaring. -/
def pow (a : EF) (n : Nat) : EF :=
  if _h : n = 0 then 1
  else
    let half := pow (a * a) (n / 2)
    if n % 2 = 1 then a * half else half
termination_by n
decreasing_by omega

/-- The inverse of a nonzero element (`a ^ (P^5 - 2)`); 0 for 0. -/
def inv (a : EF) : EF := a.pow (P ^ 5 - 2)

/-- The coefficients, in the order the transcript and the memory hold them. -/
def toList (a : EF) : List F := [a.c0, a.c1, a.c2, a.c3, a.c4]

end EF

end LeanVMStatement
