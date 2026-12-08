module

public import ZkStatement.Verifier.Whir

@[expose] public section

/-!
# Masked proofs: the verifier's side of the pads

A masked proof (`zk_piop`) commits, with the witness, to *pads*: random field elements in the last
cells of the committed polynomial. What the plain protocols send in the clear is sent with pads
added, so the verifier holds, in place of a value, an affine form over the pads, and each of its
checks is a form that must vanish. One random combination of the forms is left as a linear claim
on the pads (`PadClaim`), which the hiding opening proves with the evaluation claims.

Transcribed from `leanvm/crates/sub_protocols/src/zk_pads.rs` (`Affine`, `Ledger`, `ZkVerifier`)
and `leanvm/crates/whir/src/zk.rs` (`PadClaim`).
-/

namespace ZkStatement.Verifier

/-- `constant + Σ coefficient · pad[index]`. -/
structure Affine where
  constant : EF
  pads : List (Nat × EF)

namespace Affine

def const (c : EF) : Affine := ⟨c, []⟩

/-- `Σ scale · part`. -/
def combine (parts : List (EF × Affine)) : Affine :=
  parts.foldl
    (fun sum (scale, part) =>
      ⟨sum.constant + scale * part.constant, sum.pads ++ part.pads.map fun (i, c) => (i, scale * c)⟩)
    (const 0)

end Affine

/-- A value the verifier computes with linearly: a field element, or the form of a hidden one. -/
class LinearValue (V : Type) where
  const : EF → V
  /-- `acc + scale · other`. -/
  addScaled : V → EF → V → V

instance : LinearValue EF where
  const c := c
  addScaled acc scale other := acc + scale * other

instance : LinearValue Affine where
  const := Affine.const
  addScaled acc scale other := Affine.combine [(1, acc), (scale, other)]

/-- What the verifier derives from the transcript: the number of pads spent, and the forms that
must vanish. -/
structure Ledger where
  next : Nat := 0
  relations : List Affine := []

/-- The form of a masked sumcheck's mask, summed over the hypercube. The mask is `Σ_j p_j(x_j)`;
pad `first + j (degree + 1) + c` is the coefficient of `X^c` in `p_j`. -/
def maskSum (first nRounds degree : Nat) : Affine :=
  let scale := (EF.ofBase 2).pow (nRounds - 1)
  ⟨0, (List.range (nRounds * (degree + 1))).map fun i =>
    (first + i, if i % (degree + 1) = 0 then scale + scale else scale)⟩

/-- The plain summand at the challenges, from the masked sumcheck's last value `value`. -/
def unmask (first degree : Nat) (eps : EF) (challenges : List EF) (value : EF) : Affine :=
  let scale := eps.inv
  ⟨scale * value, challenges.zipIdx.flatMap fun (r, j) =>
    (powers r (degree + 1)).zipIdx.map fun (power, c) =>
      (first + j * (degree + 1) + c, 0 - scale * power)⟩

/-- A claim on the pads. Pad `j` is the multilinear extension, at `zeta`, of the `2^|zeta|` cells
of the committed polynomial from `firstCell + j · 2^|zeta|`. The claim: `⟨pads, covector⟩ =
target`, and value `i` of the statement, in order, is the evaluation it names plus
`coefficient · pad` (`corrections[i]`). -/
structure PadClaim where
  firstCell : Nat
  zeta : List EF
  covector : List EF
  target : EF
  corrections : List (Option (Nat × EF))

/-- The verifier of a masked proof: the transcript's, with a ledger. -/
abbrev ZkM (m : Type → Type) : Type → Type := StateT Ledger (VerifierM m)

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

/-- The index of the first of `n` pads not yet spent. -/
def alloc (n : Nat) : ZkM m Nat :=
  modifyGet fun ledger => (ledger.next, { ledger with next := ledger.next + n })

/-- A check: `form` must vanish. -/
def assertZero (form : Affine) : ZkM m Unit :=
  modify fun ledger => { ledger with relations := ledger.relations ++ [form] }

/-- Reads a hidden value: what is sent is the value plus a pad. -/
def readSealed : ZkM m Affine := do
  let pad ← alloc 1
  let sent ← (nextEF π : VerifierM m EF)
  pure ⟨sent, [(pad, 0 - 1)]⟩

/-- A masked sumcheck of `claim`: the plain one on `eps · summand + mask`. The challenges, and the
form of the plain summand there. -/
def zkSumcheck (nRounds degree : Nat) (claim : Affine) : ZkM m (List EF × Affine) := do
  let first ← alloc (nRounds * (degree + 1))
  let (eps, value, point, last) ← (do
    require (nRounds > 0)
    duplex π
    let eps ← sampleEF π
    let value ← nextEF π
    let (point, last) ← verifySumcheck π value nRounds degree 0
    -- the mask is divided out
    require (eps != 0)
    pure (eps, value, point, last) : VerifierM m (EF × EF × List EF × EF))
  assertZero (Affine.combine [(eps, claim), (1, maskSum first nRounds degree), (0 - value, .const 1)])
  pure (point, unmask first degree eps point last)

/-- `len` hidden values `v` opened on a line, for a check `y = f(v)` with `f` of degree at most
`degree`: the coefficients of `t ↦ f(v + t m)` are read sealed (`m` pads), then `t` is sampled and
`w = v + t m` read. The forms of the values, `w - t m`, and of `f(v)`. -/
def line (len degree : Nat) (f : List EF → EF) : ZkM m (List Affine × Affine) := do
  let direction ← alloc len
  let coefficients ← alloc degree
  let (sent, t, w) ← (do
    let sent ← nextEFs π degree
    let t ← sampleEF π
    let w ← nextEFs π len
    pure (sent, t, w) : VerifierM m (List EF × EF × List EF))
  let values := w.zipIdx.map fun (w, j) => (⟨w, [(direction + j, 0 - t)]⟩ : Affine)
  let tPowers := (powers t (degree + 1)).drop 1
  let image : Affine :=
    ⟨f w - dotProduct sent tPowers, tPowers.zipIdx.map fun (power, i) => (coefficients + i, power)⟩
  pure (values, image)

/-- Every check as one: `⟨pads, covector⟩ = target`, the checks combined by powers of a
challenge. -/
def finish : ZkM m (List EF × EF) := do
  let eta ← (do duplex π; sampleEF π : VerifierM m EF)
  let ledger ← get
  let weighted := List.zip ledger.relations (powers eta ledger.relations.length)
  let target := weighted.foldl (fun target (relation, power) => target - power * relation.constant) 0
  let covector := weighted.foldl
    (fun (covector : Array EF) (relation, power) =>
      relation.pads.foldl (fun covector (i, c) => covector.modify i (· + power * c)) covector)
    (Array.replicate ledger.next 0)
  pure (covector.toList, target)

end

end ZkStatement.Verifier
