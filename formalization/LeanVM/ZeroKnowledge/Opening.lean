module

public import LeanVM.ZeroKnowledge.Rows

@[expose] public section

/-!
# The hiding opening's query and mask schedules

Use the statement's WHIR configuration. Each switch samples the next oracle's blinding,
extends the old folded blinding by one coefficient per OOD answer and commits that mask
beside the sumcheck masks. Each mask has its own random high coefficients.
-/

namespace LeanVM.ZeroKnowledge.Opening

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Whir

abbrev Round (c : WhirConfig) := Fin (c.nRounds + 1)
abbrev Switch (c : WhirConfig) := Fin c.nRounds
abbrev Columns (c : WhirConfig) (i : ℕ) := Fin (2 ^ (c.oracle i).fold)
abbrev LaterColumn (c : WhirConfig) := Σ i : Switch c, Columns c (i.val + 1)

def size (o : Oracle) : ℕ := 2 ^ (o.vars - o.fold)
def oodCount (c : WhirConfig) (i : Switch c) : ℕ := (c.rounds.getD i.val default).oodSamples

inductive Source (c : WhirConfig)
  | batch (i : Round c) (j : Fin (c.oracle i.val).fold)
  | switch (i : Switch c)

def Source.length {c : WhirConfig} : Source c → ℕ
  | .batch _ _ => zkWhirEll
  | .switch i => (c.oracle i.val).randomness + oodCount c i

/-- One entry per mask column, in the verifier's order. -/
def sources (c : WhirConfig) : List (Source c) :=
  List.ofFn (Source.batch 0) ++ (List.finRange c.nRounds).flatMap fun i =>
    Source.switch i :: List.ofFn (Source.batch i.succ)

abbrev Mask (c : WhirConfig) := Fin (sources c).length
abbrev Initial (c : WhirConfig) := Code.Tape F (fun _ : Columns c 0 => (c.oracle 0).randomness)
abbrev Later (c : WhirConfig) :=
  Code.Tape EF (fun i : LaterColumn c => (c.oracle (i.1.val + 1)).randomness)
abbrev OOD (c : WhirConfig) := Code.Tape EF (oodCount c)
abbrev MaskRows (c : WhirConfig) := Code.Tape EF (fun _ : Mask c => c.maskQueries)
abbrev MaskValues (c : WhirConfig) := ∀ i : Mask c, Vec ((sources c).get i).length EF
abbrev BatchCoins (c : WhirConfig) :=
  ∀ i : Round c, Batch.Coins (c.oracle i.val).fold (zkWhirEll - 1) EF
abbrev Batches (c : WhirConfig) :=
  ∀ i : Round c, Batch.View (c.oracle i.val).fold (zkWhirEll - 1)

/-- Fixed query positions. They can have any distribution, including repeated positions. -/
structure Positions (c : WhirConfig) where
  oracle : ∀ i : Round c, Vec (c.oracle i.val).randomness ℕ
  masks : Vec c.maskQueries ℕ

variable {c : WhirConfig}

def initial (p : Positions c) :
    Code.Queries F (Columns c 0) (fun _ => (c.oracle 0).randomness) where
  offset _ := size (c.oracle 0)
  point _ j := (twoAdicGenerator (c.oracle 0).logHeight).pow (p.oracle 0 j)

def later (p : Positions c) : Code.Queries EF (LaterColumn c)
    (fun i => (c.oracle (i.1.val + 1)).randomness) where
  offset i := size (c.oracle (i.1.val + 1))
  point i j := domPt (c.oracle (i.1.val + 1)).logHeight (p.oracle i.1.succ j)

/-- The old randomness occupies the first slots after the message. Only the new OOD
coefficients supply independent randomness conditional on all opened oracle rows. -/
def ood (rho : OOD c) : Code.Queries EF (Switch c) (oodCount c) where
  offset i := 2 ^ (c.oracle (i.val + 1)).vars + (c.oracle i.val).randomness
  point := rho

def masks (p : Positions c) : Code.Queries EF (Mask c) (fun _ => c.maskQueries) where
  offset i := ((sources c).get i).length
  point _ j := domPt c.maskLogDomain (p.masks j)

private theorem gen_ne (h j : ℕ) : (twoAdicGenerator h).pow j ≠ 0 := by
  rw [twoAdicGenerator, F_pow_eq, F_pow_eq]
  exact pow_ne_zero _ (pow_ne_zero _ (by decide))

private theorem dom_ne (h j : ℕ) : domPt h j ≠ 0 :=
  fun e => gen_ne h j (congrArg EF.c0 e)

theorem initial_good (p : Positions c) : (initial p).Good := fun _ _ => gen_ne _ _
theorem later_good (p : Positions c) : (later p).Good := fun _ _ => dom_ne _ _
theorem masks_good (p : Positions c) : (masks p).Good := fun _ _ => dom_ne _ _

/-- Cells of a row, converting the first oracle from the base field exactly once. -/
def row (b : Initial c) (e : Later c) (i : Round c) :
    Vec (c.oracle i.val).randomness (Columns c i.val → EF) :=
  Fin.cases (motive := fun i => Vec (c.oracle i.val).randomness (Columns c i.val → EF))
    (fun j k => EF.ofBase (b k j)) (fun r j k => e ⟨r, k⟩ j) i

/-- The same folding is applied to the oracle's random coefficients and to its opened rows. -/
def folded (i : Round c) (ch : Vec (c.oracle i.val).fold EF) (b : Initial c) (e : Later c) :
    Vec (c.oracle i.val).randomness EF :=
  fun j => evalMultilinearByEvals (List.ofFn (row b e i j)) (List.ofFn ch)

end LeanVM.ZeroKnowledge.Opening
