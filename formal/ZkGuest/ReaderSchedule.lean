module
public import ZkGuest.Receipt
public import ZkGuest.ChallengeRun

@[expose] public section

/-! The columns already seen in a table determine how many elements each lookup reads. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {α β σ : Type}

/-- This projection forgets the field arithmetic but keeps the state that chooses later reads. -/
def schedule (step : α → σ → List ℕ × σ) : List α → σ → List ℕ × σ
  | [], s => ([], s)
  | a :: l, s =>
    let head := step a s
    let rest := schedule step l head.2
    (head.1 ++ rest.1, rest.2)

variable {V : Type} {M : Type → Type} [Monad M] {readN : ℕ → M (List V)}

def yielded (p : List V → β → Prop) (vs : List V) (r : ForInStep β) :=
  ∃ y, r = .yield y ∧ p vs y

variable {τ : Type}

/-- The prefix of values already stored in the table stays fixed, as does
the pair of precompile arrays when the body is a lookup. -/
def Added (key : β → σ) (data : β → List V) (keep : β → τ) (x : β) (last : σ)
    (vs : List V) (z : β) : Prop :=
  key z = last ∧ data z = data x ++ vs ∧ keep z = keep x

def unseen (cols known : List ℕ) : List ℕ := cols.filter fun i => !(known.contains i)

def queryStep (bus : Bus) (i : ℕ) (known : List ℕ) : List ℕ × List ℕ :=
  let missing := unseen (bus.columnsAt i) known
  ([missing.length], known ++ missing)

def busStep (bus : Bus) (known : List ℕ) : List ℕ × List ℕ :=
  if bus.cols.isEmpty then ([1, 1], known)
  else schedule (queryStep bus) (List.range' 0 bus.nTerms) known

def tableReads (t : Table) : List ℕ := (schedule busStep t.buses []).1

theorem missing_keys (cols : List ℕ) (known : List (ℕ × V)) :
    (cols.filter fun c => !(known.any (·.1 == c))) = unseen cols (known.map Prod.fst) := by
  unfold unseen
  congr 1
  funext c
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_map]

theorem updated_keys (known : List (ℕ × V)) (cols : List ℕ) (vs : List V)
    (hv : vs.length = cols.length) :
    (known ++ cols.zip vs).map Prod.fst = known.map Prod.fst ++ cols := by
  rw [List.map_append, List.map_fst_zip hv.ge]

end ZkGuest.Reader
