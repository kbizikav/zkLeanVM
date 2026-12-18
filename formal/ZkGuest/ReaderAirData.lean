module

public import ZkGuest.ReaderAirSum
public import ZkGuest.ReaderCheck

@[expose] public section

/-! Replay of the 18 AIR rounds and of all current and shifted table evaluations. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F}

def airPoint (m : Memory) (fp : F) := (rowCells m fp 4727 18).reverse

def airValues (m : Memory) (fp : F) :=
  rowCells m fp 4731 22 ++ rowCells m fp 4759 42 ++ rowCells m fp 4786 110

def airRoundCells := 18 * roundCells 11

theorem air_rounds (w : Weights m fp) (zero : ef m 8 = 0)
    (p1 : Rec1.Post Poseidon.permute m fp) (p2 : Rec2.Post Poseidon.permute m fp)
    (p3 : Rec3.Post Poseidon.permute m fp) (p7 : Rec7.Post Poseidon.permute m fp)
    (p14 : Rec14.Post Poseidon.permute m fp) :
    Span m (cell m (fp + 4552)) (cell m (fp + 4725)) true false airRoundCells
      (airRounds (gammaAt m false fp) (columnsAt m fp))
      (alpha m fp, airPoint m fp, fieldAt m fp 4728) := by
  obtain ⟨src, size, arg, ⟨k, bound, len, rounds⟩, dest, point, value, _⟩ := afterFacts p14 88
  have eq : k = 18 := natToF_inj (by unfold P; omega) (by decide) (len.symm.trans size)
  subst k
  rw [src, arg, dest, point, value] at rounds
  have run := sumcheck_span rounds
  rw [air_target w zero p1 p2 p3 p7 p14] at run
  unfold airRounds
  refine squeeze.start ?_
  refine run.bind (k := 0) ?_
  exact Span.result _

theorem columns_unroll :
    airColumns = (do
      let x ← nextEFs Poseidon.permute 22
      let y ← nextEFs Poseidon.permute 42
      let z ← nextEFs Poseidon.permute 110
      pure (x ++ y ++ z)) := by
  simp only [airColumns, tables, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind,
    List.nil_append]
  rfl

def airValueCells : ℕ := 112 + (216 + 552)

set_option maxRecDepth 4000 in
theorem air_values (p14 : Rec14.Post Poseidon.permute m fp) (p15 : Rec15.Post Poseidon.permute m fp) :
    InN m (cell m (cell m (fp + 4725) + 16)) airValueCells ∧
    Span m (cell m (fp + 4725)) (cell m (fp + 4785)) false true airValueCells
      airColumns (airValues m fp) := by
  obtain ⟨src, a, mid, x, x₀, x₁, _⟩ := afterFacts p14 95
  obtain ⟨middle, b⟩ := afterFacts p14 145
  obtain ⟨final, c, dest, z, z₀, z₁, _⟩ := afterFacts p15 71
  obtain ⟨last, y, y₀, y₁, y₂, y₃, y₄, y₅, _⟩ := p15
  rw [src, mid, x] at a
  rw [middle, last, y] at b
  rw [final, dest, z] at c
  have ax := receive (n := 22) (k := 13) (b := false) (by decide) a.1 (by
    intro i lo hi
    interval_cases i
    exacts [x₀, x₁])
  have bys := receive (n := 42) (k := 26) (b := true) (by decide) b.1 (by
    intro i lo hi
    interval_cases i
    exacts [y₀, y₁, y₂, y₃, y₄, y₅])
  have cz := receive (n := 110) (k := 68) (b := true) (by decide) c.1 (by
    intro i lo hi
    interval_cases i
    exacts [z₀, z₁])
  constructor
  · have ha := a.2
    have hb := b.2
    have hc := c.2
    rw [a.1.1] at ha
    rw [b.1.1] at hb
    rw [c.1.1, bys.1] at hc
    have bc := inN_append hb hc
    rw [ax.1] at bc
    exact inN_append ha bc
  · rw [columns_unroll]
    refine ax.bind (k := 216 + 552) ?_
    refine bys.bind (k := 552) ?_
    refine cz.bind (k := 0) ?_
    exact Span.result _

end ZkGuest.Reader
