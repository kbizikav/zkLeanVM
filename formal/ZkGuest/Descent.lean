module

public import ZkGuest.Calls
public import ZkLeanVM.Chain.Window

@[expose] public section

/-!
# A short ordering witness for an arbitrarily long path

The rank only uses the first coordinate. A repeated coordinate is
sufficient, even if the two records and their public digests differ.
-/

namespace ZkGuest.Recursion

open ZkStatement ZkStatement.Rpm ZkLeanVM.Chain

variable {α : Type} (D : Protocol) (R : α → α → Prop) (claim : α → BClaim)

def Link (E : Edges) (a b : α) : Prop :=
  R a b ∧ D.Depends E (claim a) (claim b)

def Segment (a b : α) (H : Edges) : Prop :=
  Fixed H ∧ H.Nodup ∧ Relation.TransGen (Link D R claim H) a b

/-- Minimality keeps the three calls inside a path's own evidence. -/
def Minimal (a b : α) (H : Edges) : Prop :=
  Segment D R claim a b H ∧ ∀ L, Segment D R claim a b L → H.length ≤ L.length

variable {D R claim} {a b : α}

theorem descent (path : Relation.TransGen R a b)
    (same : (claim a).1.headD 0 = (claim b).1.headD 0)
    (checked : ∀ {u v}, R u v → Evidence reductionCalls (fun E => Link D R claim E u v)) :
    ∃ H, Minimal D R claim a b H ∧
      ∃ L : Edges, L.Sublist H ∧ L.length ≤ 3 ∧ ¬ D.Ordered L := by
  classical
  have display {x y} (h : Relation.TransGen R x y) :
      ∃ n, Evidence n (fun E => Relation.TransGen (Link D R claim E) x y) := by
    induction h with
    | single d => exact ⟨_, (checked d).map le_rfl (fun _ e => .single e)⟩
    | tail _ d ih =>
      obtain ⟨_, ev⟩ := ih
      exact ⟨_, (ev.both (checked d)).map le_rfl (fun _ h => .tail h.1 h.2)⟩
  obtain ⟨_, ev⟩ := display path
  obtain ⟨E, fixed, nd, _, seen⟩ := ev.display
  have ex : ∃ n, ∃ H : Edges, Segment D R claim a b H ∧ H.length = n :=
    ⟨_, E, ⟨fixed, nd, seen⟩, rfl⟩
  obtain ⟨H, seg, len⟩ := Nat.find_spec ex
  refine ⟨H, ⟨seg, fun L h => len.trans_le (Nat.find_min' ex ⟨L, h, rfl⟩)⟩, ?_⟩
  apply Protocol.order_witness
  intro good
  have lt {x y} (p : Relation.TransGen (Link D R claim H) x y) :
      Reduction.rank H (claim y) < Reduction.rank H (claim x) := by
    induction p with
    | single d => exact d.2.decreases good
    | tail _ d ih => exact lt_trans (d.2.decreases good) ih
  have bad := lt seg.2.2
  exact (lt_irrefl _) (show Reduction.rank H (claim b) < Reduction.rank H (claim b) by
    simpa only [Reduction.rank, same] using bad)

end ZkGuest.Recursion
