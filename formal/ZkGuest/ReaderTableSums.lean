module

public import ZkGuest.ReaderWeightRows

@[expose] public section

/-! The three column ranges consume consecutive coefficients, including every shifted AIR column. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {opened : F → Prop}

def rowWeights (m : Memory) (fp : F) :=
  tableWeights 24 (efs m (cell m (fp + 7659)) 24) (busClaims m fp).2.1 (airPoint m fp)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem execution_weights (p1 : Rec1.Post Poseidon.permute m fp)
    (p2 : Rec2.Post Poseidon.permute m fp) (p18 : Rec18.Post Poseidon.permute m opened fp)
    (p19 : Rec19.Post Poseidon.permute m fp) (p20 : Rec20.Post Poseidon.permute m fp)
    (zero : ef m 8 = 0) :
    Subtotal m (cell m (fp + 4941)) (cell m (fp + 8053))
      (ef m (fp + 7786)) (ef m (fp + 8048)) (rowWeights m fp 5 18 execIndices 2 20) := by
  obtain ⟨idx, width, pt, cols, out, endPt, gl, gr, _, eq, dest, _⟩ := afterFacts p19 77
  obtain ⟨mul, add, nl, nr, _, nex⟩ := afterFacts p19 146
  obtain ⟨nd, a, dot, nm, na, move, cl, cr, _, ce, cd, b, dp, cm, ca, advance, _⟩ := p20
  have sel := column_range 24 5 1 5 19 (by decide) (by decide) (by decide) idx width pt cols out
  have g := (afterFacts p2 31).1.trans (afterFacts p2 23).1
  have sparse := sparse_exec p18 p19
  rw [zero_register p1 zero] at sparse
  rw [gl, gr, dest] at eq
  rw [eq] at mul
  erw [rowWeights, table_memory 18 (cell m (fp + 73)) (cell m (fp + 4727))
    5 18 2 20 execIndices (by decide) (by decide +kernel)
    (by decide) sel g endPt]
  exact ((sparse.scale mul add).append
    (Subtotal.next_row nl nr nex nd a dot nm na (by decide) move)).append
      (Subtotal.current_row cl cr ce cd b dp cm ca (by decide) advance)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem extension_weights (p1 : Rec1.Post Poseidon.permute m fp)
    (p3 : Rec3.Post Poseidon.permute m fp)
    (p19 : Rec19.Post Poseidon.permute m fp) (p20 : Rec20.Post Poseidon.permute m fp)
    (zero : ef m 8 = 0) :
    Subtotal m (cell m (fp + 8053)) (cell m (fp + 8323))
      (ef m (fp + 8048)) (ef m (fp + 8318)) (rowWeights m fp 50 17 extIndices 13 29) := by
  obtain ⟨idx, width, pt, cols, out, gl, gr, _, eq, dest, _⟩ := afterFacts p20 16
  obtain ⟨mul, add, nl, nr, _, nex, nd, a, dot, nm, na, move,
    cl, cr, _, ce, cd, b, dp, cm, ca, advance, _⟩ := afterFacts p20 100
  have sel := column_range 24 50 2 5 28 (by decide) (by decide) (by decide) idx width pt cols out
  have g := (afterFacts p3 59).1.trans (afterFacts p1 101).1
  have sparse := sparse_ext p20
  rw [zero_register p1 zero] at sparse
  rw [gl, gr, dest] at eq
  rw [eq] at mul
  erw [rowWeights, table_memory 18 (cell m (fp + 73)) (cell m (fp + 4727))
    50 17 13 29 extIndices (by decide) (by decide +kernel)
    (by decide) sel g (afterFacts p19 43).1]
  exact ((sparse.scale mul add).append
    (Subtotal.next_row nl nr nex nd a dot nm na (by decide) move)).append
      (Subtotal.current_row cl cr ce cd b dp cm ca (by decide) advance)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem poseidon_weights (p1 : Rec1.Post Poseidon.permute m fp)
    (p6 : Rec6.Post Poseidon.permute m fp)
    (p20 : Rec20.Post Poseidon.permute m fp) (p21 : Rec21.Post Poseidon.permute m fp)
    (zero : ef m 8 = 0) :
    Subtotal m (cell m (fp + 8323)) (cell m (fp + 8762) + 550)
      (ef m (fp + 8318)) (ef m (fp + 8787)) (rowWeights m fp 632 14 permIndices 0 110) := by
  obtain ⟨idx, width, pt, cols, out, endPt, gl, gr, _, eq, dest, _⟩ := afterFacts p20 122
  obtain ⟨mul, add, cl, cr, _, ce⟩ := afterFacts p20 279
  obtain ⟨cd, b, dp, cm, _, ca, _⟩ := p21
  have sel := column_range 24 632 3 7 109 (by decide) (by decide) (by decide) idx width pt cols out
  have g := (afterFacts p6 136).1.trans (afterFacts p6 135).1
  have sparse := sparse_perm p20
  rw [zero_register p1 zero] at sparse
  rw [gl, gr, dest] at eq
  rw [eq] at mul
  erw [rowWeights, table_memory 18 (cell m (fp + 73)) (cell m (fp + 4727))
    632 14 0 110 permIndices (by decide) (by decide +kernel)
    (by decide) sel g endPt]
  rw [show efs m (cell m (fp + 8325)) 0 = [] from rfl,
    List.map_nil, List.append_nil]
  exact (sparse.scale mul add).append (Subtotal.current_row cl cr ce cd b dp cm ca (by decide) rfl)

end ZkGuest.Reader
