module

public import ZkGuest.MaskedEnd
public import ZkGuest.ReaderMaskedTerms

@[expose] public section

/-! Both unrolled products must use the same cursor list. The shifts and dense rows advance that same cursor. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp p q v : F} {a b c w u y : EF} {ks js : List ℕ} {ps : List F}

theorem sparse_subtotal (h : MaskedStart.Products m fp p c w ks ps q u y)
    (j : MaskedEnd.Accumulated m v ps js a b) :
    Subtotal m p q a b (samples m v js) := by
  induction h generalizing a js with
  | nil =>
    cases j
    exact Subtotal.nil
  | step _ _ _ _ next _ ih =>
    cases j with
    | step addr mul add rest =>
      rw [addr] at mul
      exact Subtotal.step next mul add (ih rest)

def foldPoint (m : Memory) (fp : F) := efs m (cell m (fp + 17873)) 25

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem exec_weights (b : Blocks m fp) (dir : Directories m fp)
    (h : MaskedEnd.Checked Poseidon.permute m fp) :
    Subtotal m (cell m (fp + 16181)) (cell m (fp + 16621))
      (ef m (fp + 18005)) (ef m (fp + 18266))
      (tableWeights 25 (foldPoint m fp) (point m fp) (scPoint m fp) 5 19 execIndices 2 20) := by
  obtain ⟨idx, width, pt, sel, out, endPt, gl, gr, _, eq, dest, sum, ptr, mul, add,
    nl, nr, _, nex, nd, u, dot, nm, na, cl, cr, _, ce, cd, v, dp, cm, ca⟩ := h.exec
  have cols := column_range 25 5 1 5 19 (by decide) (by decide) (by decide) idx width pt sel out
  have g : cell m (fp + 9855) = cell m (fp + 9542) + 25 := dir.1.2.2.2.2
  have sparse := sparse_subtotal h.inputs.exec.2 sum
  obtain ⟨init, _, _, _, _, _, _, move, _, _, _, _, _, last, _⟩ := h.inputs.execAir
  rw [b.memory.zero, ← init] at sparse
  rw [gl, gr, dest] at eq
  rw [ptr, eq] at mul
  erw [table_memory 19 (cell m (fp + 9542)) (cell m (fp + 15803)) 5 19 2 20
    execIndices (by decide) (by decide +kernel) (by decide) cols g endPt]
  exact ((sparse.scale mul add).append
    (Subtotal.next_row nl nr nex nd u dot nm na (by decide) move)).append
    (Subtotal.current_row cl cr ce cd v dp cm ca (by decide) last)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem ext_weights (b : Blocks m fp) (dir : Directories m fp)
    (h : MaskedEnd.Checked Poseidon.permute m fp) :
    Subtotal m (cell m (fp + 16621)) (cell m (fp + 17050))
      (ef m (fp + 18266)) (ef m (fp + 18517))
      (tableWeights 25 (foldPoint m fp) (point m fp) (scPoint m fp) 50 18 extIndices 13 29) := by
  obtain ⟨idx, width, pt, sel, out, endPt, gl, gr, _, eq, dest, sum, ptr, mul, add,
    nl, nr, _, nex, nd, u, dot, nm, na, cl, cr, _, ce, cd, v, dp, cm, ca⟩ := h.ext
  have cols := column_range 25 50 2 5 28 (by decide) (by decide) (by decide) idx width pt sel out
  have g : cell m (fp + 9856) = cell m (fp + 9542) + 30 := dir.2.1.2.2.2.2
  have sparse := sparse_subtotal h.inputs.ext sum
  obtain ⟨init, _, _, _, _, _, _, move, _, _, _, _, _, last, _⟩ := h.inputs.extAir
  rw [b.memory.zero, ← init] at sparse
  rw [gl, gr, dest] at eq
  rw [ptr, eq] at mul
  erw [table_memory 19 (cell m (fp + 9542)) (cell m (fp + 15803)) 50 18 13 29
    extIndices (by decide) (by decide +kernel) (by decide) cols g endPt]
  exact ((sparse.scale mul add).append
    (Subtotal.next_row nl nr nex nd u dot nm na (by decide) move)).append
    (Subtotal.current_row cl cr ce cd v dp cm ca (by decide) last)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem perm_weights (b : Blocks m fp) (dir : Directories m fp)
    (h : MaskedEnd.Checked Poseidon.permute m fp) :
    Subtotal m (cell m (fp + 17050)) (cell m (fp + 17840))
      (ef m (fp + 18517)) (ef m (fp + 18949))
      (tableWeights 25 (foldPoint m fp) (point m fp) (scPoint m fp) 632 15 permIndices 0 110) := by
  obtain ⟨idx, width, pt, sel, out, endPt, gl, gr, _, eq, dest, sum, ptr, mul, add,
    cl, cr, _, ce, cd, v, dp, cm, _, ca, _⟩ := h.perm
  have cols := column_range 25 632 3 7 109 (by decide) (by decide) (by decide) idx width pt sel out
  have g : cell m (fp + 9857) = cell m (fp + 9542) + 45 := dir.2.2.2.2.2.2
  have sparse := sparse_subtotal h.inputs.perm sum
  obtain ⟨init, _, _, _, _, _, _, _, last, _⟩ := h.inputs.permAir
  rw [b.memory.zero, ← init] at sparse
  rw [gl, gr, dest] at eq
  rw [ptr, eq] at mul
  erw [table_memory 19 (cell m (fp + 9542)) (cell m (fp + 15803)) 632 15 0 110
    permIndices (by decide) (by decide +kernel) (by decide) cols g endPt]
  rw [show efs m (cell m (fp + 18523)) 0 = [] from rfl, List.map_nil, List.append_nil]
  exact (sparse.scale mul add).append
    (Subtotal.current_row cl cr ce cd v dp cm ca (by decide) last)

end ZkGuest.Reader.Masked
