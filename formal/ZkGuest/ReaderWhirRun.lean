module

public import ZkGuest.ReaderFinalEquation

@[expose] public section

/-! The caller's final equation closes the verifier on the remaining 624 cells and all authentication paths. -/

namespace ZkGuest.Reader

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

abbrev PlainOpens (heights : List (ℕ × ℕ × ℕ × F)) :=
  Opens Poseidon.permute heights 1 liftShape 5 3 4 3 4

abbrev OpenedAt (m : Memory) {heights : List (ℕ × ℕ × ℕ × F)} (op : PlainOpens heights) :=
  Open.Spec Poseidon.permute m heights 1 5 3 4 3 4 liftShape op

def whirCells : ℕ := turnTotal 0 4 + lastCells

theorem whir_cells : whirCells = 624 := by decide +kernel

def liftOpenings (m : Memory) (fp : F) : List MerkleOpening :=
  let frame := openingFrame m fp
  roundOpenings m (cell m (frame + 45)) 0 4 ++ lastOpenings m (cell m (frame + 67))

theorem whir_read {m : Memory} {fp : F} {x : List F}
    {heights : List (ℕ × ℕ × ℕ × F)} {op : PlainOpens heights}
    (post : Rec.Spec Poseidon.permute m (OpenedAt m op) fp)
    (input : cells m (cell m (fp + 2)) 8 = x) (zero : cells m 8 8 = List.replicate 8 0)
    (h8 : ef m 8 = 0) (h32 : ef m 32 = 1) (table : HeightsOk heights) :
    WithOpenings m (cell m (fp + 4812)) (cell m (openingFrame m fp + 9)) false false whirCells
      (liftOpenings m fp) (verifyWhir Poseidon.permute liftConfig (commitmentAt m fp false) (stack m fp x)) () := by
  have eq := final_equation post h8 h32 x
  have call := opening_call post
  obtain ⟨combs, rands, points, stirs, carry, starts, oodw, init, weights, gg, ge, gf,
    gp, gc, gl, go, gd, gw, loop, fold, coeffs, queries, evals, plain, concat, first, rest,
    val⟩ := call.run
  let a : Arrays := ⟨combs, rands, points, stirs, carry⟩
  obtain ⟨src, s, reads, ready⟩ := opening_rounds (a := a) post input zero table _ loop
  have finish := last_read ready zero table fold coeffs queries evals plain val
    (fun _ saved => checked_output (a := a) call concat first rest eq saved)
  rw [whir_eq]
  have lift (b : Bool) (h : b = true) : (require b : VerifierM Id Unit) = pure () := by rw [h]; rfl
  erw [lift _ rfl]
  simp only [pure_bind]
  exact reads.bind (f := whirLast liftConfig) finish

end ZkGuest.Reader
