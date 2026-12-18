module

public import ZkGuest.Programs
public import ZkLeanVM.Chain.Permutation

@[expose] public section

/-!
# The compiled sample steps can carry a record without children

A concrete memory for the zero-child branch, shared by both programs.
The rule's one salt cell is the only difference. The Poseidon outputs
are computed symbolically from the record, including its two pad cells.
-/

namespace ZkGuest.Fixture.Base

open ZkStatement ZkLeanVM ZkLeanVM.Guest ZkLeanVM.Chain

abbrev Record := StepInfo BClaim

def Sized (a : Record) : Prop :=
  a.claim.1.length = 21 ∧ a.cap.length = 8 ∧ a.statement.length = 8

theorem sized_of_read {e a} (h : ReadsInfo e a) : Sized a := by
  obtain ⟨_, _, rfl⟩ := h
  simp [Sized, infoAt, claimAt, efs, length_cells]

def raw (a : Record) := (a.claim.1 ++ [a.claim.2]).flatMap EF.toList

/-- The record starts at frame 128 plus 18. Keep the tag and padding
independent of the lengths of the supplied fields. -/
def payload (a : Record) (k : ℕ) : F :=
  if k = 146 then 1346585649
  else if k < 154 then 0
  else if k < 264 then (raw a).getD (k - 154) 0
  else if k < 266 then 0
  else if k < 274 then a.cap.getD (k - 266) 0
  else a.statement.getD (k - 274) 0

def chunk (a : Record) (j : ℕ) : List F :=
  (List.range 8).map fun t => payload a (146 + 8 * j + t)

def state (a : Record) : ℕ → List F
  | 0 => [136, 0, 0, 0, 0, 0, 0, 0]
  | j + 1 => Poseidon.permute ((state a j).take 8 ++ chunk a j)

def pub (a : Record) (k : ℕ) := (state a 17).getD (8 + k) 0

/-- Fixed preamble, caller, the runtime-zero helper, the two loop
frames and the salt. Cells omitted from these frames are zero. -/
def layout (salt : F) (k : ℕ) : F :=
  if k = 24 ∨ k = 32 ∨ (37 ≤ k ∧ k < 69) then 1
  else if k < 128 then 0
  else if k < 146 then
    [0, 0, 8, 24, 32, 37, 0, 1, 8, 8, 500, 0, 2130706432, 2130706432, 1, 0, 0, 146].getD
      (k - 128) 0
  else if 500 ≤ k ∧ k < 503 then [48996, 128, 0].getD (k - 500) 0
  else if 510 ≤ k ∧ k < 521 then
    [49004, 128, 0, 0, 266, 288, 0, 0, 0, 0, 1].getD (k - 510) 0
  else if 530 ≤ k ∧ k < 546 then
    [49010, 128, 0, 288, 0, 2130706431, 1065353216, 1, 0, 288, 0, 8, 291, 8, 1, 550].getD
      (k - 530) 0
  else if 550 ≤ k ∧ k < 566 then
    [49010, 128, 1, 288, 0, 2130706432, 2130706432, 1, 0, 296, 8, 8, 299, 8, 2, 570].getD
      (k - 550) 0
  else if 570 ≤ k ∧ k < 579 then [49010, 128, 2, 288, 0, 0, 0, 0, 1].getD (k - 570) 0
  else if 590 ≤ k ∧ k < 596 then [49017, 128, 0, 288, 274, salt].getD (k - 590) 0
  else match k with
    | 282 => 266
    | 285 => 2
    | 287 => 288
    | 306 => 510
    | 307 => 530
    | 308 => 274
    | 309 => 590
    | 313 => 1
    | 453 => 454
    | 470 => 462
    | 472 => 465
    | 473 => 3
    | _ => 0

def memory (salt : F) (a : Record) : Memory :=
  ⟨2 ^ 16, fun k =>
    if k < 8 then pub a k
    else if 146 ≤ k ∧ k < 282 then payload a k
    else if k = 284 then pub a 0
    else if k = 286 then pub a 2
    else if 317 ≤ k ∧ k < 453 then (state a ((k - 317) / 8)).getD ((k - 317) % 8) 0
    else if 454 ≤ k ∧ k < 470 then (state a 17).getD (k - 454) 0
    else layout salt k⟩

variable {a : Record} (salt : F)

private theorem loaded {start n : ℕ} {xs : List F} (len : xs.length = n)
    (size : start + n ≤ P)
    (block : ∀ i < n, (memory salt a).cell (start + i) = xs.getD i 0) :
    cells (memory salt a) (natToF start) n = xs := by
  have h (i : ℕ) (hi : i < xs.length) : (memory salt a).cell (start + i) = xs[i] := by
    rw [block i (hi.trans_eq len)]
    simp [List.getD_eq_getElem?_getD, hi]
  simpa only [Nat.add_zero, List.drop_zero, List.take_of_length_le len.le] using
    cells_of_region (memory salt a) h 0 n (by omega) (by omega)

theorem record (h : Sized a) :
    infoAt (memory salt a) 146 = a := by
  obtain ⟨width, cap, statement⟩ := h
  have flat : (raw a).length = 110 := by
    rw [raw, length_flatMap_toList, List.length_append, width]
    rfl
  have claim := loaded (a := a) salt (start := 154) flat (by decide) (by
    intro i hi
    simp only [memory, payload]
    split_ifs <;> first | omega | simp)
  have hc : claimAt (memory salt a) 154 21 = a.claim := by
    rw [← width]
    apply claimAt_eq
    rw [width]
    exact claim
  have hcap := loaded (a := a) salt (start := 266) cap (by decide) (by
    intro i hi
    simp only [memory, payload]
    split_ifs <;> first | omega | simp)
  have hs := loaded (a := a) salt (start := 274) statement (by decide) (by
    intro i hi
    simp only [memory, payload]
    split_ifs <;> first | omega | simp)
  change StepInfo.mk (claimAt _ 154 21) (cells _ (natToF 266) 8) (cells _ (natToF 274) 8) = a
  rw [hc, hcap, hs]

theorem inside {n k : ℕ} (h : k + n ≤ 2 ^ 16) : InN (memory salt a) (natToF k) n := by
  intro i hi
  rw [← natToF_add]
  change (k + i) % P < 2 ^ 16
  exact (Nat.mod_le _ _).trans_lt (by omega)

private theorem state_length (a : Record) (j : ℕ) : 8 ≤ (state a j).length := by
  cases j
  · exact le_rfl
  · rw [state, Permutation.length]; decide

private theorem left (a : Record) {j : ℕ} (hj : j ≤ 16) :
    cells (memory salt a) (natToF (317 + 8 * j)) 8 = (state a j).take 8 := by
  apply loaded _ (by rw [List.length_take, min_eq_left (state_length _ _)]) (by unfold P; omega)
  intro i hi
  have h₁ : (317 + 8 * j + i - 317) / 8 = j := by omega
  have h₂ : (317 + 8 * j + i - 317) % 8 = i := by omega
  simp only [memory]
  split_ifs <;> first | omega | simp [h₁, h₂, List.getD_eq_getElem?_getD, hi]

private theorem right (a : Record) {j : ℕ} (hj : j ≤ 16) :
    cells (memory salt a) (natToF (146 + 8 * j)) 8 = chunk a j := by
  unfold cells chunk
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [cell, ← natToF_add, show (natToF (146 + 8 * j + i)).val = 146 + 8 * j + i from
    Nat.mod_eq_of_lt (by unfold P; omega)]
  simp only [memory]
  split_ifs <;> first | omega | rfl

private theorem poseidon (a : Record) {j o : ℕ} {half : Bool} (hj : j ≤ 16)
    (ho : o + 16 ≤ 2 ^ 16)
    (filled : (cells (memory salt a) (natToF o) 16).take (if half then 8 else 16) =
      (state a (j + 1)).take (if half then 8 else 16)) :
    Pos Poseidon.permute (memory salt a) (natToF (317 + 8 * j)) (natToF (146 + 8 * j))
      (natToF o) half none true := by
  refine ⟨inside _ (by omega), ?_, inside _ (by omega), inside _ ho, ?_⟩
  · change InN _ (natToF (317 + 8 * j) + natToF 4) 4
    rw [← natToF_add]
    exact inside _ (by omega)
  · simp only [↓reduceIte, prefixEq, beq_iff_eq, posInput, leftOf]
    rw [show (4 : F) = natToF 4 from rfl, ← cells_add, show 4 + 4 = 8 from rfl,
      left salt a hj, right salt a hj]
    exact filled

theorem half_call (a : Record) {j : ℕ} (hj : j < 16) :
    Pos Poseidon.permute (memory salt a) (natToF (317 + 8 * j)) (natToF (146 + 8 * j))
      (natToF (317 + 8 * (j + 1))) true none true := by
  apply poseidon salt a hj.le (by omega)
  rw [cells_add _ _ 8 8, ite_eq_left rfl, take_cells_append]
  exact left salt a hj

theorem last_call (a : Record) :
    Pos Poseidon.permute (memory salt a) 445 274 454 false none true := by
  apply poseidon (j := 16) (o := 454) salt a le_rfl (by decide)
  have len : (state a 17).length = 16 := Permutation.length _
  have eq := loaded (a := a) salt (start := 454) len (by decide) (by
    intro i hi
    simp only [memory]
    split_ifs <;> first | omega | simp)
  rw [eq]

theorem output (a : Record) (h : Sized a) :
    cells (memory salt a) 462 8 = programs.hashStep a := by
  have half (j : ℕ) (hj : j < 16) := half_call salt a hj
  simp only [natToF_add] at half
  have eq := hashInfo_infoAt Poseidon.permute (memory salt a)
    (L := 146) (s := 317) (o := 454) (head := stepHead)
    rfl rfl rfl (left salt a (j := 0) (by decide)) half (last_call salt a)
  rw [record salt h] at eq
  exact eq

theorem public_cell (a : Record) (i : ℕ) (hi : i < 8) :
    (memory salt a).cell i = (memory salt a).cell (462 + i) := by
  simp only [memory, pub]
  split_ifs <;> first | omega | rw [show 462 + i - 454 = 8 + i by omega]

end ZkGuest.Fixture.Base
