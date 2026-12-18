module

public import ZkGuest.ReaderMaskedShape

@[expose] public section

/-! A correction is absent for a public value and names one already allocated pad otherwise. The 1,768 pads occupy the final reserved block. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

open Whir

variable {m : Memory} {fp : F} {l : Ledger}

theorem form_bounds :
    ∀ st ∈ statements m fp, ∀ v ∈ st.values, Single 1768 v.2 := by
  have cols : AllClaims (Single 1768) (columnsAt m fp) :=
    AllClaims.imp (Q := Single 1356) (fun _ h => h.mono (by decide)) single_columns
  apply Fs.globalStatements_all _ _ _ _ _ _ _ _ cols
  · intro a ha
    change a ∈ values 1584 (lineScale m fp) (lineValues m fp) at ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    have next := List.snd_lt_of_mem_zipIdx hw
    rw [lineValues, length_efs] at next
    apply single_value
    omega
  · intro c
    exact ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩

theorem correction_lengths (ss : List (Statement Affine)) :
    (statementCorrections ss).length = (valuesOf (ss.map Statement.constants)).length := by
  simp [statementCorrections, valuesOf, List.length_flatMap, Statement.constants, Function.comp_def]

theorem correction_limit {p : ℕ} {s : EF}
    (h : some (p, s) ∈ statementCorrections (statements m fp)) : p < 1768 := by
  obtain ⟨st, hs, hv⟩ := List.mem_flatMap.mp h
  obtain ⟨v, hy, eq⟩ := List.mem_map.mp hv
  change Fs.correctionOf v.2 = some (p, s) at eq
  have bounded := (form_bounds st hs v hy).2
  unfold Fs.correctionOf at eq
  split at eq
  · next idx coeff hp =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj eq)
    exact bounded (idx, coeff) (by rw [hp]; exact List.mem_singleton_self _)
  · cases eq

def padClaim (m : Memory) (fp : F) (l : Ledger) : PadClaim where
  firstCell := 2 ^ 25 - zkPadCells 20 17 stepTables
  zeta := padAt m true fp
  covector := (finishOut l (eta m fp)).1.toList
  target := 0 - fieldAt m fp 16038
  corrections := statementCorrections (statements m fp)

theorem pad_cells : zkPadCells 20 17 stepTables = 16384 := by decide +kernel

theorem pad_shape (state : LedgerAt m fp 43 1768 l)
    (h : MaskedAir.Batch.Post Poseidon.permute m fp) :
    (padClaim m fp l).fits (constants m fp) 25 = true := by
  have len : (padAt m true fp).length = 3 := length_efs _ _ _
  simp only [PadClaim.fits, padClaim, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, len, pad_cells, Array.length_toList, (finish_values h state).1]
  refine ⟨⟨⟨?_, by decide⟩, by decide⟩, ?_⟩
  · rw [correction_lengths, foldl_add_eq_sum, Nat.zero_add, valuesOf, List.length_flatMap, constants]
    simp
  · rintro (_ | ⟨p, s⟩) hv
    · rfl
    · exact decide_eq_true (correction_limit hv)

end ZkGuest.Reader.Masked
