module

public import ZkGuest.ReaderMaskedAirInputs
public import ZkLeanVM.Fs.Zk

@[expose] public section

/-! The output covector stops at the allocation cursor. No evaluated relation may depend on a later pad. -/

namespace ZkGuest.Reader.Masked

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Guest

variable {m : Memory} {fp : F} {g : Fraction × Ledger} {n d : Affine}

def Single (N : ℕ) (a : Affine) :=
  a.pads.length ≤ 1 ∧ ∀ p ∈ a.pads, p.1 < N

theorem Single.mono {N M : ℕ} {a : Affine} (h : Single N a) (le : N ≤ M) : Single M a :=
  ⟨h.1, fun p hp => lt_of_lt_of_le (h.2 p hp) le⟩

theorem single_value {i N : ℕ} (r v : EF) (h : i < N) : Single N (value i r v) := by
  refine ⟨le_rfl, ?_⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact h

theorem single_table (keys : List ℕ) (i : ℕ) (slots : List ℕ) (h : i + (slots.length - 2) ≤ 1356) :
    ∀ p ∈ keys.zip (tableValues m fp i slots), Single 1356 p.2 := by
  intro p hp
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
  rw [← eq]
  apply single_value
  have next := List.snd_lt_of_mem_zipIdx hw
  simp only [MaskedInput.values, List.length_map, List.length_drop] at next
  omega

theorem single_columns : AllClaims (Single 1356) (columnsAt m fp) := by
  simp only [AllClaims, columnsAt, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first | exact single_value _ _ (by decide) | exact single_table _ _ _ (by decide)

theorem local_columns : AllClaims (Local 1356) (columnsAt m fp) :=
  AllClaims.imp (Q := Single 1356) (fun _ h => local_of_below h.2) single_columns

theorem local_target : Local 1356 (target m fp) :=
  Fs.local_airInitialSum local_columns _ _

theorem local_comparisons {code : List F} (h : Computed m fp code n d) (ready : Ready m fp g) :
    Bounded 1356 (afterComparisons g n d).relations := by
  have hn : Local 1356 n := by
    intro x y e
    rw [(h x).1, (h y).1]
    exact claimsNum_congr (allClaims_local local_columns e) _ _ _ _ _ _
  have hd : Local 1356 d := by
    intro x y e
    rw [(h x).2, (h y).2]
    exact claimsDen_congr (allClaims_local local_columns e) _ _ _ _ _ _ _ _ _ _ _
  have enough : g.2.next ≤ 1356 := by rw [ready.2.1]; decide
  obtain ⟨num, den, kept⟩ := ready.2.2.2
  exact ((kept.mono enough).push (local_pair _ _ hn (num.mono enough))).push
    (local_pair _ _ hd (den.mono enough))

end ZkGuest.Reader.Masked
