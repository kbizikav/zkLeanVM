module

public import ZkGuest.Replay
public import ZkLeanVM.Fs.Cost

@[expose] public section

namespace ZkGuest.Node.Sponge

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Chain
open ZkLeanVM.Fs ZkLeanVM.Guest

section
variable {m : Type → Type} [Monad m] (π : List F → m (List F))

def feed : ℕ → List F → List F → m (List F)
  | 0, state, _ => pure state
  | n + 1, state, xs => do
    let next ← π (state.take 8 ++ xs.take 8)
    feed n (next.take 16) (xs.drop 8)

end

theorem feed_fixed (n : ℕ) (s xs : List F) :
    feed (m := Id) Poseidon.permute n s xs = absorb Poseidon.permute n s xs := by
  induction n generalizing s xs with
  | zero => rfl
  | succ n ih =>
    rw [feed, absorb]
    exact ih _ _

theorem feed_cost (n : ℕ) (s xs : List F) :
    (feed oraclePermutation n s xs).QueryCostAtMost permutationCallCost n := by
  induction n generalizing s xs with
  | zero => trivial
  | succ n ih =>
    rw [feed]
    exact qc_mono (Nat.add_comm 1 n).le (qc_bind _ _ (qc_oracle _) (fun _ => ih _ _))

variable {σ : Relabel} {E : Edges} {n : ℕ}

def edgeValue (E : Edges) (x : List F) : List F :=
  ((E.find? fun e => e.1.toList == x).map (·.2.toList)).getD []

private theorem edgeValue_eq (ok : NoFail (relabel σ E)) {e : Edge} (mem : e ∈ E) :
    edgeValue E e.1.toList = e.2.toList := by
  induction E with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [edgeValue]
    have ne : a.1.toList ≠ e.1.toList := by
      intro same
      have eq : a.1 = e.1 := Vector.toList_inj.mp same
      exact ok.2.1 (List.mem_map.mpr ⟨Prod.map σ σ e, List.mem_map_of_mem tail, congrArg σ eq.symm⟩)
    unfold edgeValue
    rw [List.find?_cons, beq_eq_false_iff_ne.mpr ne]
    exact ih ok.2.2 tail

theorem feed_logged {state xs out : List F} (ok : NoFail (relabel σ E))
    (st : 8 ≤ state.length) (len : xs.length = 8 * n)
    (run : MayIn E (feed oraclePermutation n state xs) out) :
    Logged (edgeValue E) E n state xs ∧ out = absorb (edgeValue E) n state xs := by
  induction n generalizing state xs with
  | zero => exact ⟨trivial, run⟩
  | succ n ih =>
    rw [feed, mayIn_bind] at run
    obtain ⟨t, call, rest⟩ := run
    have hl : (state.take 8 ++ xs.take 8).length = 16 := by
      simp only [List.length_append, List.length_take]; omega
    let _ := supportIn E
    obtain ⟨e, mem, input, rfl⟩ := permIn_oracle E _ _ call hl
    have full : e.2.toList.take 16 = e.2.toList := List.take_of_length_le (by simp)
    obtain ⟨log, eq⟩ := ih (state := e.2.toList) (xs := xs.drop 8) (by simp)
      (by rw [List.length_drop]; omega) (by rwa [full] at rest)
    refine ⟨⟨e, mem, input, by rw [edgeValue_eq ok mem, full], log⟩, ?_⟩
    rw [absorb, ← input, edgeValue_eq ok mem]
    rwa [full]

end ZkGuest.Node.Sponge
