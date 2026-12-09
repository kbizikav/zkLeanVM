module

public import ZkLeanVM.Whir.Sound
public import ZkLeanVM.Fs.Plain

@[expose] public section

/-!
# H1 from the configurations' parameters

`whirSound`: the assumption the soundness theorem makes of the opening that is not hidden
(`WhirSound`), from parameters for each configuration of the table (`Params`). The polynomials a
word is close to are those close to its tree at the first round's agreement.
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Vm

variable {ε : ℚ}

theorem length_rhsVals (l : List SparseStatement) : (rhsVals l).length = valueCount l := by
  simp [rhsVals, valueCount, List.length_flatMap]

/-- A polynomial close to a committed word: to its tree, at the first round. -/
def Close0 (cfg : WhirConfig) (a : ℕ) (w : Word) (P : List EF) : Prop :=
  Close (2 ^ lh cfg 0) (nv cfg 1) (cfg.factorAt 0) (domPt (lh cfg 0)) a
    (tableOf w (lh cfg 0) true (cfg.factorAt 0)) P

open Classical in
/-- The polynomials a word is close to, for a configuration of the table. -/
noncomputable def nearOf (whirConfigs : WhirConfigs)
    (p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → Params cfg ε) (cfg : WhirConfig)
    (w : Word) : List (List EF) :=
  if h : ∃ a b, whirConfigs a b = some cfg then
    (nearList (p cfg h) 0 (Nat.zero_le _) w).filter fun P => Close0 cfg ((p cfg h).a 0) w P
  else []

theorem close0_of_mem {whirConfigs : WhirConfigs}
    {p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → Params cfg ε} {cfg : WhirConfig} {w : Word}
    {P : List EF} (hP : P ∈ nearOf whirConfigs p cfg w) :
    ∃ h, Close0 cfg ((p cfg h).a 0) w P := by
  unfold nearOf at hP
  split at hP
  · next h => exact ⟨h, by simpa using (List.mem_filter.mp hP).2⟩
  · simp at hP

/-- **H1, from the configurations' parameters.** Each configuration of the table has parameters;
the first round's list is at most `L`, a polynomial close to a word of the base field is of the
base field (`hbase`), and the first round's list times the values, over the field, is at most
`κ`. -/
noncomputable def whirSound (whirConfigs : WhirConfigs)
    (p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → Params cfg ε) {κ : ℚ} {L : ℕ}
    (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hbase : ∀ cfg h w P, Close0 cfg ((p cfg h).a 0) w P → ∀ i, IsBase (P.getD i 0))
    (hκ : ∀ cfg h, (((p cfg h).ℓ 0 * (cfg.commitmentOodSamples + maxValues - 1) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ κ) : WhirSound whirConfigs ε κ L where
  near := nearOf whirConfigs p
  near_length cfg w := by
    unfold nearOf
    split
    · next h => exact (List.length_filter_le _ _).trans ((length_nearList _ _ _ _).trans (hL cfg h))
    · simp
  near_base cfg w P hP := by
    obtain ⟨h, hc⟩ := close0_of_mem hP
    exact hbase cfg h w P hc
  near_size cfg w P hP := by
    obtain ⟨h, hc⟩ := close0_of_mem hP
    have := (p cfg h).fold_le 0 (Nat.zero_le _)
    rw [hc.1, nv_succ, nv_zero] at *
    congr 1
    omega
  opening a b cfg hcfg root oodPoints oodAnswers w statements K h v hpts _ hw hK1 hst hM hno := by
    have hex : ∃ a b, whirConfigs a b = some cfg := ⟨a, b, hcfg⟩
    refine le_trans (opening_sound (p cfg hex) K h v hpts hw hK1 hst
      ((length_rhsVals _).le.trans hM) fun P hP => hno P ?_) (hκ cfg hex)
    unfold nearOf
    split
    · exact List.mem_filter.mpr ⟨mem_nearList _ _ _ _ hP, by simpa using show Close0 _ _ _ _ from hP⟩
    · next hne => exact absurd hex hne

end ZkLeanVM.Whir
