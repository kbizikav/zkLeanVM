module

public import ZkLeanVM.Whir.ZkSound
public import ZkLeanVM.Whir.Open
public import ZkLeanVM.Fs.Size

@[expose] public section

/-!
# Hiding WHIR and the generic knowledge soundness theorem

`zkWhirSound` derives `ZkWhirSound` from `ZkParams` for each configuration.
Agreement on the first oracle forces base-field coefficients. The list
of nearby columns here is chosen classically. The direct masked profile
has an executable decoder in `ZkLeanVM/Extract`.
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Vm Polynomial

variable {ε : ℚ}

/-! ## The base field -/

theorem frob_of_isBase {x : EF} (h : IsBase x) : frob x = x := by
  have h' : x = EF.ofBase x.c0 := h
  rw [h', frob_ofBase]

theorem isBase_add {x y : EF} (hx : IsBase x) (hy : IsBase y) : IsBase (x + y) :=
  isBase_of_frob (by rw [map_add, frob_of_isBase hx, frob_of_isBase hy])

/-- A polynomial of the base field has a table of the base field. -/
theorem unInv_base : ∀ (m : ℕ) (p : EF[X]), (∀ i, IsBase (p.coeff i)) → ∀ x ∈ unInv m p, IsBase x
  | 0, p, h, x, hx => by
    rw [unInv, List.mem_singleton] at hx
    rw [hx]
    exact h 0
  | m + 1, p, h, x, hx => by
    have hc : ∀ i, IsBase ((contract 2 p).coeff i) := fun i => by
      rw [coeff_contract (by norm_num)]
      exact h _
    rw [unInv, List.mem_append] at hx
    rcases hx with hx | hx
    · exact unInv_base m _ hc x hx
    · refine unInv_base m _ (fun i => ?_) x hx
      rw [coeff_add, coeff_contract (by norm_num), coeff_contract (by norm_num), coeff_divX]
      exact isBase_add (h _) (h _)

theorem zkTable_base (w : Word) (lh width j : ℕ) :
    (zkTable w lh width true j).map frob = zkTable w lh width true j := by
  unfold zkTable zkRow
  cases w lh j with
  | none => simp
  | some data =>
    simp only [Option.bind_some, ↓reduceIte]
    split
    · simp only [Option.getD_some, List.map_map]
      exact List.map_congr_left fun a _ => frob_ofBase a
    · simp

/-! ## The polynomials a word is close to -/

/-- Agreement counts whole rows across the columns of the first oracle. -/
def ZClose0 (cfg : WhirConfig) (a : ℕ) (w : Word) (cols : List EF[X]) : Prop :=
  CClose (2 ^ (cfg.oracle 0).logHeight) (zD cfg 0) (2 ^ (cfg.oracle 0).fold)
    (domPt (cfg.oracle 0).logHeight) a
    (zkTable w (cfg.oracle 0).logHeight (2 ^ (cfg.oracle 0).fold) true) cols

open Classical in
/-- Recover the candidate tables from columns meeting this configuration's
agreement threshold. An absent configuration has no candidates. -/
noncomputable def zkNearOf (whirConfigs : WhirConfigs)
    (p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → ZkParams cfg ε) (cfg : WhirConfig)
    (w : Word) : List (List EF) :=
  if h : ∃ a b, whirConfigs a b = some cfg then
    ((((p cfg h).code 0 (Nat.zero_le _)).list (2 ^ (cfg.oracle 0).fold)
      (zkTable w (cfg.oracle 0).logHeight (2 ^ (cfg.oracle 0).fold) true)).choose.filter
        fun cols => ZClose0 cfg ((p cfg h).a 0) w cols).map (colTable (cfg.oracle (0 + 1)).vars)
  else []

theorem zclose0_of_mem {whirConfigs : WhirConfigs}
    {p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → ZkParams cfg ε} {cfg : WhirConfig}
    {w : Word} {P : List EF} (hP : P ∈ zkNearOf whirConfigs p cfg w) :
    ∃ h cols, ZClose0 cfg ((p cfg h).a 0) w cols
      ∧ P = colTable (cfg.oracle (0 + 1)).vars cols := by
  unfold zkNearOf at hP
  split at hP
  · next h =>
    obtain ⟨cols, hc, rfl⟩ := List.mem_map.mp hP
    exact ⟨h, cols, by simpa using (List.mem_filter.mp hc).2, rfl⟩
  · simp at hP

theorem mem_zkNearOf {whirConfigs : WhirConfigs}
    {p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → ZkParams cfg ε} {cfg : WhirConfig}
    {w : Word} (hex : ∃ a b, whirConfigs a b = some cfg) {cols : List EF[X]}
    (hc : ZClose0 cfg ((p cfg hex).a 0) w cols) :
    colTable (cfg.oracle (0 + 1)).vars cols ∈ zkNearOf whirConfigs p cfg w := by
  unfold zkNearOf
  split
  · next h =>
    exact List.mem_map.mpr ⟨cols, List.mem_filter.mpr
      ⟨(((p cfg h).code 0 (Nat.zero_le _)).list _ _).choose_spec.2 cols hc, by simpa using hc⟩,
      rfl⟩
  · next hne => exact absurd hex hne

/-- The first list has at most `L` entries and the tree has at most
`2^24` leaves. Agreement must reach the degree bound. `κ` accounts for
batching over the list of candidate columns. -/
noncomputable def zkWhirSound (whirConfigs : WhirConfigs)
    (p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → ZkParams cfg ε) {κ : ℚ} {L : ℕ}
    (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L)
    (hlh : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → (cfg.oracle 0).logHeight ≤ 24)
    (ha : ∀ cfg h, zD cfg 0 ≤ (p cfg h).a 0)
    (hκ : ∀ cfg h, (((p cfg h).ℓ 0 * maxValues : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ κ) :
    ZkWhirSound whirConfigs ε κ L where
  near := zkNearOf whirConfigs p
  near_length cfg w := by
    unfold zkNearOf
    split
    · next h =>
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans
        ((((p cfg h).code 0 (Nat.zero_le _)).list _ _).choose_spec.1.trans (hL cfg h))
    · simp
  near_base cfg w P hP i := by
    obtain ⟨h, cols, hc, rfl⟩ := zclose0_of_mem hP
    have hb := base_of_cclose (domPt_inj (hlh cfg h)) (ha cfg h)
      (Nat.le_add_right_of_le (Nat.two_pow_pos _)) (fun _ _ => frob_ofBase _)
      (fun _ _ => zkTable_base _ _ _ _) hc
    rw [List.getD_eq_getElem?_getD]
    cases hx : (colTable (cfg.oracle (0 + 1)).vars cols)[i]? with
    | none => exact isBase_zero
    | some x =>
      obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hx)
      exact unInv_base _ q (hb q hq) x hxq
  near_size cfg w P hP := by
    obtain ⟨h, cols, hc, rfl⟩ := zclose0_of_mem hP
    have hv := oracle_vars_split (p cfg h) (Nat.zero_le _)
    rw [oracle_vars_zero] at hv
    rw [length_colTable, hc.1, ← pow_add, hv]
  opening a b cfg hcfg root w statement pads K h v hw hK1 hM hno := by
    have hex : ∃ a b, whirConfigs a b = some cfg := ⟨a, b, hcfg⟩
    exact le_trans (zk_opening_sound (p cfg hex) (pads := some pads) K h v hw hK1
      ((length_valuesOf _).le.trans ((length_rhsVals _).le.trans hM))
      fun P hP => hno _ (mem_zkNearOf hex hP)) (hκ cfg hex)
  opening_plain a b cfg hcfg root w statement K h v hw hK1 hM hno := by
    have hex : ∃ a b, whirConfigs a b = some cfg := ⟨a, b, hcfg⟩
    exact le_trans (zk_opening_sound (p cfg hex) (pads := none) K h v hw hK1
      ((length_valuesOf _).le.trans ((length_rhsVals _).le.trans hM))
      fun P hP => hno _ (mem_zkNearOf hex hP)) (hκ cfg hex)

/-- Combine plain and hiding WHIR with the challenge and cost bounds.
The generic result uses `logExtractor`. The direct executable instance
is `Extract.nonrecursive_knowledge_soundness`. -/
theorem knowledge_soundness_params (hε0 : 0 ≤ ε) {κ : ℚ} (hκ0 : 0 ≤ κ) {L : ℕ}
    (whirConfigs : WhirConfigs)
    (p : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → Params cfg ε)
    (pz : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → ZkParams cfg ε)
    (hL : ∀ cfg h, (p cfg h).ℓ 0 ≤ L) (hLz : ∀ cfg h, (pz cfg h).ℓ 0 ≤ L)
    (hlh : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → lh cfg 0 ≤ 24)
    (hlhz : ∀ cfg, (∃ a b, whirConfigs a b = some cfg) → (cfg.oracle 0).logHeight ≤ 24)
    (ha : ∀ cfg h, 2 ^ nv cfg 1 ≤ (p cfg h).a 0)
    (haz : ∀ cfg h, zD cfg 0 ≤ (pz cfg h).a 0)
    (hκ : ∀ cfg h, (((p cfg h).ℓ 0 * (cfg.commitmentOodSamples + maxValues - 1) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ κ)
    (hκz : ∀ cfg h, (((pz cfg h).ℓ 0 * maxValues : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ κ)
    (profile : Option Profile)
    (hood : ∀ a b cfg, whirConfigs a b = some cfg → 0 < cfg.commitmentOodSamples)
    (hε₁ : (5 * (L * 2 ^ 30 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₂ : (6 * (L * (32 + (tables.map (·.nConstraints)).sum) : ℕ) : ℚ)
      / (Fintype.card EF : ℚ) ≤ ε)
    (hε₃ : ((L * (tables.map (·.nConstraints)).sum : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₄ : ((L * 11 : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (hε₅ : κ + ((L * (3 + 54) : ℕ) : ℚ) / (Fintype.card EF : ℚ) ≤ ε)
    (CW : ℕ) (hW : ∀ a b cfg, whirConfigs a b = some cfg → openCalls cfg ≤ CW) :
    KnowledgeSoundness whirConfigs profile (fsBound ε (verifierCalls CW) (proofChunks CW))
      (logExtractor (plainCand ((⟨whirSound whirConfigs p hL hlh ha hκ,
        zkWhirSound whirConfigs pz hLz hlhz haz hκz, hood⟩ :
          Assumptions whirConfigs ε κ L).near profile))) :=
  knowledge_soundness hε0 hκ0 whirConfigs _ profile hε₁ hε₂ hε₃ hε₄ hε₅ CW hW

end ZkLeanVM.Whir
