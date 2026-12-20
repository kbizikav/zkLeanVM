module

public import LeanVM.Piop
public import LeanVMStatement.Verifier.Tables

@[expose] public section

/-!
# The three tables meet what the argument asks of a table

The shapes (`tables_shape`, `tables_nodup`); that the constraints are polynomials of the table's
degree in a coordinate the column evaluations are affine in (`tables_airDeg`); and that the
first two constraints are the precompile bus's multiplicity and the fingerprint of a tuple
(`tables_bus`, `tables_tuple`).
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier LeanVM.Logup LeanVM.Air Polynomial

/-! ## The shapes -/

theorem tables_nodup : (tables.map (·.name)).Nodup := by
  simp [tables, executionTable, extensionTable, poseidonTable]

/-- Each table's buses: the precompile bus first, then lookups of at most 15 columns; at least
two constraints; and as many bus interactions as the layout takes. -/
theorem tables_shape : ∀ t ∈ tables, TableShape t ∧ 2 ≤ t.nConstraints
    ∧ (∀ b ∈ t.buses.tail, b.cols.length ≤ 15)
    ∧ t.nBusInteractions = 1 + (busTerms t.buses.tail).length := by
  intro t ht
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨⟨_, _, rfl, rfl, by simp⟩, by simp [executionTable], by simp [executionTable],
      by simp [executionTable, Table.nBusInteractions, busTerms]⟩
  · exact ⟨⟨_, _, rfl, rfl, by simp⟩, by simp [extensionTable], by simp [extensionTable],
      by simp [extensionTable, Table.nBusInteractions, busTerms]⟩
  · exact ⟨⟨_, _, rfl, rfl, by simp⟩, by simp [poseidonTable], by simp [poseidonTable],
      by simp [poseidonTable, Table.nBusInteractions, busTerms]⟩

/-! ## Polynomials in one coordinate -/

/-- `f` is a polynomial of degree at most `d`. -/
def PolyDeg (d : ℕ) (f : EF → EF) : Prop := ∃ p : EF[X], p.natDegree ≤ d ∧ ∀ c, p.eval c = f c

theorem PolyDeg.const (a : EF) : PolyDeg 0 fun _ => a := ⟨C a, by simp, by simp⟩

theorem PolyDeg.of_affine {f : EF → EF} (h : ∃ a b : EF, ∀ c, f c = a + b * c) : PolyDeg 1 f := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨C a + C b * X, ?_, fun c => by simp [hab]⟩
  exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

theorem PolyDeg.mono {d e : ℕ} {f : EF → EF} (h : PolyDeg d f) (hde : d ≤ e) : PolyDeg e f :=
  let ⟨p, hp, he⟩ := h; ⟨p, hp.trans hde, he⟩

theorem PolyDeg.add {d₁ d₂ : ℕ} {f g : EF → EF} (hf : PolyDeg d₁ f) (hg : PolyDeg d₂ g) :
    PolyDeg (max d₁ d₂) fun c => f c + g c := by
  obtain ⟨p, hp, hpe⟩ := hf
  obtain ⟨q, hq, hqe⟩ := hg
  exact ⟨p + q, natDegree_add_le_of_degree_le (hp.trans (le_max_left _ _))
    (hq.trans (le_max_right _ _)), fun c => by simp [hpe, hqe]⟩

theorem PolyDeg.sub {d₁ d₂ : ℕ} {f g : EF → EF} (hf : PolyDeg d₁ f) (hg : PolyDeg d₂ g) :
    PolyDeg (max d₁ d₂) fun c => f c - g c := by
  obtain ⟨p, hp, hpe⟩ := hf
  obtain ⟨q, hq, hqe⟩ := hg
  exact ⟨p - q, natDegree_sub_le_of_le hp hq, fun c => by simp [hpe, hqe]⟩

theorem PolyDeg.mul {d₁ d₂ : ℕ} {f g : EF → EF} (hf : PolyDeg d₁ f) (hg : PolyDeg d₂ g) :
    PolyDeg (d₁ + d₂) fun c => f c * g c := by
  obtain ⟨p, hp, hpe⟩ := hf
  obtain ⟨q, hq, hqe⟩ := hg
  exact ⟨p * q, natDegree_mul_le_of_le hp hq, fun c => by simp [hpe, hqe]⟩

/-- Each entry of the list is a polynomial of degree at most `d`. -/
def PolyList (d : ℕ) (L : EF → List EF) : Prop := ∀ k, PolyDeg d fun c => (L c).getD k 0

theorem PolyList.nil (d : ℕ) : PolyList d fun _ => [] := fun _ =>
  (PolyDeg.const 0).mono (Nat.zero_le _)

theorem PolyList.cons {d d' : ℕ} {h : EF → EF} {T : EF → List EF} (hh : PolyDeg d' h)
    (hd : d' ≤ d) (hT : PolyList d T) : PolyList d fun c => h c :: T c
  | 0 => hh.mono hd
  | k + 1 => hT k

/-- A table's precompile bus's two columns, its tuple of three entries. -/
theorem busColumns_eq (m ds x y z : EF) (betaEq : List EF) :
    busColumns m ds [x, y, z] betaEq
      = [m, betaEq.getD 0 0 * x + (betaEq.getD 1 0 * y + (betaEq.getD 2 0 * z + 0))
          + betaEq.getLastD 0 * ds] := by
  rw [busColumns, fingerPrint, dotProduct_eq_sum_range _ _ 3 rfl]
  simp [List.range_succ]

/-- Solves `PolyDeg ?d f`, `f` built from constants and the column evaluations by sums,
differences and products. -/
macro "poly_deg" hF:ident hN:ident : tactic => `(tactic| repeat' (with_reducible first
  | exact PolyDeg.const _
  | exact PolyDeg.of_affine ($hF _)
  | exact PolyDeg.of_affine ($hN _)
  | apply PolyDeg.add
  | apply PolyDeg.sub
  | apply PolyDeg.mul))

/-! ## The execution table -/

theorem airDeg_execution : AirDeg executionTable where
  length := fun flat next betaEq => by simp [executionTable, executionConstraints, busColumns]
  degree := by
    intro betaEq F N _ _ hF hN
    show PolyList 5 fun c => executionConstraints (F c) (N c) betaEq
    simp only [executionConstraints, busColumns_eq, List.cons_append, List.nil_append]
    repeat' (with_reducible first
      | exact PolyList.nil _
      | apply PolyList.cons (d' := _) ?_ ?_ ?_)
    all_goals poly_deg hF hN
    all_goals omega

/-! ## The extension-operation table -/

theorem PolyList.nil0 : PolyList 0 fun _ => [] := PolyList.nil 0

theorem PolyList.cons_max {d₁ d₂ : ℕ} {h : EF → EF} {T : EF → List EF} (hh : PolyDeg d₁ h)
    (hT : PolyList d₂ T) : PolyList (max d₁ d₂) fun c => h c :: T c :=
  PolyList.cons hh (le_max_left _ _) fun k => (hT k).mono (le_max_right _ _)

/-- The product of two elements given by coordinates: the degrees add. -/
theorem polyDeg_quinticMul {d₁ d₂ : ℕ} {A B : EF → List EF} (hA : PolyList d₁ A)
    (hB : PolyList d₂ B) : ∀ k, PolyDeg (d₁ + d₂) fun c => (quinticMul (A c) (B c)).getD k 0 := by
  have hA : ∀ k, PolyDeg d₁ fun c => (A c).getD k 0 := hA
  have hB : ∀ k, PolyDeg d₂ fun c => (B c).getD k 0 := hB
  show PolyList (d₁ + d₂) fun c => quinticMul (A c) (B c)
  simp only [quinticMul]
  repeat' (with_reducible first
    | exact PolyList.nil _
    | apply PolyList.cons (d' := _) ?_ ?_ ?_)
  all_goals repeat' (with_reducible first
    | exact hA _
    | exact hB _
    | apply PolyDeg.add
    | apply PolyDeg.sub
    | apply PolyDeg.mul)
  all_goals omega

/-- `poly_deg`, with lists of coordinates and their products. -/
macro "poly_deg'" hF:ident hN:ident : tactic => `(tactic| repeat' (with_reducible first
  | exact PolyDeg.const _
  | exact PolyDeg.of_affine ($hF _)
  | exact PolyDeg.of_affine ($hN _)
  | exact PolyList.nil0
  | apply PolyList.cons_max
  | apply polyDeg_quinticMul
  | apply PolyDeg.add
  | apply PolyDeg.sub
  | apply PolyDeg.mul))

theorem airDeg_extension : AirDeg extensionTable where
  length := fun flat next betaEq => by simp [extensionTable, extensionConstraints, busColumns]
  degree := by
    intro betaEq F N _ _ hF hN
    show PolyList 6 fun c => extensionConstraints (F c) (N c) betaEq
    have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
    simp only [extensionConstraints, busColumns_eq, hr5, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
      OfNat.ofNat_ne_zero, one_ne_zero]
    repeat' (with_reducible first
      | exact PolyList.nil _
      | apply PolyList.cons (d' := _) ?_ ?_ ?_)
    all_goals poly_deg' hF hN
    all_goals omega

/-! ## Lists of polynomials -/

/-- The list is, at every `c`, the values of the same polynomials of degree at most `d`. -/
def PolyVec (d : ℕ) (L : EF → List EF) : Prop :=
  ∃ ps : List EF[X], (∀ p ∈ ps, p.natDegree ≤ d) ∧ ∀ c, L c = ps.map (eval c)

theorem PolyVec.mono {d e : ℕ} {L : EF → List EF} (h : PolyVec d L) (hde : d ≤ e) : PolyVec e L :=
  let ⟨ps, hp, he⟩ := h; ⟨ps, fun p hpm => (hp p hpm).trans hde, he⟩

theorem PolyVec.getD {d : ℕ} {L : EF → List EF} (h : PolyVec d L) (i : ℕ) :
    PolyDeg d fun c => (L c).getD i 0 := by
  obtain ⟨ps, hp, he⟩ := h
  refine ⟨ps.getD i 0, ?_, fun c => ?_⟩
  · rw [List.getD_eq_getElem?_getD]
    cases hi : ps[i]? with
    | none => simp
    | some p => exact hp p (List.mem_of_getElem? hi)
  · have := List.getD_map (l := ps) (n := i) (d := 0) (eval c)
    simpa [he] using this.symm

theorem PolyVec.polyList {d : ℕ} {L : EF → List EF} (h : PolyVec d L) : PolyList d L := h.getD

theorem PolyVec.headD {d : ℕ} {L : EF → List EF} (h : PolyVec d L) :
    PolyDeg d fun c => (L c).headD 0 := by
  simpa only [List.headD_eq_getD] using h.getD 0

theorem PolyVec.const (l : List EF) : PolyVec 0 fun _ => l :=
  ⟨l.map C, by simp, fun c => by simp [Function.comp_def]⟩

theorem PolyVec.cons' {d : ℕ} {h : EF → EF} {T : EF → List EF} (hh : PolyDeg d h)
    (hT : PolyVec d T) : PolyVec d fun c => h c :: T c := by
  obtain ⟨p, hp, hpe⟩ := hh
  obtain ⟨ps, hps, hpse⟩ := hT
  exact ⟨p :: ps, by simpa [hp] using hps, fun c => by simp [hpe, hpse]⟩

theorem PolyVec.cons {a b : ℕ} {h : EF → EF} {T : EF → List EF} (hh : PolyDeg a h)
    (hT : PolyVec b T) : PolyVec (max a b) fun c => h c :: T c :=
  PolyVec.cons' (hh.mono (le_max_left _ _)) (hT.mono (le_max_right _ _))

theorem PolyVec.append {a b : ℕ} {A B : EF → List EF} (hA : PolyVec a A) (hB : PolyVec b B) :
    PolyVec (max a b) fun c => A c ++ B c := by
  obtain ⟨ps, hps, hpse⟩ := hA
  obtain ⟨qs, hqs, hqse⟩ := hB
  refine ⟨ps ++ qs, fun p hp => ?_, fun c => by simp [hpse, hqse]⟩
  rcases List.mem_append.mp hp with h | h
  · exact (hps p h).trans (le_max_left _ _)
  · exact (hqs p h).trans (le_max_right _ _)

theorem PolyVec.drop {a : ℕ} {A : EF → List EF} (hA : PolyVec a A) (n : ℕ) :
    PolyVec a fun c => (A c).drop n := by
  obtain ⟨ps, hps, hpse⟩ := hA
  exact ⟨ps.drop n, fun p hp => hps p (List.mem_of_mem_drop hp), fun c => by simp [hpse]⟩

/-- A function of `c` applied along a list that does not depend on `c`. -/
theorem PolyVec.mapConst {ι : Type} {e : ℕ} (l : List ι) {g : EF → ι → EF}
    (h : ∀ i, PolyDeg e fun c => g c i) : PolyVec e fun c => l.map (g c) := by
  choose p hp hpe using h
  exact ⟨l.map p, by simp [hp], fun c => by simp [hpe]⟩

theorem PolyVec.map {a e : ℕ} {A : EF → List EF} {g : EF → EF → EF} (hA : PolyVec a A)
    (hg : ∀ f, PolyDeg a f → PolyDeg e fun c => g c (f c)) :
    PolyVec e fun c => (A c).map (g c) := by
  obtain ⟨ps, hps, hpse⟩ := hA
  simp only [hpse]
  clear hpse
  induction ps with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons p ps ih =>
    simp only [List.map_cons]
    exact PolyVec.cons' (hg _ ⟨p, hps p (by simp), fun _ => rfl⟩)
      (ih fun q hq => hps q (by simp [hq]))

theorem PolyVec.zipWith {a b e : ℕ} {A B : EF → List EF} {op : EF → EF → EF → EF}
    (hA : PolyVec a A) (hB : PolyVec b B)
    (hop : ∀ f g, PolyDeg a f → PolyDeg b g → PolyDeg e fun c => op c (f c) (g c)) :
    PolyVec e fun c => List.zipWith (op c) (A c) (B c) := by
  obtain ⟨ps, hps, hpse⟩ := hA
  obtain ⟨qs, hqs, hqse⟩ := hB
  simp only [hpse, hqse]
  clear hpse hqse
  induction ps generalizing qs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons p ps ih =>
    cases qs with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons q qs =>
      simp only [List.map_cons, List.zipWith_cons_cons]
      exact PolyVec.cons' (hop _ _ ⟨p, hps p (by simp), fun _ => rfl⟩ ⟨q, hqs q (by simp), fun _ => rfl⟩)
        (ih (fun p' hp' => hps p' (by simp [hp'])) qs fun q' hq' => hqs q' (by simp [hq']))

theorem PolyDeg.sum {a : ℕ} {A : EF → List EF} (hA : PolyVec a A) :
    PolyDeg a fun c => Verifier.sum (A c) := by
  obtain ⟨ps, hps, hpse⟩ := hA
  refine ⟨ps.sum, ?_, fun c => by
    show eval c ps.sum = Verifier.sum (A c)
    rw [sum_eq, hpse, eval_listSum]⟩
  clear hpse
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.sum_cons]
    exact natDegree_add_le_of_degree_le (hps p (by simp)) (ih fun q hq => hps q (by simp [hq]))

theorem PolyDeg.dotProduct {a b : ℕ} {A B : EF → List EF} (hA : PolyVec a A) (hB : PolyVec b B) :
    PolyDeg (a + b) fun c => Verifier.dotProduct (A c) (B c) :=
  PolyDeg.sum (PolyVec.zipWith hA hB fun _ _ hf hg => hf.mul hg)

theorem PolyDeg.ite {a b : ℕ} {f g : EF → EF} (p : Prop) [Decidable p] (hf : PolyDeg a f)
    (hg : PolyDeg b g) : PolyDeg (max a b) fun c => if p then f c else g c := by
  split
  · exact hf.mono (le_max_left _ _)
  · exact hg.mono (le_max_right _ _)

/-! ## Loops -/

theorem forIn_range_eq {β : Type} (rg : Std.Legacy.Range) (init : β) (f : ℕ → β → β) :
    (forIn (m := Id) rg init fun r s => ForInStep.yield (f r s))
      = (List.range' rg.start rg.size rg.step).foldl (fun s r => f r s) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact List.forIn_pure_yield_eq_foldl (m := Id) _ _

/-- What holds of a loop's state at the start and is kept by its body holds at its end, the
state a function of `c`. -/
theorem forIn_fam {β : Type} (P : (EF → β) → Prop) (rg : Std.Legacy.Range) {init : EF → β}
    {f : EF → ℕ → β → β} (h0 : P init) (hstep : ∀ r b, P b → P fun c => f c r (b c)) :
    P fun c => forIn (m := Id) rg (init c) fun r s => ForInStep.yield (f c r s) := by
  simp only [forIn_range_eq]
  generalize List.range' rg.start rg.size rg.step = l
  induction l generalizing init with
  | nil => exact h0
  | cons r l ih => exact ih (hstep r _ h0)

/-- A loop on a list: the body keeps the degree. -/
theorem PolyVec.forIn_single (d : ℕ) {a e : ℕ} {rg : Std.Legacy.Range} {i : EF → List EF}
    {g : EF → ℕ → List EF → List EF} (h : PolyVec a i)
    (hstep : ∀ r b, PolyVec d b → PolyVec e fun c => g c r (b c)) (ha : a ≤ d) (he : e ≤ d) :
    PolyVec d fun c => forIn (m := Id) rg (i c) fun r s => ForInStep.yield (g c r s) :=
  forIn_fam (PolyVec d) rg (h.mono ha) fun r b hb => (hstep r b hb).mono he

/-- A loop on two lists: the body keeps the two degrees. -/
theorem PolyVec.forIn_pair (d₁ d₂ : ℕ) {a₁ a₂ e₁ e₂ : ℕ} {rg : Std.Legacy.Range}
    {i₁ i₂ : EF → List EF} {g₁ g₂ : EF → ℕ → List EF × List EF → List EF}
    (h₁ : PolyVec a₁ i₁) (h₂ : PolyVec a₂ i₂)
    (hstep₁ : ∀ r (b : EF → List EF × List EF), PolyVec d₁ (fun c => (b c).1) →
      PolyVec d₂ (fun c => (b c).2) → PolyVec e₁ fun c => g₁ c r (b c))
    (hstep₂ : ∀ r (b : EF → List EF × List EF), PolyVec d₁ (fun c => (b c).1) →
      PolyVec d₂ (fun c => (b c).2) → PolyVec e₂ fun c => g₂ c r (b c))
    (ha₁ : a₁ ≤ d₁) (ha₂ : a₂ ≤ d₂) (he₁ : e₁ ≤ d₁) (he₂ : e₂ ≤ d₂) :
    PolyVec d₁ (fun c => (forIn (m := Id) rg (i₁ c, i₂ c)
        fun r s => ForInStep.yield (g₁ c r s, g₂ c r s)).1)
      ∧ PolyVec d₂ (fun c => (forIn (m := Id) rg (i₁ c, i₂ c)
        fun r s => ForInStep.yield (g₁ c r s, g₂ c r s)).2) :=
  forIn_fam (fun b => PolyVec d₁ (fun c => (b c).1) ∧ PolyVec d₂ (fun c => (b c).2)) rg
    (init := fun c => (i₁ c, i₂ c)) (f := fun c r s => (g₁ c r s, g₂ c r s))
    ⟨h₁.mono ha₁, h₂.mono ha₂⟩
    fun r b hb => ⟨(hstep₁ r b hb.1 hb.2).mono he₁, (hstep₂ r b hb.1 hb.2).mono he₂⟩

/-- The lengths a loop adds to its first list, its body adding `k` each time. -/
theorem length_forIn_fst {rg : Std.Legacy.Range} {init : List EF × List EF}
    {g₁ g₂ : ℕ → List EF × List EF → List EF} (k : ℕ)
    (h : ∀ r s, (g₁ r s).length = s.1.length + k) :
    (forIn (m := Id) rg init fun r s => ForInStep.yield (g₁ r s, g₂ r s)).1.length
      = init.1.length + k * rg.size := by
  have key : ∀ (l : List ℕ) (init : List EF × List EF),
      (l.foldl (fun s r => (g₁ r s, g₂ r s)) init).1.length = init.1.length + k * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih => intro init; rw [List.foldl_cons, ih, h, List.length_cons]; ring
  rw [forIn_range_eq, key, List.length_range']

theorem length_forIn_single {rg : Std.Legacy.Range} {init : List EF}
    {g : ℕ → List EF → List EF} (k : ℕ) (h : ∀ r s, (g r s).length = s.length + k) :
    (forIn (m := Id) rg init fun r s => ForInStep.yield (g r s)).length
      = init.length + k * rg.size := by
  have key : ∀ (l : List ℕ) (init : List EF),
      (l.foldl (fun s r => g r s) init).length = init.length + k * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih => intro init; rw [List.foldl_cons, ih, h, List.length_cons]; ring
  rw [forIn_range_eq, key, List.length_range']

/-! ## The Poseidon table -/

theorem PolyDeg.cube {a : ℕ} {f : EF → EF} (hf : PolyDeg a f) :
    PolyDeg (a + a + a) fun c => PoseidonAir.cube (f c) := (hf.mul hf).mul hf

theorem PolyVec.mds {a : ℕ} {s : EF → List EF} (hs : PolyVec a s) :
    PolyVec a fun c => PoseidonAir.mds (s c) :=
  PolyVec.mapConst _ fun _ => PolyDeg.sum (PolyVec.mapConst _ fun j =>
    ((PolyDeg.const _).mul (hs.getD j)).mono (by omega))

theorem PolyVec.fullRound {a : ℕ} {s : EF → List EF} (hs : PolyVec a s) (r : ℕ) :
    PolyVec (3 * a) fun c => PoseidonAir.fullRound (s c) r :=
  PolyVec.mds (PolyVec.mapConst _ fun i =>
    (((hs.getD i).add (PolyDeg.const _)).cube).mono (by omega))

/-- Solves `PolyVec ?d L` and `PolyDeg ?d f`, the list and the value built from the column
evaluations by the operations of the Poseidon table, up to comparisons of degrees. -/
macro "poly_vec" hF:ident : tactic => `(tactic| repeat' (with_reducible first
  | exact PolyDeg.const _
  | exact PolyVec.const _
  | exact PolyDeg.of_affine ($hF _)
  | (show PolyDeg _ _; assumption)
  | (show PolyVec _ _; assumption)
  | intro _
  | apply PolyDeg.add
  | apply PolyDeg.sub
  | apply PolyDeg.mul
  | apply PolyDeg.cube
  | apply PolyDeg.ite
  | apply PolyDeg.dotProduct
  | apply PolyVec.headD
  | apply PolyVec.getD
  | apply PolyVec.cons
  | apply PolyVec.append
  | apply PolyVec.drop
  | apply PolyVec.fullRound
  | apply PolyVec.mapConst
  | apply PolyVec.map
  | apply PolyVec.zipWith
  | apply (PolyVec.forIn_pair 10 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
  | apply (PolyVec.forIn_pair 10 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2))

theorem airDeg_poseidon : AirDeg poseidonTable where
  length := fun flat next betaEq => by
    show (poseidonConstraints flat next betaEq).length = 96
    simp only [poseidonConstraints, Id.run, bind, pure, busColumns_eq]
    rw [length_forIn_single 2 (fun r s => by simp), List.length_append,
      length_forIn_fst 1 (fun r s => by simp), length_forIn_fst 16 (fun r s => by
        simp [PoseidonAir.fullRound, PoseidonAir.mds])]
    simp [PoseidonAir.fullRound, PoseidonAir.mds]
  degree := by
    intro betaEq F N _ _ hF _
    show PolyList 10 fun c => poseidonConstraints (F c) (N c) betaEq
    simp only [poseidonConstraints, Id.run, bind, pure, busColumns_eq]
    apply PolyVec.polyList
    apply PolyVec.forIn_single 10
    poly_vec hF
    all_goals omega

/-- **Each table's constraints are polynomials of its degree**, which is at most 10. -/
theorem tables_airDeg : ∀ t ∈ tables, AirDeg t ∧ t.airDegree + 1 ≤ 11 := by
  intro t ht
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨airDeg_execution, by simp [executionTable]⟩
  · exact ⟨airDeg_extension, by simp [extensionTable]⟩
  · exact ⟨airDeg_poseidon, by simp [poseidonTable]⟩

/-! ## Each table's first two constraints are its precompile bus -/

theorem prefix_append_right {pre a : List EF} (b : List EF) (h : pre <+: a) : pre <+: a ++ b :=
  h.trans (List.prefix_append _ _)

theorem prefix_forIn_single {pre init : List EF} {rg : Std.Legacy.Range}
    {g : ℕ → List EF → List EF} (h0 : pre <+: init) (h : ∀ r s, s <+: g r s) :
    pre <+: forIn (m := Id) rg init fun r s => ForInStep.yield (g r s) :=
  forIn_fam (fun b => pre <+: b 0) rg (init := fun _ => init) (f := fun _ => g) h0
    fun r _ hb => hb.trans (h r _)

theorem prefix_forIn_fst {pre i₁ i₂ : List EF} {rg : Std.Legacy.Range}
    {g₁ g₂ : ℕ → List EF × List EF → List EF} (h0 : pre <+: i₁) (h : ∀ r s, s.1 <+: g₁ r s) :
    pre <+: (forIn (m := Id) rg (i₁, i₂) fun r s => ForInStep.yield (g₁ r s, g₂ r s)).1 :=
  forIn_fam (fun b => pre <+: (b 0).1) rg (init := fun _ => (i₁, i₂))
    (f := fun _ r s => (g₁ r s, g₂ r s)) h0 fun r _ hb => hb.trans (h r _)

/-- **Each table's constraints begin with its precompile bus's two columns**: a multiplicity,
and the fingerprint of a tuple of at most 15 entries and a domain separator, none of which
depends on the challenges. -/
theorem tables_bus : ∀ t ∈ tables, ∀ flat next : List EF, ∃ (m ds : EF) (data : List EF),
    (∀ betaEq : List EF, busColumns m ds data betaEq <+: t.constraints flat next betaEq)
      ∧ data.length ≤ 15 := by
  intro t ht flat next
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_, fun betaEq => ?_, ?_⟩
    rotate_left 3
    · show _ <+: executionConstraints flat next betaEq
      simp only [executionConstraints]
      exact List.prefix_append _ _
    · simp
  · refine ⟨?_, ?_, ?_, fun betaEq => ?_, ?_⟩
    rotate_left 3
    · show _ <+: extensionConstraints flat next betaEq
      simp only [extensionConstraints]
      repeat apply prefix_append_right
      exact List.prefix_rfl
    · simp
  · refine ⟨?_, ?_, ?_, fun betaEq => ?_, ?_⟩
    rotate_left 3
    · show _ <+: poseidonConstraints flat next betaEq
      simp only [poseidonConstraints, Id.run, bind, pure]
      refine prefix_forIn_single (prefix_append_right _ (prefix_forIn_fst (prefix_forIn_fst ?_
        fun r s => List.prefix_append _ _) fun r s => List.prefix_append _ _))
        fun r s => List.prefix_append _ _
      repeat apply prefix_append_right
      exact List.prefix_rfl
    · simp

/-- So the bus's second column, on the challenge `beta`, is the extension at `beta` of the
tuple padded to 16 entries. -/
theorem tables_tuple : ∀ t ∈ tables, ∀ flat next : List EF, ∃ (m : EF) (tup : List EF),
    tup.length = 16 ∧ (∀ betaEq, (t.constraints flat next betaEq).getD 0 0 = m)
      ∧ ∀ beta : List EF, beta.length = 4 →
        (t.constraints flat next (evalEq beta)).getD 1 0 = evalMultilinearByEvals tup beta := by
  intro t ht flat next
  obtain ⟨m, ds, data, h, hlen⟩ := tables_bus t ht flat next
  refine ⟨m, pad16 data ds, by simp [pad16]; omega, fun betaEq => ?_, fun beta hbeta => ?_⟩
  · obtain ⟨rest, hrest⟩ := h betaEq
    rw [← hrest]
    rfl
  · obtain ⟨rest, hrest⟩ := h (evalEq beta)
    rw [← hrest, ← fingerPrint_eq hbeta _ hlen]
    rfl

open Classical in
/-- The tuple a row of a table puts on the precompile bus, padded to 16 entries. -/
noncomputable def busTuple (t : Table) (flat next : List EF) : List EF :=
  if h : t ∈ tables then (tables_tuple t h flat next).choose_spec.choose else []

theorem busTuple_spec {t : Table} (ht : t ∈ tables) (flat next : List EF) :
    (busTuple t flat next).length = 16 ∧ ∀ beta : List EF, beta.length = 4 →
      (t.constraints flat next (evalEq beta)).getD 1 0
        = evalMultilinearByEvals (busTuple t flat next) beta := by
  simp only [busTuple, ht, ↓reduceDIte]
  exact ⟨(tables_tuple t ht flat next).choose_spec.choose_spec.1,
    (tables_tuple t ht flat next).choose_spec.choose_spec.2.2⟩

end LeanVM
