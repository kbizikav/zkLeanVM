module

public import ZkLeanVM.Terminal.Summand
public import ZkLeanVM.Tables

@[expose] public section

/-!
# The degree of the terminal proof's summand

A section's constraints and its balance are polynomials of degree at most 10 in each coordinate
of the point (`consTable_airDeg`, `balTable_airDeg`): a group's helper is of degree 1, and its
fractions' common denominator and numerator of degree at most 9, a table's precompile bus's two
columns being of degree at most 2 (`BusDeg`, `tables_busDeg`) and every other fraction's
numerator and denominator of degree at most 1.
-/

namespace ZkLeanVM.Terminal

open Polynomial ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Logup

/-! ## Fractions that are polynomials -/

/-- The fractions' values at `c`. -/
noncomputable def evalFracs (c : EF) (ps : List (EF[X] × EF[X])) : List (EF × EF) :=
  ps.map fun p => (p.1.eval c, p.2.eval c)

/-- The sum of fractions that are polynomials, from `acc`. -/
noncomputable def combinePoly (ps : List (EF[X] × EF[X])) (acc : EF[X] × EF[X]) : EF[X] × EF[X] :=
  ps.foldl (fun acc f => (acc.1 * f.2 + f.1 * acc.2, acc.2 * f.2)) acc

theorem combine_eval (c : EF) : ∀ (ps : List (EF[X] × EF[X])) (acc : EF[X] × EF[X]),
    (evalFracs c ps).foldl (fun acc f => (acc.1 * f.2 + f.1 * acc.2, acc.2 * f.2))
        (acc.1.eval c, acc.2.eval c)
      = ((combinePoly ps acc).1.eval c, (combinePoly ps acc).2.eval c)
  | [], _ => rfl
  | p :: ps, acc => by
    have := combine_eval c ps (acc.1 * p.2 + p.1 * acc.2, acc.2 * p.2)
    simp only [eval_add, eval_mul] at this
    simpa [evalFracs, combinePoly] using this

theorem combine_deg : ∀ (ps : List (EF[X] × EF[X])) (acc : EF[X] × EF[X]) (a : ℕ),
    acc.1.natDegree ≤ a → acc.2.natDegree ≤ a →
    (∀ p ∈ ps, p.1.natDegree ≤ 1 ∧ p.2.natDegree ≤ 1) →
    (combinePoly ps acc).1.natDegree ≤ a + ps.length
      ∧ (combinePoly ps acc).2.natDegree ≤ a + ps.length
  | [], _, _, h1, h2, _ => ⟨h1, h2⟩
  | p :: ps, acc, a, h1, h2, h => by
    obtain ⟨hp1, hp2⟩ := h p List.mem_cons_self
    have := combine_deg ps (acc.1 * p.2 + p.1 * acc.2, acc.2 * p.2) (a + 1)
      (natDegree_add_le_of_degree_le (natDegree_mul_le_of_le h1 hp2)
        ((natDegree_mul_le_of_le hp1 h2).trans (by omega)))
      (natDegree_mul_le_of_le h2 hp2) fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [combinePoly, List.foldl_cons, List.length_cons] at this ⊢
    omega

/-- The first fraction's two parts are of degree at most 2, the others' at most 1. -/
def FracBd : List (EF[X] × EF[X]) → Prop
  | [] => True
  | p :: T => p.1.natDegree ≤ 2 ∧ p.2.natDegree ≤ 2
      ∧ ∀ q ∈ T, q.1.natDegree ≤ 1 ∧ q.2.natDegree ≤ 1

theorem fracBd_of_all : ∀ {ps : List (EF[X] × EF[X])},
    (∀ q ∈ ps, q.1.natDegree ≤ 1 ∧ q.2.natDegree ≤ 1) → FracBd ps
  | [], _ => trivial
  | p :: _, h => ⟨(h p List.mem_cons_self).1.trans (by omega),
    (h p List.mem_cons_self).2.trans (by omega), fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem FracBd.drop : ∀ {ps : List (EF[X] × EF[X])} (n : ℕ), FracBd ps → FracBd (ps.drop n)
  | [], _, _ => by simp [FracBd]
  | _ :: _, 0, h => h
  | _ :: _, _ + 1, h => fracBd_of_all fun q hq => h.2.2 q (List.mem_of_mem_drop hq)

theorem FracBd.take : ∀ {ps : List (EF[X] × EF[X])} (n : ℕ), FracBd ps → FracBd (ps.take n)
  | [], _, _ => by simp [FracBd]
  | _ :: _, 0, _ => trivial
  | _ :: _, _ + 1, h => ⟨h.1, h.2.1, fun q hq => h.2.2 q (List.mem_of_mem_take hq)⟩

/-- A list of fractions that are polynomials in `c`, the first of degree at most 2 and the
others of degree at most 1. -/
def PolyFracs (L : EF → List (EF × EF)) : Prop :=
  ∃ ps : List (EF[X] × EF[X]), FracBd ps ∧ ∀ c, L c = evalFracs c ps

/-- A list of fractions that are polynomials in `c` of degree at most 1. -/
def PolyFracs1 (L : EF → List (EF × EF)) : Prop :=
  ∃ ps : List (EF[X] × EF[X]), (∀ q ∈ ps, q.1.natDegree ≤ 1 ∧ q.2.natDegree ≤ 1)
    ∧ ∀ c, L c = evalFracs c ps

theorem PolyFracs1.polyFracs {L : EF → List (EF × EF)} (h : PolyFracs1 L) : PolyFracs L :=
  let ⟨ps, hp, he⟩ := h; ⟨ps, fracBd_of_all hp, he⟩

theorem PolyFracs.cons {n d : EF → EF} {T : EF → List (EF × EF)} (hn : PolyDeg 2 n)
    (hd : PolyDeg 2 d) (hT : PolyFracs1 T) : PolyFracs fun c => (n c, d c) :: T c := by
  obtain ⟨p, hp, hpe⟩ := hn
  obtain ⟨q, hq, hqe⟩ := hd
  obtain ⟨ps, hps, he⟩ := hT
  exact ⟨(p, q) :: ps, ⟨hp, hq, hps⟩, fun c => by simp [evalFracs, hpe, hqe, he]⟩

theorem PolyFracs1.mapConst {ι : Type} (l : List ι) {g : EF → ι → EF × EF}
    (h : ∀ i, PolyDeg 1 (fun c => (g c i).1) ∧ PolyDeg 1 fun c => (g c i).2) :
    PolyFracs1 fun c => l.map (g c) := by
  choose p hp hpe using fun i => (h i).1
  choose q hq hqe using fun i => (h i).2
  exact ⟨l.map fun i => (p i, q i), by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨hp i, hq i⟩, fun c => by simp [evalFracs, hpe, hqe]⟩

theorem PolyFracs1.flatMapConst {ι : Type} (l : List ι) {g : EF → ι → List (EF × EF)}
    (h : ∀ i, PolyFracs1 fun c => g c i) : PolyFracs1 fun c => l.flatMap (g c) := by
  choose ps hps he using h
  have he' : ∀ i c, g c i = evalFracs c (ps i) := he
  exact ⟨l.flatMap ps, by
    intro x hx
    obtain ⟨i, _, hxi⟩ := List.mem_flatMap.mp hx
    exact hps i x hxi, fun c => by
      show l.flatMap (g c) = evalFracs c (l.flatMap ps)
      rw [evalFracs, List.map_flatMap]
      congr 1
      funext i
      exact he' i c⟩

/-- **A group's fraction**: at most 8 of the fractions, added, are a numerator and a denominator
of degree at most 9. -/
theorem PolyFracs.combine {L : EF → List (EF × EF)} (h : PolyFracs L) (n : ℕ) :
    PolyDeg 9 (fun c => (combineFractions (((L c).drop n).take 8)).1)
      ∧ PolyDeg 9 fun c => (combineFractions (((L c).drop n).take 8)).2 := by
  obtain ⟨ps, hbd, he⟩ := h
  have hbd' : FracBd ((ps.drop n).take 8) := (hbd.drop n).take 8
  have hlen : ((ps.drop n).take 8).length ≤ 8 := by simp
  have heq : ∀ c, combineFractions (((L c).drop n).take 8)
      = ((combinePoly ((ps.drop n).take 8) (0, 1)).1.eval c,
        (combinePoly ((ps.drop n).take 8) (0, 1)).2.eval c) := by
    intro c
    have := combine_eval c ((ps.drop n).take 8) (0, 1)
    rw [← this, he]
    simp [combineFractions, evalFracs, List.map_drop, List.map_take]
  have hdeg : (combinePoly ((ps.drop n).take 8) (0, 1)).1.natDegree ≤ 9
      ∧ (combinePoly ((ps.drop n).take 8) (0, 1)).2.natDegree ≤ 9 := by
    generalize (ps.drop n).take 8 = qs at hbd' hlen
    cases qs with
    | nil => simp [combinePoly]
    | cons p T =>
      have := combine_deg T (0 * p.2 + p.1 * 1, 1 * p.2) 2 (by simpa using hbd'.1)
        (by simpa using hbd'.2.1) hbd'.2.2
      simp only [List.length_cons] at hlen
      simp only [combinePoly, List.foldl_cons] at this ⊢
      omega
  exact ⟨⟨_, hdeg.1, fun c => by simp only [heq]⟩, ⟨_, hdeg.2, fun c => by simp only [heq]⟩⟩

/-! ## Lists -/

theorem PolyVec.take {a : ℕ} {A : EF → List EF} (hA : PolyVec a A) (n : ℕ) :
    PolyVec a fun c => (A c).take n := by
  obtain ⟨ps, hps, hpse⟩ := hA
  exact ⟨ps.take n, fun p hp => hps p (List.mem_of_mem_take hp), fun c => by simp [hpse]⟩

/-- A list of constant length whose entries are polynomials. -/
theorem polyVec_of_getD {d : ℕ} {L : EF → List EF} (n : ℕ) (hl : ∀ c, (L c).length = n)
    (h : ∀ i, PolyDeg d fun c => (L c).getD i 0) : PolyVec d L := by
  have : L = fun c => (List.range n).map fun i => (L c).getD i 0 := by
    funext c
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [this]
  exact PolyVec.mapConst _ h

theorem PolyList.append {d : ℕ} {A B : EF → List EF} (n : ℕ) (hl : ∀ c, (A c).length = n)
    (hA : PolyList d A) (hB : PolyList d B) : PolyList d fun c => A c ++ B c := by
  intro k
  by_cases hk : k < n
  · have : (fun c => (A c ++ B c).getD k 0) = fun c => (A c).getD k 0 := by
      funext c
      rw [List.getD_append _ _ _ _ (by rw [hl]; exact hk)]
    rw [this]
    exact hA k
  · have : (fun c => (A c ++ B c).getD k 0) = fun c => (B c).getD (k - n) 0 := by
      funext c
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl]
    rw [this]
    exact hB (k - n)

/-! ## A section's relation -/

/-- A table's precompile bus's two columns, its first two constraints, are of degree at most
2. -/
def BusDeg (t : Table) : Prop :=
  ∀ (betaEq : List EF) (F N : EF → List EF),
    (∀ i, ∃ a b : EF, ∀ c, (F c).getD i 0 = a + b * c) →
    (∀ i, ∃ a b : EF, ∀ c, (N c).getD i 0 = a + b * c) →
    ∀ k < 2, PolyDeg 2 fun c => (t.constraints (F c) (N c) betaEq).getD k 0

/-- A section's table, if it has one, is one whose constraints are of degree at most 10 and
whose precompile bus is of degree at most 2. -/
def Section.Deg (s : Section) : Prop :=
  ∀ t, s.table = some t → AirDeg t ∧ t.airDegree ≤ 10 ∧ BusDeg t

/-- A section's table's own constraints, less the two of its precompile bus. -/
def Section.own (s : Section) (flat shift betaEq : List EF) : List EF :=
  match s.table with
  | some t => (t.constraints (flat.take t.nColumns) shift betaEq).drop 2
  | none => []

theorem Section.relation_fst (s : Section) (flat shift : List EF) (gamma : EF)
    (betaEq : List EF) :
    (s.relation flat shift gamma betaEq).1 = s.own flat shift betaEq
      ++ (List.range s.groups.length).map fun g => (s.group flat shift gamma betaEq g).1 := by
  simp only [Section.relation, Section.own, List.map_map]
  rfl

theorem Section.relation_snd (s : Section) (flat shift : List EF) (gamma : EF)
    (betaEq : List EF) :
    (s.relation flat shift gamma betaEq).2
      = Verifier.sum ((List.range s.groups.length).map fun g =>
          (s.group flat shift gamma betaEq g).2) := by
  simp only [Section.relation, List.map_map]
  rfl

theorem affine_take {F : EF → List EF} (hF : ∀ i, ∃ a b : EF, ∀ c, (F c).getD i 0 = a + b * c)
    (n i : ℕ) : ∃ a b : EF, ∀ c, ((F c).take n).getD i 0 = a + b * c := by
  by_cases hi : i < n
  · obtain ⟨a, b, h⟩ := hF i
    exact ⟨a, b, fun c => by
      rw [← h c]
      simp [List.getD_eq_getElem?_getD, hi]⟩
  · exact ⟨0, 0, fun c => by simp [List.getD_eq_getElem?_getD, hi]⟩

variable (s : Section) (gamma : EF) (betaEq : List EF) {F N : EF → List EF}

theorem Section.fractions_poly (hdeg : s.Deg)
    (hF : ∀ i, ∃ a b : EF, ∀ c, (F c).getD i 0 = a + b * c)
    (hN : ∀ i, ∃ a b : EF, ∀ c, (N c).getD i 0 = a + b * c) :
    PolyFracs fun c => s.fractions (F c) (N c) gamma betaEq := by
  cases hs : s.table with
  | none =>
    by_cases hk : s.kind = 0
    · simp only [Section.fractions, hs, hk, ↓reduceIte]
      refine (PolyFracs1.mapConst _ fun k => ⟨?_, ?_⟩).polyFracs
      all_goals apply PolyDeg.mono (d := _) ?_ ?_
      all_goals poly_deg hF hN
      all_goals omega
    · simp only [Section.fractions, hs, hk, ↓reduceIte]
      refine (PolyFracs1.mapConst _ fun k => ⟨?_, ?_⟩).polyFracs
      all_goals apply PolyDeg.mono (d := _) ?_ ?_
      all_goals poly_deg hF hN
      all_goals omega
  | some t =>
    obtain ⟨_, _, hbus⟩ := hdeg t hs
    have hb := hbus betaEq (fun c => (F c).take t.nColumns) N (affine_take hF _) hN
    simp only [Section.fractions, hs]
    refine PolyFracs.cons (((PolyDeg.const _).mul (hb 0 (by omega))).mono (by omega))
      (((PolyDeg.const _).sub (hb 1 (by omega))).mono (by omega))
      (PolyFracs1.flatMapConst _ fun b => PolyFracs1.mapConst _ fun i =>
        ⟨(PolyDeg.const _).mono (by omega), ?_⟩)
    simp only [fingerPrint]
    refine PolyDeg.mono ((PolyDeg.const _).sub ((PolyDeg.dotProduct (PolyVec.const _)
      (PolyVec.mapConst (e := 1) _ ?_)).add ((PolyDeg.const _).mul (PolyDeg.const _))))
      (by decide)
    rintro ⟨col, k⟩
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      apply PolyDeg.mono (d := _) ?_ ?_
      all_goals poly_deg hF hN
      omega
    · simp only [hk, ↓reduceIte]
      exact PolyDeg.of_affine (hF _)

theorem Section.group_deg (hdeg : s.Deg) (hl : ∀ c, (F c).length = s.nFlat)
    (hF : ∀ i, ∃ a b : EF, ∀ c, (F c).getD i 0 = a + b * c)
    (hN : ∀ i, ∃ a b : EF, ∀ c, (N c).getD i 0 = a + b * c) (g : ℕ) :
    PolyDeg 10 (fun c => (s.group (F c) (N c) gamma betaEq g).1)
      ∧ PolyDeg 10 fun c => (s.group (F c) (N c) gamma betaEq g).2 := by
  obtain ⟨hnum, hden⟩ := (s.fractions_poly gamma betaEq hdeg hF hN).combine (8 * g)
  have hinv : PolyDeg 1 fun c =>
      Verifier.dotProduct basis (((F c).drop (s.sourceColumns + 5 * g)).take 5) := by
    have := PolyDeg.dotProduct (PolyVec.const basis)
      (PolyVec.take (PolyVec.drop (polyVec_of_getD _ hl fun i => PolyDeg.of_affine (hF i))
        (s.sourceColumns + 5 * g)) 5)
    exact this.mono (by omega)
  exact ⟨((hinv.mul hden).sub (PolyDeg.const 1)).mono (by omega), (hinv.mul hnum).mono (by omega)⟩

theorem Section.own_length (hdeg : s.Deg) (flat shift : List EF) :
    (s.own flat shift betaEq).length = s.nConstraints - s.groups.length := by
  cases hs : s.table with
  | none => simp [Section.own, Section.nConstraints, hs]
  | some t =>
    simp only [Section.own, Section.nConstraints, hs, List.length_drop, (hdeg t hs).1.length]
    omega

theorem Section.own_deg (hdeg : s.Deg) (hl : ∀ c, (F c).length = s.nFlat)
    (hNl : ∀ c, (N c).length = s.nShift)
    (hF : ∀ i, ∃ a b : EF, ∀ c, (F c).getD i 0 = a + b * c)
    (hN : ∀ i, ∃ a b : EF, ∀ c, (N c).getD i 0 = a + b * c) :
    PolyList 10 fun c => s.own (F c) (N c) betaEq := by
  cases hs : s.table with
  | none =>
    simp only [Section.own, hs]
    exact PolyList.nil _
  | some t =>
    obtain ⟨hair, hle, _⟩ := hdeg t hs
    intro k
    simp only [Section.own, hs]
    obtain ⟨p, hp, hpe⟩ := hair.degree betaEq (fun c => (F c).take t.nColumns) N
      (fun c => by
        have := hl c
        simp only [Section.nFlat, Section.sourceColumns, hs] at this
        rw [List.length_take]
        omega)
      (fun c => by rw [hNl, Section.nShift, hs]) (affine_take hF _) hN (k + 2)
    exact ⟨p, hp.trans hle, fun c => by
      rw [hpe]
      simp [List.getD_eq_getElem?_getD, Nat.add_comm]⟩

/-- **A section's constraints and its balance are of degree at most 10.** -/
theorem Section.relation_deg (hdeg : s.Deg) (hl : ∀ c, (F c).length = s.nFlat)
    (hNl : ∀ c, (N c).length = s.nShift)
    (hF : ∀ i, ∃ a b : EF, ∀ c, (F c).getD i 0 = a + b * c)
    (hN : ∀ i, ∃ a b : EF, ∀ c, (N c).getD i 0 = a + b * c) :
    PolyList 10 (fun c => (s.relation (F c) (N c) gamma betaEq).1)
      ∧ PolyDeg 10 fun c => (s.relation (F c) (N c) gamma betaEq).2 := by
  simp only [Section.relation_fst, Section.relation_snd]
  exact ⟨PolyList.append _ (fun c => s.own_length betaEq hdeg _ _)
      (s.own_deg betaEq hdeg hl hNl hF hN)
      (PolyVec.mapConst _ fun g => (s.group_deg gamma betaEq hdeg hl hF hN g).1).polyList,
    PolyDeg.sum (PolyVec.mapConst _ fun g => (s.group_deg gamma betaEq hdeg hl hF hN g).2)⟩

theorem consTable_airDeg (hdeg : s.Deg) : AirDeg (s.consTable gamma) where
  length := fun flat next betaEq => by
    show (s.relation flat next gamma betaEq).1.length = s.nConstraints
    rw [Section.relation_fst, List.length_append, s.own_length betaEq hdeg, List.length_map,
      List.length_range]
    have : s.groups.length ≤ s.nConstraints := by simp [Section.nConstraints]
    omega
  degree := fun betaEq _ _ hl hNl hF hN k =>
    (s.relation_deg gamma betaEq hdeg hl hNl hF hN).1 k

theorem balTable_airDeg (weight : EF) (hdeg : s.Deg) : AirDeg (s.balTable gamma weight) where
  length := fun _ _ _ => rfl
  degree := fun betaEq F N hl hNl hF hN k => by
    show PolyDeg 10 fun c =>
      [(2 : EF) ^ s.logRows * weight * (s.relation (F c) (N c) gamma betaEq).2].getD k 0
    cases k with
    | zero =>
      exact ((PolyDeg.const _).mul (s.relation_deg gamma betaEq hdeg hl hNl hF hN).2).mono
        (by omega)
    | succ k => exact (PolyDeg.const 0).mono (by omega)

/-! ## The three tables -/

theorem busDeg_of_prefix {t : Table}
    (h : ∀ (betaEq : List EF) (F N : EF → List EF),
      (∀ i, ∃ a b : EF, ∀ c, (F c).getD i 0 = a + b * c) →
      (∀ i, ∃ a b : EF, ∀ c, (N c).getD i 0 = a + b * c) →
      ∃ m ds x y z : EF → EF,
        (∀ c, busColumns (m c) (ds c) [x c, y c, z c] betaEq <+: t.constraints (F c) (N c) betaEq)
          ∧ PolyDeg 2 m ∧ PolyDeg 2 ds ∧ PolyDeg 2 x ∧ PolyDeg 2 y ∧ PolyDeg 2 z) :
    BusDeg t := by
  intro betaEq F N hF hN k hk
  obtain ⟨m, ds, x, y, z, hpre, hm, hds, hx, hy, hz⟩ := h betaEq F N hF hN
  have heq : ∀ c, (t.constraints (F c) (N c) betaEq).getD k 0
      = [m c, betaEq.getD 0 0 * x c + (betaEq.getD 1 0 * y c + (betaEq.getD 2 0 * z c + 0))
          + betaEq.getLastD 0 * ds c].getD k 0 := by
    intro c
    obtain ⟨rest, hrest⟩ := hpre c
    rw [← hrest, busColumns_eq, List.getD_append _ _ _ _ (by simpa using hk)]
  simp only [heq]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simpa using hm
  · simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact ((((PolyDeg.const _).mul hx).add (((PolyDeg.const _).mul hy).add
      (((PolyDeg.const _).mul hz).add (PolyDeg.const _)))).add ((PolyDeg.const _).mul hds)).mono
      (by decide)

/-- **Each table's precompile bus is of degree at most 2**, and its constraints of degree at
most 10. -/
theorem tables_deg : ∀ t ∈ tables, AirDeg t ∧ t.airDegree ≤ 10 ∧ BusDeg t := by
  intro t ht
  refine ⟨(tables_airDeg t ht).1, by have := (tables_airDeg t ht).2; omega, ?_⟩
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · refine busDeg_of_prefix fun betaEq F N hF hN => ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, fun c => ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 5
    · show _ <+: executionConstraints (F c) (N c) betaEq
      simp only [executionConstraints]
      exact List.prefix_append _ _
    all_goals apply PolyDeg.mono (d := _) ?_ ?_
    all_goals poly_deg hF hN
    all_goals omega
  · refine busDeg_of_prefix fun betaEq F N hF hN => ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, fun c => ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 5
    · show _ <+: extensionConstraints (F c) (N c) betaEq
      simp only [extensionConstraints]
      repeat apply prefix_append_right
      exact List.prefix_rfl
    all_goals apply PolyDeg.mono (d := _) ?_ ?_
    all_goals poly_deg hF hN
    all_goals omega
  · refine busDeg_of_prefix fun betaEq F N hF hN => ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, fun c => ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 5
    · show _ <+: poseidonConstraints (F c) (N c) betaEq
      simp only [poseidonConstraints, Id.run, bind, pure]
      refine prefix_forIn_single (prefix_append_right _ (prefix_forIn_fst (prefix_forIn_fst ?_
        fun r s => List.prefix_append _ _) fun r s => List.prefix_append _ _))
        fun r s => List.prefix_append _ _
      repeat apply prefix_append_right
      exact List.prefix_rfl
    all_goals apply PolyDeg.mono (d := _) ?_ ?_
    all_goals poly_deg hF hN
    all_goals omega

end ZkLeanVM.Terminal
