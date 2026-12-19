module

public import ArkLib.Data.CodingTheory.GuruswamiSudan.Correctness
public import ZkLeanVM.Whir.ColsArk
public import ZkLeanVM.Vm.Link

@[expose] public section

/-!
# List decoding a masked column

At the first oracle the evaluation points and returned symbols lie in the base
field. The agreement threshold forces every coefficient into that same field
(`base_of_cclose`). A single KoalaBear decoding call therefore suffices per column.
-/

namespace ZkLeanVM.Extract.Decoder

open ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Whir ZkLeanVM.Vm Polynomial
open CompPoly CompPoly.GuruswamiSudan GuruswamiSudan

set_option maxHeartbeats 600000

def spec (n k a m : ℕ) :=
  execParamsOfMultiplicityAndDegree k (n - a) m (m * a - 1)

def Certified (n k a m : ℕ) := GSParamCert k n (n - a) (spec n k a m)

theorem certified {n k a m : ℕ} (hk : 1 < k) (hm : 0 < m)
    (room : let D := m * a - 1
            let L := D / (k - 1)
            (L + 1) * (2*D + 2 - (k - 1)*L) / 2 > n * (m * (m + 1) / 2))
    (good : m * a - 1 < m * (n - (n - a))) : Certified n k a m := by
  refine ⟨rfl, rfl, hm, ?_, good⟩
  change numVars k (m*a - 1) > numConstraints n m
  rw [numVars_eq_of_gt_one hk, numConstraints, card_constraintIndices]
  exact room

abbrev K := KoalaBear.Field

abbrev Backend := GSFilteredCoreContext K

/-- Lee–O’Sullivan interpolation and a bounded Roth–Ruckenstein search. -/
def reference : Backend :=
  filteredCoreContextOfInterpRootContexts koalaBearLeeDirectInterpContext koalaBearRothRootContext

def optimized : Backend :=
  filteredCoreContextOfInterpRootContexts koalaBearApproximantBasisInterpContext
    koalaBearAlekhnovichNttFastRootContext

-- Every WHIR evaluation point is already in the base field.
def base (h i : ℕ) : K := (twoAdicGenerator h).pow i

theorem base_inj {h : ℕ} (small : h ≤ 24) :
    Function.Injective (fun i : Fin (2^h) => base h i.val) := by
  intro i j e
  exact Fin.ext (domPt_inj small i.val i.isLt j.val j.isLt (congrArg EF.ofBase e))

def toK (x : F) : K := x
def fromK (x : K) : F := x

def project (u : EF) : K := toK u.c0

private theorem scale (u : EF) (x : F) : u * EF.ofBase x =
    ⟨u.c0*x, u.c1*x, u.c2*x, u.c3*x, u.c4*x⟩ := by
  have h : ∀ a : F, Fin.mul a 0 = 0 := fun a => mul_zero a
  simp only [HMul.hMul, Mul.mul, EF.ofBase]
  simp [h]

@[simp] private theorem project_zero : project 0 = 0 := rfl

private theorem project_horner (u v : EF) (x : K) :
    project (u * EF.ofBase (fromK x) + v) = project u * x + project v := by rw [scale]; rfl

noncomputable def part (l : List EF) : K[X] :=
  l.foldr (fun x acc => acc * X + C (project x)) 0

theorem part_eval (l : List EF) (x : K) :
    (part l).eval x = project ((ofCoeffs l).eval (EF.ofBase (fromK x))) := by
  induction l with
  | nil => simp [part]
  | cons a l ih =>
    change (part l * X + C (project a)).eval x = _
    rw [ofCoeffs_cons, eval_add, eval_mul, eval_X, eval_C, ih,
      eval_add, eval_mul, eval_X, eval_C, project_horner]

theorem part_coeff (l : List EF) (n : ℕ) :
    (part l).coeff n = project (l.getD n 0) := by
  induction l generalizing n with
  | nil => simp [part]
  | cons a l ih =>
    change (part l * X + C (project a)).coeff n = _
    cases n with
    | zero => simp
    | succ n => simp [ih, coeff_C_succ]

theorem part_degree {l : List EF} {k : ℕ} (hl : l.length ≤ k) :
    (part l).degree < (k : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [part_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (hl.trans hi)]
  exact project_zero

theorem of_coeffs {p : EF[X]} {k : ℕ} (hk : p.natDegree < k) :
    ofCoeffs ((List.range k).map p.coeff) = p := by
  ext i
  rw [coeff_ofCoeffs, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < k
  · simp [List.getElem?_range hi]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi),
      coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hk (Nat.le_of_not_lt hi))]
    rfl

abbrev Candidate := CompPoly.CPolynomial K

def receive (h : ℕ) (ys : List EF) : GSReceivedWord K :=
  let arr := ys.toArray
  ⟨Array.ofFn fun i : Fin (2^h) => (base h i.val, project (arr[i.val]?.getD 0))⟩

variable (backend : Backend)

def candidates (h k a m : ℕ) (ys : List EF) : List Candidate :=
  (decodeWithParams backend (spec (2^h) k a m) (receive h ys)).toList.dedup

def points {h : ℕ} (small : h ≤ 24) : Fin (2^h) ↪ K :=
  ⟨fun i => base h i.val, base_inj small⟩

theorem represents {h : ℕ} (small : h ≤ 24) (ys : ℕ → EF) :
    RepresentsArkInput (receive h ((List.range (2^h)).map ys)) (points small)
      (fun i => project (ys i.val)) := by
  unfold RepresentsArkInput
  change Array.ofFn (n := 2^h) _ = _
  congr 1
  funext i
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some]
  rfl

theorem in_candidates {h k a m : ℕ} (small : h ≤ 24)
    (cert : Certified (2^h) k a m)
    (ys : ℕ → EF) {l : List EF} (len : l.length = k)
    (hit : a ≤ ((Finset.range (2^h)).filter fun j =>
      ys j = (ofCoeffs l).eval (domPt h j)).card) :
    ∃ q ∈ candidates backend h k a m ((List.range (2^h)).map ys),
      q.toPoly = part l := by
  let ω : Fin (2^h) ↪ K := points small
  let f : Fin (2^h) → K := fun i => project (ys i.val)
  have rep := represents small ys
  have agree : a ≤ (Finset.univ.filter fun i : Fin (2^h) =>
      f i = (part l).eval (ω i)).card := by
    refine hit.trans (le_trans ?_ (Finset.card_image_le (f := Fin.val)))
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj, eq⟩ := Finset.mem_filter.mp hj
    let i : Fin (2^h) := ⟨j, Finset.mem_range.mp hj⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [part_eval]
    exact congrArg project eq
  have good : part l ∈ GSSpecSet k (2^h - a) ω f := by
    refine ⟨part_degree len.le, ?_⟩
    have add := agreement_card_add_hammingDist (ωs := ω) (f := f) (part l)
    omega
  obtain ⟨q, mem, eq⟩ := decodeWithParams_complete backend _ cert rep good
  exact ⟨q, List.mem_dedup.mpr mem, eq⟩

def coefficients (k : ℕ) (q : Candidate) :=
  (List.range k).map fun i => EF.ofBase (fromK (q.coeff i))

theorem coefficients_eq {p : EF[X]} {q : Candidate} {k : ℕ}
    (base : ∀ i, IsBase (p.coeff i)) (eq : q.toPoly = part ((List.range k).map p.coeff)) :
    coefficients k q = (List.range k).map p.coeff := by
  apply List.map_congr_left
  intro j hj
  rw [CPolynomial.coeff_toPoly, eq, part_coeff]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (List.mem_range.mp hj), Option.map_some, Option.getD_some]
  exact (base j).symm

def scalar (h k a m : ℕ) (ys : List EF) : List (List EF) :=
  (candidates backend h k a m ys).map (coefficients k)

/-- Bound the candidates before the extension-field agreement check and the first join. -/
theorem scalar_length {h k a m : ℕ} (small : h ≤ 24)
    (cert : Certified (2^h) k a m) (pos : 2^h * (k - 1) < a * a)
    (ha : a ≤ 2^h) (ys : ℕ → EF) :
    (scalar backend h k a m ((List.range (2^h)).map ys)).length ≤
      Code.pairwiseJohnsonListBound (2^h) (k - 1) a := by
  let cs := candidates backend h k a m ((List.range (2^h)).map ys)
  let agreement := fun p : Candidate => Finset.univ.filter fun i : Fin (2^h) =>
    project (ys i.val) = p.toPoly.eval (base h i.val)
  have valid : ∀ p ∈ cs.toFinset, p.toPoly.degree < k ∧ a ≤ (agreement p).card := by
    intro p hp
    have mem : p ∈ cs := List.mem_toFinset.mp hp
    obtain ⟨deg, near⟩ := decodeWithParams_sound backend _ cert (represents small ys)
      (List.mem_dedup.mp mem)
    have add := agreement_card_add_hammingDist (ωs := points small)
      (f := fun i => project (ys i.val)) p.toPoly
    change (agreement p).card + _ = _ at add
    exact ⟨deg, by omega⟩
  have pairs : ∀ p ∈ cs.toFinset, ∀ q ∈ cs.toFinset, p ≠ q →
      (agreement p ∩ agreement q).card ≤ k - 1 := by
    intro p hp q hq ne
    refine card_eval_eq_le (xs := base h)
      (fun i hi j hj he => congrArg Fin.val (base_inj small (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) he))
      (valid p hp).1 (valid q hq).1 (mt CPolynomial.toPoly_inj.mp ne) _ ?_
    intro j hj
    obtain ⟨a, b⟩ := Finset.mem_inter.mp hj
    exact (Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2
  have bound := Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le cs.toFinset agreement a (k - 1)
    (fun p hp => (valid p hp).2) pairs
  have unique : cs.Nodup := List.nodup_dedup _
  rw [Fintype.card_fin, List.toFinset_card_of_nodup unique] at bound
  rw [scalar, List.length_map]
  exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt pos)).mpr bound

theorem scalar_ok {h k a m : ℕ} (small : h ≤ 24)
    (cert : Certified (2^h) k a m) (pos : 0 < k) :
    ∀ (ys : ℕ → EF) (p : EF[X]), (∀ i, IsBase (p.coeff i)) → p.natDegree ≤ k - 1 →
      a ≤ ((Finset.range (2^h)).filter fun j => ys j = p.eval (domPt h j)).card →
      ∃ l ∈ scalar backend h k a m ((List.range (2^h)).map ys), l.length = k ∧ ofCoeffs l = p := by
  intro ys p coeff degree hit
  let l := (List.range k).map p.coeff
  have len : l.length = k := by simp [l]
  have eq : ofCoeffs l = p := of_coeffs (by omega)
  rw [← eq] at hit
  obtain ⟨q, mem, part_eq⟩ := in_candidates backend small cert ys len hit
  exact ⟨l, List.mem_map.mpr ⟨q, mem, coefficients_eq coeff part_eq⟩, len, eq⟩

end ZkLeanVM.Extract.Decoder
