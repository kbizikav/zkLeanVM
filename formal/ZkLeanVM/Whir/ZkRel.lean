module

public import ZkLeanVM.Whir.Cols
public import ZkLeanVM.Pads

@[expose] public section

/-!
# The relation the hiding opening carries, without the transcript

The hiding verifier carries `⟨f, W⟩ + Σ_i ⟨ξ_i, u_i⟩ = target`. Here it is a statement about a
table `T` (the message of the columns close to the round's tree) and polynomials `ξ` (those
close to the mask trees): `RelAt`.

* `tW`: the covector `W` at a point, the sum of the terms; `pdot`, `mdot`: a mask polynomial's
  first coefficients against its covector, and all of them.
* `MC`: polynomials close to the mask trees, tree by tree; they are few (`mc_list`), and
  polynomials close to the trees side by side are close to each (`mc_of_stack`).
* A batch of masked sumcheck rounds (`gZ`): if the relation fails, then but for one `eps` the
  batch's first claim is not the sum of the masked summand (`eps_bad`), and if no challenge is
  bad the relation the batch leaves fails of the folded table (`batch_clause`).
-/

namespace ZkLeanVM.Whir

open ZkStatement ZkStatement.Verifier ZkLeanVM.Fs ZkLeanVM.Air Polynomial

/-! ## The covector -/

/-- **The covector at a point**: the sum of the terms, each at the point without the challenges
drawn before it appeared. -/
def tW (terms : List Term) (ch : List EF) : EF :=
  (terms.map fun t => t.evaluate (ch.drop t.skip)).sum

theorem tW_append (a b : List Term) (ch : List EF) : tW (a ++ b) ch = tW a ch + tW b ch := by
  simp [tW]

theorem tW_scale (terms : List Term) (eps : EF) (ch : List EF) :
    tW (terms.map fun t => { t with coeff := t.coeff * eps }) ch = eps * tW terms ch := by
  unfold tW
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp, Term.evaluate]
  ring

/-- The verifier's sum of the terms. -/
theorem sum_terms (terms : List Term) (ch : List EF) :
    Verifier.sum (terms.map fun t => t.evaluate (ch.drop t.skip)) = tW terms ch :=
  sum_eq _

/-! ## A mask against its covector -/

/-- **A mask polynomial against its covector**: its first coefficients, one for each entry. -/
noncomputable def pdot : EF[X] → List EF → EF
  | _, [] => 0
  | p, a :: u => p.coeff 0 * a + pdot (divX p) u

theorem pdot_scale (c : EF) : ∀ (p : EF[X]) (u : List EF),
    pdot p (u.map (· * c)) = c * pdot p u
  | _, [] => by simp [pdot]
  | p, a :: u => by
    rw [List.map_cons, pdot, pdot, pdot_scale c (divX p) u]
    ring

theorem pdot_zipWith_add : ∀ (p : EF[X]) (u v : List EF), u.length = v.length →
    pdot p (List.zipWith (· + ·) u v) = pdot p u + pdot p v
  | _, [], [], _ => by simp [pdot]
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | p, a :: u, b :: v, h => by
    rw [List.zipWith_cons_cons, pdot, pdot, pdot,
      pdot_zipWith_add (divX p) u v (by simpa using h)]
    ring

theorem pdot_replicate_zero (k : ℕ) : ∀ p : EF[X], pdot p (List.replicate k 0) = 0 := by
  induction k with
  | zero => intro p; rfl
  | succ k ih => intro p; rw [List.replicate_succ, pdot, ih]; ring

theorem pdot_append_zeros (k : ℕ) : ∀ (p : EF[X]) (u : List EF),
    pdot p (u ++ List.replicate k 0) = pdot p u
  | p, [] => by rw [List.nil_append, pdot_replicate_zero]; rfl
  | p, a :: u => by rw [List.cons_append, pdot, pdot, pdot_append_zeros k (divX p) u]

/-- A combination of two polynomials, against a covector. -/
theorem pdot_lin (r : EF) : ∀ (p q : EF[X]) (u : List EF),
    pdot (p + C r * q) u = pdot p u + r * pdot q u
  | _, _, [] => by simp [pdot]
  | p, q, a :: u => by
    rw [pdot, pdot, pdot, divX_add, divX_C_mul, pdot_lin r (divX p) (divX q) u, coeff_add,
      coeff_C_mul]
    ring

theorem divX_ofCoeffs_cons (c : EF) (cs : List EF) : divX (ofCoeffs (c :: cs)) = ofCoeffs cs := by
  ext n
  rw [coeff_divX, coeff_ofCoeffs, coeff_ofCoeffs]
  rfl

/-- The verifier's product of a list of coefficients and a covector no longer than it. -/
theorem dotProduct_eq_pdot : ∀ (rv u : List EF), u.length ≤ rv.length →
    Verifier.dotProduct rv u = pdot (ofCoeffs rv) u
  | _, [], _ => by rw [dotProduct_nil_right]; rfl
  | [], _ :: _, h => by simp at h
  | c :: rv, a :: u, h => by
    rw [dotProduct_cons, pdot, divX_ofCoeffs_cons, coeff_ofCoeffs,
      dotProduct_eq_pdot rv u (by simpa using h)]
    rfl

/-- **The first `n` coefficients of a polynomial**, as a polynomial. -/
noncomputable def trn : ℕ → EF[X] → EF[X]
  | 0, _ => 0
  | n + 1, p => C (p.coeff 0) + X * trn n (divX p)

theorem coeff_trn : ∀ (n : ℕ) (p : EF[X]) (i : ℕ),
    (trn n p).coeff i = if i < n then p.coeff i else 0
  | 0, _, _ => by simp [trn]
  | n + 1, p, 0 => by simp [trn]
  | n + 1, p, i + 1 => by
    rw [trn, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, coeff_trn n (divX p) i, coeff_divX]
    simp

theorem degree_trn_lt (n : ℕ) (p : EF[X]) : (trn n p).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_trn, ite_eq_right fun h => absurd h (by omega)]

/-- The covector of a point's powers: the first coefficients' polynomial at the point. -/
theorem pdot_geometric (x : EF) : ∀ (n : ℕ) (p : EF[X]) (s : EF),
    pdot p (geometric s x n) = s * (trn n p).eval x
  | 0, _, _ => by simp [geometric, pdot, trn]
  | n + 1, p, s => by
    rw [geometric, pdot, pdot_geometric x n (divX p) (s * x), trn]
    simp only [eval_add, eval_C, eval_mul, eval_X]
    ring

theorem powers_three (r : EF) : powers r 3 = [1, r, r ^ 2] := by
  simp [powers, List.range_succ_eq_map, EF_pow_eq]

theorem pdot_powers (p : EF[X]) (r : EF) :
    pdot p (powers r 3) = p.coeff 0 + p.coeff 1 * r + p.coeff 2 * r ^ 2 := by
  rw [powers_three]
  simp only [pdot, coeff_divX]
  ring

/-- **The masks against their covectors.** -/
noncomputable def mdot : List EF[X] → List (List EF) → EF
  | p :: ps, u :: us => pdot p u + mdot ps us
  | _, _ => 0

theorem mdot_nil_right (ξ : List EF[X]) : mdot ξ [] = 0 := by
  cases ξ <;> rfl

theorem mdot_scale (c : EF) : ∀ (ξ : List EF[X]) (us : List (List EF)),
    mdot ξ (us.map (·.map (· * c))) = c * mdot ξ us
  | [], us => by simp [mdot]
  | _ :: _, [] => by simp [mdot]
  | p :: ξ, u :: us => by
    rw [List.map_cons, mdot, mdot, pdot_scale, mdot_scale c ξ us]
    ring

/-- Covectors appended: the first masks against the first, the rest against the rest. -/
theorem mdot_append : ∀ (ξ : List EF[X]) (us us' : List (List EF)), us.length ≤ ξ.length →
    mdot ξ (us ++ us') = mdot ξ us + mdot (ξ.drop us.length) us'
  | ξ, [], us', _ => by simp [mdot_nil_right]
  | [], _ :: _, _, h => by simp at h
  | p :: ξ, u :: us, us', h => by
    rw [List.cons_append, mdot, mdot, mdot_append ξ us us' (by simpa using h), List.length_cons,
      List.drop_succ_cons]
    ring

/-- Masks past the covectors count for nothing. -/
theorem mdot_take : ∀ (ξ : List EF[X]) (us : List (List EF)),
    mdot (ξ.take us.length) us = mdot ξ us
  | [], us => by simp
  | _ :: _, [] => by simp [mdot_nil_right]
  | p :: ξ, u :: us => by
    rw [List.length_cons, List.take_succ_cons, mdot, mdot, mdot_take ξ us]

theorem mdot_lin (r : EF) : ∀ (B ξ : List EF[X]) (us : List (List EF)),
    B.length = ξ.length →
    mdot (List.zipWith (fun p q => p + C r * q) B ξ) us = mdot B us + r * mdot ξ us
  | [], [], us, _ => by simp [mdot]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | b :: B, x :: ξ, [], _ => by simp [mdot]
  | b :: B, x :: ξ, u :: us, h => by
    rw [List.zipWith_cons_cons, mdot, mdot, mdot, pdot_lin,
      mdot_lin r B ξ us (by simpa using h)]
    ring

/-- The verifier's claim on the message, the reveals taken off. -/
theorem foldl_reveals : ∀ (rvs us : List (List EF)) (init : EF),
    List.Forall₂ (fun (rv u : List EF) => u.length ≤ rv.length) rvs us →
    (rvs.zip us).foldl (fun claim (x : List EF × List EF) => claim - Verifier.dotProduct x.1 x.2)
        init
      = init - mdot (rvs.map ofCoeffs) us
  | [], [], init, _ => by simp [mdot]
  | rv :: rvs, u :: us, init, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h
    rw [List.zip_cons_cons, List.foldl_cons, foldl_reveals rvs us _ h2, List.map_cons, mdot,
      dotProduct_eq_pdot rv u h1]
    ring

/-! ## The relation -/

/-- **The relation, of a table and mask polynomials**: the covector summed against the table over
the cube, plus the masks against their covectors, is the target. -/
def RelAt (n : ℕ) (rel : Relation) (T : List EF) (ξ : List EF[X]) : Prop :=
  (cubeSum n fun y => tW rel.terms (rel.challenges ++ y) * evalMultilinearByEvals T y)
    + mdot ξ rel.masks = rel.target

/-! ## Polynomials close to the mask trees -/

/-- **Polynomials close to trees, tree by tree**: each tree's rows and width, and as many
polynomials as the widths. -/
def MC (N D : ℕ) (xs : ℕ → EF) (a : ℕ) : List ((ℕ → List EF) × ℕ) → List EF[X] → Prop
  | [], ξ => ξ = []
  | t :: ts, ξ => CClose N D t.2 xs a t.1 (ξ.take t.2) ∧ MC N D xs a ts (ξ.drop t.2)

/-- The trees' widths together. -/
def widths (ts : List ((ℕ → List EF) × ℕ)) : ℕ := (ts.map (·.2)).sum

theorem widths_cons (t : (ℕ → List EF) × ℕ) (ts : List ((ℕ → List EF) × ℕ)) :
    widths (t :: ts) = t.2 + widths ts := by
  simp [widths]

theorem widths_append (ts ts' : List ((ℕ → List EF) × ℕ)) :
    widths (ts ++ ts') = widths ts + widths ts' := by
  simp [widths]

theorem MC.length {N D a : ℕ} {xs : ℕ → EF} : ∀ {ts : List ((ℕ → List EF) × ℕ)} {ξ : List EF[X]},
    MC N D xs a ts ξ → ξ.length = widths ts
  | [], ξ, h => by rw [show ξ = [] from h]; rfl
  | t :: ts, ξ, h => by
    have h1 := h.1.1
    have h2 := MC.length h.2
    rw [List.length_take] at h1
    rw [List.length_drop] at h2
    rw [widths_cons]
    omega

/-- Polynomials close to trees and more trees: to the first, and to the rest. -/
theorem MC.append {N D a : ℕ} {xs : ℕ → EF} : ∀ {ts ts' : List ((ℕ → List EF) × ℕ)}
    {ξ : List EF[X]}, MC N D xs a (ts ++ ts') ξ →
    MC N D xs a ts (ξ.take (widths ts)) ∧ MC N D xs a ts' (ξ.drop (widths ts))
  | [], ts', ξ, h => by
    refine ⟨?_, by simpa [widths] using h⟩
    show List.take (widths []) ξ = []
    simp [widths]
  | t :: ts, ts', ξ, h => by
    obtain ⟨h1, h2⟩ := MC.append (ts := ts) (ts' := ts') h.2
    rw [widths_cons]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
      exact h.1
    · rw [List.drop_take, Nat.add_sub_cancel_left]
      exact h1
    · rw [← List.drop_drop]
      exact h2

/-- **The polynomials close to trees are few**: as many as the code's list to the power of the
number of trees. -/
theorem mc_list {N D a ℓ : ℕ} {xs : ℕ → EF}
    (hc : ∀ W u, ∃ cs : List (List EF[X]), cs.length ≤ ℓ ∧ ∀ P, CClose N D W xs a u P → P ∈ cs) :
    ∀ ts : List ((ℕ → List EF) × ℕ), ∃ L : List (List EF[X]), L.length ≤ ℓ ^ ts.length ∧
      ∀ ξ, MC N D xs a ts ξ → ξ ∈ L
  | [] => ⟨[[]], by simp, fun ξ h => by simp [show ξ = [] from h]⟩
  | t :: ts => by
    obtain ⟨cs, hcs, hmem⟩ := hc t.2 t.1
    obtain ⟨L, hL, hmemL⟩ := mc_list hc ts
    refine ⟨(cs ×ˢ L).map fun x => x.1 ++ x.2, ?_, fun ξ h => ?_⟩
    · rw [List.length_map, List.length_product, List.length_cons, pow_succ']
      exact Nat.mul_le_mul hcs hL
    · exact List.mem_map.mpr ⟨(ξ.take t.2, ξ.drop t.2),
        List.mem_product.mpr ⟨hmem _ h.1, hmemL _ h.2⟩, List.take_append_drop _ _⟩

/-- **Polynomials close to the trees side by side are close to each.** -/
theorem mc_of_stack {N D a : ℕ} {xs : ℕ → EF} : ∀ (ts : List ((ℕ → List EF) × ℕ))
    (ξ : List EF[X]), (∀ t ∈ ts, ∀ j < N, (t.1 j).length = t.2) →
    CClose N D (widths ts) xs a (fun j => ts.flatMap (·.1 j)) ξ → MC N D xs a ts ξ
  | [], ξ, _, h => List.length_eq_zero_iff.mp (by simpa [widths] using h.1)
  | t :: ts, ξ, hl, h => by
    have hlen : ξ.length = t.2 + widths ts := by rw [h.1, widths_cons]
    have hsplit := CClose.split (P₁ := ξ.take t.2) (P₂ := ξ.drop t.2) (W₂ := widths ts)
      (u₁ := t.1) (u₂ := fun j => ts.flatMap (·.1 j))
      (by rw [List.length_take]; omega) (hl t List.mem_cons_self) (by
        rw [List.take_append_drop, ← widths_cons]
        exact h)
    exact ⟨hsplit.1, mc_of_stack ts _ (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht'))
      hsplit.2⟩

/-! ## A batch of masked sumcheck rounds -/

/-- The masks of a batch, as pads: three coefficients each. -/
noncomputable def padOf (news : List EF[X]) : ℕ → EF := fun i => (news.getD (i / 3) 0).coeff (i % 3)

theorem maskTerm_padOf (news : List EF[X]) (j : ℕ) (r : EF) :
    maskTerm (padOf news) 0 2 j r = pdot (news.getD j 0) (powers r 3) := by
  rw [maskTerm_eq, pdot_powers]
  have e : ∀ c < 3, padOf news (0 + j * (2 + 1) + c) = (news.getD j 0).coeff c := fun c hc => by
    unfold padOf
    rw [show (0 + j * (2 + 1) + c) / 3 = j by omega, show (0 + j * (2 + 1) + c) % 3 = c by omega]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, e 0 (by norm_num),
    e 1 (by norm_num), e 2 (by norm_num)]
  ring

/-- The batch's masks against the powers of its challenges: the mask at the challenges. -/
theorem mdot_powers (news : List EF[X]) : ∀ (cs : List EF) (k : ℕ),
    k + cs.length ≤ news.length →
    mdot (news.drop k) (cs.map (powers · 3))
      = ((cs.zipIdx k).map fun (rj : EF × ℕ) => maskTerm (padOf news) 0 2 rj.2 rj.1).sum
  | [], _, _ => by simp [mdot_nil_right]
  | c :: cs, k, h => by
    have hk : k < news.length := by simp at h; omega
    rw [List.drop_eq_getElem_cons hk, List.map_cons, mdot, mdot_powers news cs (k + 1)
      (by simp at h; omega), List.zipIdx_cons, List.map_cons, List.sum_cons, maskTerm_padOf,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- **The masked summand of a batch**: `eps` times the relation's summand, a constant for the
masks before the batch, and the batch's masks, one for each coordinate. -/
noncomputable def gZ (n k : ℕ) (W : List EF → EF) (T : List EF) (eps c₀ : EF) (pad : ℕ → EF) :
    List EF → EF :=
  fun z => eps * gSum n k W T z + (c₀ + maskFn pad 0 2 z.reverse)

theorem degLE_gZ {n : ℕ} {W : List EF → EF} (hW : Aff n W) (k : ℕ) (T : List EF) (eps c₀ : EF)
    (pad : ℕ → EF) : DegLE 2 (gZ n k W T eps c₀ pad) :=
  (DegLE.const_mul eps (degLE_gSum hW k T)).add
    (((DegLE.const c₀).mono (Nat.zero_le 2)).add (degLE_maskFn pad 0 2).reverse)

theorem cubeSum_const (c : EF) : ∀ k : ℕ, cubeSum k (fun _ => c) = 2 ^ k * c
  | 0 => by simp [cubeSum]
  | k + 1 => by rw [cubeSum, cubeSum_const c k, pow_succ]; ring

theorem gZ_start {n k : ℕ} (hk : k ≤ n) (W : List EF → EF) (T : List EF) (eps c₀ : EF)
    (pad : ℕ → EF) :
    cubeSum k (fun z => gZ n k W T eps c₀ pad (z ++ []))
      = eps * (cubeSum n fun y => W y * evalMultilinearByEvals T y)
        + (2 ^ k * c₀ + cubeSum k (maskFn pad 0 2)) := by
  unfold gZ
  rw [cubeSum_add, cubeSum_mul_left, gSum_start hk, cubeSum_add, cubeSum_const]
  congr 2
  simp only [List.append_nil]
  exact cubeSum_reverse k (maskFn pad 0 2)

theorem gZ_end {n k : ℕ} (hk : k ≤ n) (W : List EF → EF) (T : List EF) (eps c₀ : EF)
    (pad : ℕ → EF) {cs : List EF} (hcs : cs.length = k) :
    gZ n k W T eps c₀ pad (cs.reverse ++ [])
      = eps * (cubeSum (n - k) fun y' =>
          W (cs ++ y') * evalMultilinearByEvals T (cs ++ y')) + (c₀ + maskFn pad 0 2 cs) := by
  unfold gZ
  rw [gSum_end hk W T hcs, List.append_nil, List.reverse_reverse]

theorem two_pow_ne_zero_EF (k : ℕ) : (2 : EF) ^ k ≠ 0 := by
  have h2 : (2 : EF) ≠ 0 := by
    intro e
    have h : ((2 : ℕ) : EF) = 0 := by exact_mod_cast e
    rw [CharP.cast_eq_zero_iff EF P] at h
    have := Nat.le_of_dvd (by norm_num) h
    norm_num [P] at this
  exact pow_ne_zero k h2

/-- The scale the masks before a batch take: `eps` over the cube's size. -/
theorem scale_eq (eps : EF) (k : ℕ) : eps * ((EF.ofBase 2).pow k).inv = eps * ((2 : EF) ^ k)⁻¹ := by
  rw [EF_inv_eq, EF_pow_eq, ofBase_two]

/-- **The relation a batch leaves.** -/
def batchRel (rel : Relation) (eps : EF) (k : ℕ) (gammas : List EF) (claim : EF) : Relation :=
  { target := claim
    terms := rel.terms.map fun t => { t with coeff := t.coeff * eps }
    masks := rel.masks.map (·.map (· * (eps * ((EF.ofBase 2).pow k).inv)))
      ++ gammas.map (powers · zkWhirEll)
    challenges := rel.challenges ++ gammas }

/-- The constant of the masked summand: the masks before the batch, scaled. -/
noncomputable def c0 (rel : Relation) (ξ : List EF[X]) (eps : EF) (k : ℕ) : EF :=
  eps * ((2 : EF) ^ k)⁻¹ * mdot ξ rel.masks

/-- **The batch's `eps`.** If the relation fails of a table and masks, then but for one `eps`
the batch's first claim is not the sum of the masked summand. -/
theorem eps_bad {n k : ℕ} (hk : k ≤ n) {rel : Relation} {T : List EF} {ξ : List EF[X]}
    (hno : ¬ RelAt n rel T ξ) (maskSum : EF) (pad : ℕ → EF) :
    ∃ S : Finset EF, S.card ≤ 1 ∧ ∀ eps ∉ S,
      eps * rel.target + maskSum ≠ cubeSum k (fun z =>
        gZ n k (fun y => tW rel.terms (rel.challenges ++ y)) T eps (c0 rel ξ eps k) pad
          (z ++ [])) := by
  classical
  set R := (cubeSum n fun y => tW rel.terms (rel.challenges ++ y) * evalMultilinearByEvals T y)
    + mdot ξ rel.masks with hR
  have hd : rel.target - R ≠ 0 := fun e => hno (sub_eq_zero.mp e).symm
  refine ⟨{(cubeSum k (maskFn pad 0 2) - maskSum) / (rel.target - R)}, by simp,
    fun eps heps e => heps ?_⟩
  rw [gZ_start hk, c0] at e
  have h2 := two_pow_ne_zero_EF k
  have e' : eps * (rel.target - R) = cubeSum k (maskFn pad 0 2) - maskSum := by
    rw [hR]
    have : (2 : EF) ^ k * (eps * ((2 : EF) ^ k)⁻¹ * mdot ξ rel.masks) = eps * mdot ξ rel.masks := by
      field_simp
    rw [this] at e
    linear_combination e
  rw [Finset.mem_singleton, eq_div_iff hd]
  exact e'

/-- **After a batch**: if the first claim is not the sum of the masked summand and no challenge
is bad, the relation the batch leaves fails of the folded table. -/
theorem batch_clause {n k : ℕ} (hk : k ≤ n) {rel : Relation}
    (hW : Aff n fun y => tW rel.terms (rel.challenges ++ y)) {T : List EF}
    (hT : T.length = 2 ^ n) {ξ : List EF[X]} (hξ : ξ.length = rel.masks.length + k)
    {eps maskSum value : EF} {rounds : List (List EF × EF)} (hl : rounds.length = k)
    (hne : eps * rel.target + maskSum ≠ cubeSum k (fun z =>
      gZ n k (fun y => tW rel.terms (rel.challenges ++ y)) T eps (c0 rel ξ eps k)
        (padOf (ξ.drop rel.masks.length)) (z ++ [])))
    (hkept : SumcheckKept 2 (gZ n k (fun y => tW rel.terms (rel.challenges ++ y)) T eps
      (c0 rel ξ eps k) (padOf (ξ.drop rel.masks.length))) k rounds)
    (hclaim : sumcheckClaim (eps * rel.target + maskSum) rounds = some value) :
    ¬ RelAt (n - k) (batchRel rel eps k (rounds.map (·.2)) value)
      (bindAll (rounds.map (·.2)) T) ξ := by
  have hlen : (rounds.map (·.2)).length = k := by rw [List.length_map, hl]
  have h := sumcheck_sound (degLE_gZ hW k T eps (c0 rel ξ eps k)
    (padOf (ξ.drop rel.masks.length))) rounds [] _ value (by rw [hl]; exact hne) hclaim
    (sumcheckKept_done hkept hl)
  rw [sumcheckPoint, gZ_end hk _ _ _ _ _ hlen] at h
  intro hrel
  apply h
  have hp := mdot_powers (ξ.drop rel.masks.length) (rounds.map (·.2)) 0
    (by rw [List.length_drop, hlen]; omega)
  rw [List.drop_zero] at hp
  have hm : mdot ξ (rel.masks.map (·.map
        (· * (eps * ((EF.ofBase 2).pow k).inv)))
        ++ (rounds.map (·.2)).map (powers · zkWhirEll))
      = c0 rel ξ eps k + maskFn (padOf (ξ.drop rel.masks.length)) 0 2 (rounds.map (·.2)) := by
    rw [mdot_append _ _ _ (by rw [List.length_map]; omega)]
    simp only [List.length_map]
    rw [mdot_scale, scale_eq, c0]
    congr 1
  have hrel' : (cubeSum (n - k) fun y =>
      tW (rel.terms.map fun t => { t with coeff := t.coeff * eps })
        (rel.challenges ++ rounds.map (·.2) ++ y)
        * evalMultilinearByEvals (bindAll (rounds.map (·.2)) T) y)
      + mdot ξ (rel.masks.map (·.map
        (· * (eps * ((EF.ofBase 2).pow k).inv)))
        ++ (rounds.map (·.2)).map (powers · zkWhirEll)) = value := hrel
  have hsum : (cubeSum (n - k) fun y =>
      tW (rel.terms.map fun t => { t with coeff := t.coeff * eps })
        (rel.challenges ++ rounds.map (·.2) ++ y)
        * evalMultilinearByEvals (bindAll (rounds.map (·.2)) T) y)
      = eps * (cubeSum (n - k) fun y' =>
        tW rel.terms (rel.challenges ++ (rounds.map (·.2) ++ y'))
          * evalMultilinearByEvals T (rounds.map (·.2) ++ y')) := by
    rw [← cubeSum_mul_left]
    refine cubeSum_congr fun y _ hy => ?_
    rw [tW_scale, evalML_bindAll _ _ _ (by rw [hT, hlen, hy]; congr 1; omega),
      List.append_assoc]
    ring
  rw [← hrel', hm, hsum]

end ZkLeanVM.Whir
