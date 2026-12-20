module

public import LeanVM.Piop
public import LeanVMStatement.Verifier.Pads

@[expose] public section

/-!
# Masked proofs: what the forms say of the pads

The pads are cells of the committed polynomial, so they are fixed before any challenge: `pad`
is their values. A form stands for a value, `padEval pad`. The verifier's checks are forms that
must vanish; `finish` leaves one claim on the pads, and if that claim is true then every form
vanishes, the challenge that combines them not being bad (`finish_sound`).
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier Finset Polynomial

/-- The value a form stands for. -/
def padEval (pad : ℕ → EF) (a : Affine) : EF :=
  a.constant + (a.pads.map fun x => x.2 * pad x.1).sum

theorem padEval_const (pad : ℕ → EF) (c : EF) : padEval pad (Affine.const c) = c := by
  simp [padEval, Affine.const]

theorem combine_foldl (pad : ℕ → EF) : ∀ (parts : List (EF × Affine)) (acc : Affine),
    padEval pad (parts.foldl
      (fun sum (x : EF × Affine) => (⟨sum.constant + x.1 * x.2.constant,
        sum.pads ++ x.2.pads.map fun (y : ℕ × EF) => (y.1, x.1 * y.2)⟩ : Affine)) acc)
      = padEval pad acc + (parts.map fun p => p.1 * padEval pad p.2).sum
  | [], acc => by simp
  | p :: parts, acc => by
    rw [List.foldl_cons, combine_foldl pad parts]
    simp only [padEval, List.map_append, List.sum_append, List.map_map, List.map_cons,
      List.sum_cons]
    have : (List.map ((fun x => x.2 * pad x.1) ∘ fun y : ℕ × EF => (y.1, p.1 * y.2)) p.2.pads).sum
        = p.1 * (List.map (fun x => x.2 * pad x.1) p.2.pads).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg _ (List.map_congr_left fun y _ => by simp [mul_assoc])
    rw [this]
    ring

theorem padEval_combine (pad : ℕ → EF) (parts : List (EF × Affine)) :
    padEval pad (Affine.combine parts) = (parts.map fun p => p.1 * padEval pad p.2).sum := by
  have := combine_foldl pad parts (Affine.const 0)
  rw [padEval_const, zero_add] at this
  exact this

/-- A form stands for its value. -/
def LinearSem.pads (pad : ℕ → EF) : LinearSem Affine where
  sem := padEval pad
  sem_const := padEval_const pad
  sem_addScaled := fun acc scale other => by
    show padEval pad (Affine.combine [(1, acc), (scale, other)]) = _
    simp [padEval_combine]

/-! ## The claim `finish` leaves -/

/-- `⟨pads, covector⟩`. -/
def padDot (pad : ℕ → EF) (covector : Array EF) : EF :=
  ∑ j ∈ range covector.size, pad j * covector[j]?.getD 0

/-- A pad the covector has no entry for counts for nothing: it is to be zero. -/
theorem padDot_modify (pad : ℕ → EF) {a : Array EF} {i : ℕ} (hi : a.size ≤ i → pad i = 0)
    (d : EF) : padDot pad (a.modify i (· + d)) = padDot pad a + pad i * d := by
  have hterm : ∀ j ∈ range a.size, pad j * ((a.modify i (· + d))[j]?.getD 0)
      = pad j * a[j]?.getD 0 + if i = j then pad j * d else 0 := by
    intro j hj
    have hj' : j < a.size := mem_range.mp hj
    rw [Array.getElem?_modify]
    split
    · simp [Array.getElem?_eq_getElem hj', mul_add]
    · simp
  rw [padDot, Array.size_modify, sum_congr rfl hterm, sum_add_distrib, sum_ite_eq]
  by_cases h : i < a.size
  · simp [padDot, h]
  · simp [padDot, h, hi (not_lt.mp h)]

theorem padDot_pads (pad : ℕ → EF) (w : EF) : ∀ (pads : List (ℕ × EF)) (a : Array EF),
    (∀ i, a.size ≤ i → pad i = 0) →
    (pads.foldl (fun cov (x : ℕ × EF) => cov.modify x.1 (· + w * x.2)) a).size = a.size
      ∧ padDot pad (pads.foldl (fun cov (x : ℕ × EF) => cov.modify x.1 (· + w * x.2)) a)
        = padDot pad a + w * (pads.map fun x => x.2 * pad x.1).sum
  | [], a, _ => by simp
  | x :: pads, a, h => by
    obtain ⟨h1, h2⟩ := padDot_pads pad w pads (a.modify x.1 (· + w * x.2))
      (fun i hi => h i (by rwa [Array.size_modify] at hi))
    rw [List.foldl_cons, h1, h2, padDot_modify pad (h x.1), Array.size_modify]
    refine ⟨rfl, ?_⟩
    rw [List.map_cons, List.sum_cons]
    ring

/-- The covector and the target, from the checks and the challenge. -/
def finishOut (l : Ledger) (eta : EF) : Array EF × EF :=
  let weighted := List.zip l.relations (powers eta l.relations.length)
  (weighted.foldl
      (fun (covector : Array EF) (x : Affine × EF) =>
        x.1.pads.foldl (fun covector (y : ℕ × EF) => covector.modify y.1 (· + x.2 * y.2)) covector)
      (Array.replicate l.next 0),
    weighted.foldl (fun target (x : Affine × EF) => target - x.2 * x.1.constant) 0)

theorem finish_fold (pad : ℕ → EF) : ∀ (weighted : List (Affine × EF)) (a : Array EF)
    (target : EF), (∀ i, a.size ≤ i → pad i = 0) →
    (weighted.foldl (fun (covector : Array EF) (x : Affine × EF) =>
        x.1.pads.foldl (fun covector (y : ℕ × EF) => covector.modify y.1 (· + x.2 * y.2)) covector)
      a).size = a.size
    ∧ padDot pad (weighted.foldl (fun (covector : Array EF) (x : Affine × EF) =>
        x.1.pads.foldl (fun covector (y : ℕ × EF) => covector.modify y.1 (· + x.2 * y.2)) covector)
      a) - weighted.foldl (fun target (x : Affine × EF) => target - x.2 * x.1.constant) target
      = padDot pad a - target + (weighted.map fun x => x.2 * padEval pad x.1).sum
  | [], a, target, _ => by simp
  | x :: weighted, a, target, h => by
    obtain ⟨hs, hd⟩ := padDot_pads pad x.2 x.1.pads a h
    obtain ⟨h1, h2⟩ := finish_fold pad weighted
      (x.1.pads.foldl (fun covector (y : ℕ × EF) => covector.modify y.1 (· + x.2 * y.2)) a)
      (target - x.2 * x.1.constant) (fun i hi => h i (by rwa [hs] at hi))
    rw [List.foldl_cons, List.foldl_cons, h1, h2, hs, hd]
    refine ⟨rfl, ?_⟩
    rw [List.map_cons, List.sum_cons, padEval]
    ring

theorem sum_zip_powers (g : Affine → EF) : ∀ (relations : List Affine) (pows : List EF),
    ((List.zip relations pows).map fun x => x.2 * g x.1).sum
      = Verifier.dotProduct pows (relations.map g)
  | [], pows => by simp [Air.dotProduct_nil_right]
  | r :: relations, [] => by simp [Air.dotProduct_nil_left]
  | r :: relations, p :: pows => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zip_powers g relations pows,
      List.map_cons, Air.dotProduct_cons]

theorem evalUnivariate_replicate_zero (x : EF) : ∀ n : ℕ,
    evalUnivariate (List.replicate n 0) x = 0
  | 0 => rfl
  | n + 1 => by
    have := evalUnivariate_replicate_zero x n
    simp only [evalUnivariate] at this ⊢
    rw [List.replicate_succ, List.foldr_cons, this]
    ring

/-- **If the claim `finish` leaves is true, every check holds**: each form that must vanish does,
on pads the forms were written before `eta` was drawn, `eta` not being bad. The pads are those the
ledger counts: `pad` is zero past them, as `finish` drops a coefficient the covector has no entry
for. -/
theorem finish_sound (pad : ℕ → EF) (l : Ledger) (hpad : ∀ i, l.next ≤ i → pad i = 0)
    (eta : EF) (hclaim : padDot pad (finishOut l eta).1 = (finishOut l eta).2)
    (heta : eta ∉ coeffsBad (l.relations.map (padEval pad))
      (List.replicate l.relations.length 0)) :
    ∀ r ∈ l.relations, padEval pad r = 0 := by
  obtain ⟨_, hfold⟩ := finish_fold pad (List.zip l.relations (powers eta l.relations.length))
    (Array.replicate l.next 0) 0 (by simpa using hpad)
  have hzero : padDot pad (Array.replicate l.next 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [Array.getElem?_replicate]
      split <;> simp
  have hsum : evalUnivariate (l.relations.map (padEval pad)) eta = 0 := by
    rw [← dotProduct_powers eta _ l.relations.length (by simp), ← sum_zip_powers]
    have := hfold
    simp only [finishOut] at hclaim
    rw [hclaim, hzero] at this
    simpa using this.symm
  by_contra hne
  refine evalUnivariate_ne (by simp) (fun heq => hne fun r hr => ?_) heta
    (hsum.trans (evalUnivariate_replicate_zero eta _).symm)
  have hmem : padEval pad r ∈ List.replicate l.relations.length (0 : EF) :=
    heq ▸ List.mem_map_of_mem hr
  exact (List.mem_replicate.mp hmem).2

/-! ## A check opened on a line

Hidden values `v` are opened as `w = v + t m`, `m` pads, and the check `S = f(v)` is made as
`S = Q(t)` for a polynomial `Q` with `Q(0) = f(v)`, written before `t` is drawn. -/

open Classical in
/-- The bad values of the line's challenge: where `Q` takes the value `S` it does not take at
zero. -/
noncomputable def lineBad (Q : EF → EF) (S : EF) : Finset EF :=
  if S = Q 0 then ∅ else univ.filter fun t => S = Q t

theorem line_sound {Q : EF → EF} {S t : EF} (ht : t ∉ lineBad Q S) (h : S = Q t) : S = Q 0 := by
  by_contra hne
  apply ht
  simp only [lineBad, hne, ↓reduceIte, mem_filter, mem_univ, true_and]
  exact h

/-- **At most `d` bad values**, `Q` a polynomial of degree at most `d`. -/
theorem card_lineBad_le {Q : EF → EF} (S : EF) {d : ℕ}
    (hQ : ∃ p : EF[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = Q t) : (lineBad Q S).card ≤ d := by
  obtain ⟨p, hp, hpe⟩ := hQ
  unfold lineBad
  split
  · simp
  · next hne =>
    have hpoly : p - C S ≠ 0 := fun h0 => hne (by
      have := congrArg (eval 0) h0
      simp only [eval_sub, eval_C, eval_zero, hpe] at this
      exact (sub_eq_zero.mp this).symm)
    calc _ ≤ (p - C S).roots.toFinset.card := Finset.card_le_card fun t ht => by
            rw [Multiset.mem_toFinset, mem_roots hpoly, IsRoot, eval_sub, eval_C, hpe,
              ← (mem_filter.mp ht).2]
            exact sub_self _
      _ ≤ (p - C S).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - C S).natDegree := card_roots' _
      _ ≤ d := (natDegree_sub_le _ _).trans (max_le hp (by simp))

/-- What `line` returns: the forms of the values, and of the check's image. -/
def lineForms (direction coefficients degree : ℕ) (f : List EF → EF) (sent : List EF) (t : EF)
    (w : List EF) : List Affine × Affine :=
  (w.zipIdx.map fun (x : EF × ℕ) => (⟨x.1, [(direction + x.2, 0 - t)]⟩ : Affine),
    ⟨f w - Verifier.dotProduct sent ((powers t (degree + 1)).drop 1),
      ((powers t (degree + 1)).drop 1).zipIdx.map fun (x : EF × ℕ) => (coefficients + x.2, x.1)⟩)

/-- The coefficients the prover hid: what was sent less the pads. -/
def lineHidden (pad : ℕ → EF) (coefficients : ℕ) (sent : List EF) : List EF :=
  sent.zipIdx.map fun x => x.1 - pad (coefficients + x.2)

/-- The values the forms stand for: `w - t m`. -/
theorem padEval_lineValues (pad : ℕ → EF) (direction coefficients degree : ℕ) (f : List EF → EF)
    (sent : List EF) (t : EF) (w : List EF) :
    (lineForms direction coefficients degree f sent t w).1.map (padEval pad)
      = w.zipIdx.map fun x => x.1 - t * pad (direction + x.2) := by
  rw [lineForms, List.map_map]
  exact List.map_congr_left fun x _ => by simp [padEval]; ring

theorem dotProduct_hidden (pad : ℕ → EF) (c : ℕ) : ∀ (sent tP : List EF) (k : ℕ),
    sent.length = tP.length →
    Verifier.dotProduct sent tP - ((tP.zipIdx k).map fun x => x.1 * pad (c + x.2)).sum
      = Verifier.dotProduct ((sent.zipIdx k).map fun x => x.1 - pad (c + x.2)) tP
  | [], [], _, _ => by simp [Air.dotProduct_nil_left]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | s :: sent, p :: tP, k, h => by
    have ih := dotProduct_hidden pad c sent tP (k + 1) (by simpa using h)
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Air.dotProduct_cons] at ih ⊢
    linear_combination ih

/-- The image the form stands for: `f(w)` less the hidden polynomial at `t`. -/
theorem padEval_lineImage (pad : ℕ → EF) (direction coefficients : ℕ) (f : List EF → EF)
    (sent : List EF) (t : EF) (w : List EF) :
    padEval pad (lineForms direction coefficients sent.length f sent t w).2
      = f w - Verifier.dotProduct (lineHidden pad coefficients sent)
          ((powers t (sent.length + 1)).drop 1) := by
  have h := dotProduct_hidden pad coefficients sent ((powers t (sent.length + 1)).drop 1) 0
    (by simp [powers])
  rw [lineHidden, ← h]
  simp only [lineForms, padEval, List.map_map]
  have : (List.map ((fun x : ℕ × EF => x.2 * pad x.1) ∘ fun x : EF × ℕ => (coefficients + x.2, x.1))
        ((powers t (sent.length + 1)).drop 1).zipIdx)
      = ((powers t (sent.length + 1)).drop 1).zipIdx.map fun x => x.1 * pad (coefficients + x.2) :=
    List.map_congr_left fun x _ => rfl
  rw [this]
  ring

/-! ## A masked sumcheck

The summand is `eps · F + mask`, the mask a sum of one polynomial of each coordinate, their
coefficients pads. -/

/-- The polynomial of coordinate `j`, at `r`. -/
def maskTerm (pad : ℕ → EF) (first degree j : ℕ) (r : EF) : EF :=
  ((powers r (degree + 1)).zipIdx.map fun (pc : EF × ℕ) =>
    pad (first + j * (degree + 1) + pc.2) * pc.1).sum

/-- The mask, at a point. -/
def maskFn (pad : ℕ → EF) (first degree : ℕ) (x : List EF) : EF :=
  (x.zipIdx.map fun (rj : EF × ℕ) => maskTerm pad first degree rj.2 rj.1).sum

theorem zipIdx_map_range {β : Type} (g : ℕ → EF) (h : EF × ℕ → β) (n : ℕ) :
    ((List.range n).map g).zipIdx.map h = (List.range n).map fun c => h (g c, c) := by
  apply List.ext_getElem <;> simp

theorem maskTerm_eq (pad : ℕ → EF) (first degree j : ℕ) (r : EF) :
    maskTerm pad first degree j r
      = ((List.range (degree + 1)).map fun c => pad (first + j * (degree + 1) + c) * r ^ c).sum := by
  rw [maskTerm, powers, zipIdx_map_range]
  simp only [EF_pow_eq]

/-- The form of the plain summand stands for the last value less the mask, over `eps`. -/
theorem padEval_unmask (pad : ℕ → EF) (first degree : ℕ) (eps : EF) (challenges : List EF)
    (value : EF) :
    padEval pad (unmask first degree eps challenges value)
      = eps⁻¹ * (value - maskFn pad first degree challenges) := by
  have inner : ∀ rj : EF × ℕ,
      (((powers rj.1 (degree + 1)).zipIdx.map fun (pc : EF × ℕ) =>
        (first + rj.2 * (degree + 1) + pc.2, 0 - eps⁻¹ * pc.1)).map
          fun x : ℕ × EF => x.2 * pad x.1).sum
        = -eps⁻¹ * maskTerm pad first degree rj.2 rj.1 := by
    intro rj
    rw [maskTerm, ← List.sum_map_mul_left, List.map_map]
    exact congrArg _ (List.map_congr_left fun pc _ => by simp; ring)
  simp only [unmask, padEval, EF_inv_eq, List.map_flatMap]
  rw [List.flatMap_def, List.sum_flatten, List.map_map]
  have : (List.map (List.sum ∘ fun x : EF × ℕ =>
        List.map (fun x : ℕ × EF => x.2 * pad x.1)
          (List.map (fun x_1 : EF × ℕ => (first + x.2 * (degree + 1) + x_1.2, 0 - eps⁻¹ * x_1.1))
            (powers x.1 (degree + 1)).zipIdx)) challenges.zipIdx)
      = challenges.zipIdx.map fun rj => -eps⁻¹ * maskTerm pad first degree rj.2 rj.1 :=
    List.map_congr_left fun rj _ => inner rj
  rw [this, List.sum_map_mul_left, maskFn]
  ring

/-- The sum over the cube of a constant and one polynomial of each coordinate. -/
theorem cubeSum_mask (pad : ℕ → EF) (first degree : ℕ) : ∀ (n k : ℕ) (A : EF),
    cubeSum (n + 1) (fun x => A + ((x.zipIdx k).map fun (rj : EF × ℕ) =>
        maskTerm pad first degree rj.2 rj.1).sum)
      = 2 ^ (n + 1) * A + 2 ^ n * ((List.range (n + 1)).map fun j =>
          maskTerm pad first degree (k + j) 0 + maskTerm pad first degree (k + j) 1).sum
  | 0, k, A => by
    simp [cubeSum]
    rw [show (2 : EF) = 1 + 1 by norm_num]
    ring
  | n + 1, k, A => by
    have h0 := cubeSum_mask pad first degree n (k + 1) (A + maskTerm pad first degree k 0)
    have h1 := cubeSum_mask pad first degree n (k + 1) (A + maskTerm pad first degree k 1)
    rw [cubeSum]
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ← add_assoc]
    rw [h0, h1, List.range_succ_eq_map (n := n + 1), List.map_cons, List.sum_cons, List.map_map]
    have : (List.map ((fun j => maskTerm pad first degree (k + j) 0
          + maskTerm pad first degree (k + j) 1) ∘ Nat.succ) (List.range (n + 1)))
        = (List.range (n + 1)).map fun j => maskTerm pad first degree (k + 1 + j) 0
          + maskTerm pad first degree (k + 1 + j) 1 :=
      List.map_congr_left fun j _ => by
        simp only [Function.comp, Nat.succ_eq_add_one, show k + (j + 1) = k + 1 + j by omega]
    rw [this, Nat.add_zero]
    ring_nf

/-- A sum over `n` blocks of `D`. -/
theorem sum_range_blocks (h : ℕ → EF) (D : ℕ) : ∀ n : ℕ,
    ((List.range (n * D)).map h).sum
      = ((List.range n).map fun j => ((List.range D).map fun c => h (j * D + c)).sum).sum
  | 0 => by simp
  | n + 1 => by
    rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, sum_range_blocks h D n,
      List.range_succ, List.map_append, List.sum_append, List.map_map]
    simp [Function.comp_def]

theorem ofBase_two : EF.ofBase 2 = 2 := by
  rw [show (2 : EF) = 1 + 1 by norm_num, show (2 : F) = 1 + 1 by norm_num, ← ofBaseHom_apply,
    map_add, map_one]

/-- **The form of the mask's sum is the mask's sum over the cube.** -/
theorem padEval_maskSum (pad : ℕ → EF) (first degree : ℕ) {n : ℕ} (hn : 0 < n) :
    padEval pad (maskSum first n degree) = cubeSum n (maskFn pad first degree) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcube := cubeSum_mask pad first degree m 0 0
  simp only [zero_add, mul_zero] at hcube
  have hfn : (fun x : List EF => ((x.zipIdx 0).map fun (rj : EF × ℕ) =>
      maskTerm pad first degree rj.2 rj.1).sum) = maskFn pad first degree := rfl
  rw [hfn] at hcube
  rw [hcube]
  simp only [maskSum, padEval, zero_add, List.map_map, Nat.add_sub_cancel, EF_pow_eq, ofBase_two]
  have hterm : (List.map ((fun x : ℕ × EF => x.2 * pad x.1) ∘ fun i =>
        (first + i, if i % (degree + 1) = 0 then (2 : EF) ^ m + 2 ^ m else 2 ^ m))
        (List.range ((m + 1) * (degree + 1))))
      = (List.range ((m + 1) * (degree + 1))).map fun i =>
          (if i % (degree + 1) = 0 then (2 : EF) ^ m + 2 ^ m else 2 ^ m) * pad (first + i) :=
    List.map_congr_left fun i _ => rfl
  rw [hterm, sum_range_blocks _ (degree + 1) (m + 1), ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun j _ => ?_)
  rw [maskTerm_eq, maskTerm_eq, ← List.sum_map_add, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun c hc => ?_)
  have hc' : c < degree + 1 := List.mem_range.mp hc
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc']
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · simp
    ring
  · simp [Nat.add_assoc, Nat.pos_iff_ne_zero.mp hpos]

/-- The mask is a polynomial of degree at most `degree` in each coordinate. -/
theorem degLE_maskFn (pad : ℕ → EF) (first degree : ℕ) : DegLE degree (maskFn pad first degree) := by
  intro pre suf
  have hsplit : ∀ c : EF, maskFn pad first degree (pre ++ c :: suf)
      = (maskFn pad first degree pre + ((suf.zipIdx (pre.length + 1)).map fun (rj : EF × ℕ) =>
          maskTerm pad first degree rj.2 rj.1).sum) + maskTerm pad first degree pre.length c := by
    intro c
    simp only [maskFn, List.zipIdx_append, List.zipIdx_cons, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, zero_add]
    ring
  refine ⟨C (maskFn pad first degree pre + ((suf.zipIdx (pre.length + 1)).map fun (rj : EF × ℕ) =>
      maskTerm pad first degree rj.2 rj.1).sum)
    + ((List.range (degree + 1)).map fun c =>
        C (pad (first + pre.length * (degree + 1) + c)) * X ^ c).sum, ?_, fun c => ?_⟩
  · refine natDegree_add_le_of_degree_le (by simp) ?_
    have : ∀ l : List ℕ, (∀ c ∈ l, c ≤ degree) → ((l.map fun c =>
        C (pad (first + pre.length * (degree + 1) + c)) * X ^ c).sum : EF[X]).natDegree ≤ degree := by
      intro l
      induction l with
      | nil => simp
      | cons c l ih =>
        intro h
        rw [List.map_cons, List.sum_cons]
        exact natDegree_add_le_of_degree_le
          ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le c).trans (h c (by simp))))
          (ih fun c' hc' => h c' (by simp [hc']))
    exact this _ fun c hc => Nat.lt_succ_iff.mp (List.mem_range.mp hc)
  · rw [hsplit c, maskTerm_eq, eval_add, eval_C, eval_listSum, List.map_map]
    congr 1
    exact congrArg _ (List.map_congr_left fun c' _ => by simp)

/-- **A masked sumcheck is sound.** `F` is the summand, of the challenges in the order drawn. If
the claim is not its sum, the check on the masked sum holds, the plain sumcheck's tests pass and
no challenge is bad, then the unmasked last value is not the summand at the challenges. -/
theorem zk_sumcheck_sound {d degree n first : ℕ} {F : List EF → EF} (hF : DegLE d F)
    (hdeg : degree ≤ d) (pad : ℕ → EF) {eps value claim last : EF}
    {rounds : List (List EF × EF)} (heps : eps ≠ 0)
    (hrel : eps * claim + cubeSum n (maskFn pad first degree) - value = 0)
    (hclaim : sumcheckClaim value rounds = some last) (hlen : rounds.length = n)
    (hav : SumcheckAvoids d
      (fun x => eps * F x.reverse + maskFn pad first degree x.reverse) [] rounds)
    (hne : claim ≠ cubeSum n F) :
    eps⁻¹ * (last - maskFn pad first degree (rounds.map (·.2))) ≠ F (rounds.map (·.2)) := by
  have hg : DegLE d fun x => eps * F x.reverse + maskFn pad first degree x.reverse :=
    ((DegLE.const_mul eps hF).add ((degLE_maskFn pad first degree).mono hdeg)).reverse
  have hvalue : value ≠ cubeSum rounds.length
      (fun y => eps * F (y ++ []).reverse + maskFn pad first degree (y ++ []).reverse) := by
    simp only [List.append_nil, hlen]
    rw [cubeSum_reverse n fun y => eps * F y + maskFn pad first degree y, cubeSum_add,
      cubeSum_mul_left]
    intro h
    apply hne
    have : eps * (claim - cubeSum n F) = 0 := by linear_combination hrel + h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left heps)
  have := sumcheck_sound hg rounds [] value last hvalue hclaim hav
  rw [List.append_nil, sumcheckPoint, List.reverse_reverse] at this
  intro h
  apply this
  field_simp at h
  linear_combination h

end LeanVM
