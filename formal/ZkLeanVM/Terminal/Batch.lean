module

public import ZkLeanVM.Whir.Round
public import ZkLeanVM.Whir.Ark
public import ZkLeanVM.Terminal.Whir

@[expose] public section

/-!
# The first batch of the terminal opening, without the transcript

The terminal opening (`verifyWhirMany`) opens several committed polynomials with one WHIR, on
their combination with the powers of a challenge `λ` (`comb`). Each polynomial's group of
statements is combined with the powers of `γ`; the proof gives what each combination sums to on
the other polynomials; then the out-of-domain answers and, for each group, the sums combined
with the powers of `λ` are combined with the powers of `θ`, into the one claim the WHIR starts
from. Here, as statements about sets of bad challenges, the transcript apart:

* `gamma_step`: a polynomial that fails a statement of its group fails the group's combination,
  outside as many values of `γ` as the group has values;
* `lambda_step`: a row of sums one of which is wrong is wrong on the combination of the
  polynomials, outside fewer values of `λ` than there are polynomials;
* `theta_step`: a polynomial for which a group's row is wrong fails the claim, outside as many
  values of `θ` as there are out-of-domain answers and groups.

`batchClaim` and `batchCoefficients` are the claim and the weights' coefficients as the verifier
computes them, and `batch_theta` is the last step of them: a polynomial for which a group's row
is wrong fails the claim the verifier computes, against the weights it computes.

The trees themselves are combined leaf by leaf. `batch_johnson`, from ArkLib's exact agreement
on curves and its transfer to interleaved codes: outside `2ℓ` times the Johnson count of values
of `λ`, every polynomial close to the `ℓ + 1` trees' combined leaves is the combination of
polynomials each close to its tree.
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier ZkLeanVM.Air ZkLeanVM.Whir

/-! ## What a polynomial gives a combination of statements -/

/-- The sum over the cube of the statements' weights, combined with `co`, times the polynomial. -/
noncomputable def inner (nv : ℕ) (co : List EF) (stm : List SparseStatement) (P : List EF) : EF :=
  cubeSum nv fun y => roundWeights y co stm * evalMultilinearByEvals P y

theorem inner_eq (nv : ℕ) (co : List EF) (stm : List SparseStatement) (P : List EF) :
    inner nv co stm P = dotProduct co (lhsVals nv P stm) := by
  rw [inner, dotProduct_comm, lhsVals, ← cubeSum_dotProduct]
  exact cubeSum_congr fun y _ _ => by rw [roundWeights_eq_fns]

theorem inner_zipWith (nv : ℕ) (co : List EF) (stm : List SparseStatement) (lam : EF)
    {P Q : List EF} (h : P.length = Q.length) :
    inner nv co stm (List.zipWith (fun a b => a + lam * b) P Q)
      = inner nv co stm P + lam * inner nv co stm Q := by
  have e : List.zipWith (fun a b => a + lam * b) P Q
      = List.zipWith (fun a b => 1 * a + lam * b) P Q := by simp only [one_mul]
  rw [inner, inner, inner, ← cubeSum_mul_left, ← cubeSum_add]
  refine cubeSum_congr fun y _ _ => ?_
  rw [e, evalML_zipWith 1 lam y P Q h]
  ring

/-! ## The combination of the polynomials -/

/-- **The polynomials combined with the powers of `lam`**: `P₀ + λ P₁ + λ² P₂ + …`. -/
def comb (lam : EF) : List (List EF) → List EF
  | [] => []
  | [P] => P
  | P :: Q :: Ps => List.zipWith (fun a b => a + lam * b) P (comb lam (Q :: Ps))

theorem length_comb (lam : EF) {L : ℕ} : ∀ {Ps : List (List EF)}, Ps ≠ [] →
    (∀ P ∈ Ps, P.length = L) → (comb lam Ps).length = L
  | [], h, _ => absurd rfl h
  | [P], _, h => h P (List.mem_singleton.mpr rfl)
  | P :: Q :: Ps, _, h => by
    rw [comb, List.length_zipWith, h P List.mem_cons_self,
      length_comb lam (List.cons_ne_nil _ _) fun R hR => h R (List.mem_cons_of_mem _ hR),
      min_self]

theorem evalUnivariate_cons (a : EF) (l : List EF) (x : EF) :
    evalUnivariate (a :: l) x = evalUnivariate l x * x + a := rfl

/-- Anything linear in the table, of the combination: the combination of what it gives each
polynomial. -/
theorem comb_lin (lam : EF) {L : ℕ} (φ : List EF → EF)
    (hφ : ∀ A B : List EF, A.length = B.length →
      φ (List.zipWith (fun a b => a + lam * b) A B) = φ A + lam * φ B) :
    ∀ {Ps : List (List EF)}, Ps ≠ [] → (∀ P ∈ Ps, P.length = L) →
      φ (comb lam Ps) = evalUnivariate (Ps.map φ) lam
  | [], h, _ => absurd rfl h
  | [P], _, _ => by simp [comb, evalUnivariate]
  | P :: Q :: Ps, _, h => by
    have hrest : ∀ R ∈ Q :: Ps, R.length = L := fun R hR => h R (List.mem_cons_of_mem _ hR)
    rw [comb, hφ _ _ (by
        rw [h P List.mem_cons_self, length_comb lam (List.cons_ne_nil _ _) hrest]),
      comb_lin lam φ hφ (List.cons_ne_nil _ _) hrest]
    simp only [List.map_cons, evalUnivariate_cons]
    ring

/-- What the combination gives is the combination of what each polynomial gives. -/
theorem inner_comb (nv : ℕ) (co : List EF) (stm : List SparseStatement) (lam : EF) {L : ℕ}
    {Ps : List (List EF)} (hne : Ps ≠ []) (hL : ∀ P ∈ Ps, P.length = L) :
    inner nv co stm (comb lam Ps) = evalUnivariate (Ps.map (inner nv co stm)) lam :=
  comb_lin lam _ (fun _ _ h => inner_zipWith nv co stm lam h) hne hL

theorem evalUnivariate_ofFn (x : EF) : ∀ {n : ℕ} (f : Fin n → EF),
    evalUnivariate (List.ofFn f) x = ∑ t : Fin n, x ^ (t : ℕ) * f t
  | 0, _ => by simp [evalUnivariate]
  | n + 1, f => by
    rw [List.ofFn_succ, evalUnivariate_cons, evalUnivariate_ofFn x, Fin.sum_univ_succ,
      Finset.sum_mul, add_comm]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
    exact congrArg _ (Finset.sum_congr rfl fun t _ => by ring)

theorem ofFn_ne_nil {n : ℕ} (f : Fin (n + 1) → List EF) : List.ofFn f ≠ [] := fun h => by
  simpa using congrArg List.length h

theorem mem_ofFn_length {n W : ℕ} {f : Fin n → List EF} (h : ∀ t, (f t).length = W) :
    ∀ P ∈ List.ofFn f, P.length = W := fun P hP => by
  obtain ⟨t, rfl⟩ := (List.mem_ofFn' f P).mp hP
  exact h t

theorem getD_zipWith_add (lam : EF) {A B : List EF} (h : A.length = B.length) (i : ℕ) :
    (List.zipWith (fun a b => a + lam * b) A B).getD i 0 = A.getD i 0 + lam * B.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rcases Nat.lt_or_ge i A.length with hi | hi
  · simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
  · simp [List.getElem?_eq_none hi, List.getElem?_eq_none (h ▸ hi)]

theorem getD_comb_ofFn (lam : EF) (i : ℕ) {n W : ℕ} (L : Fin (n + 1) → List EF)
    (hL : ∀ t, (L t).length = W) :
    (comb lam (List.ofFn L)).getD i 0 = ∑ t : Fin (n + 1), lam ^ (t : ℕ) * (L t).getD i 0 := by
  rw [comb_lin lam (·.getD i 0) (fun _ _ h => getD_zipWith_add lam h i) (ofFn_ne_nil L)
    (mem_ofFn_length hL)]
  simp only [List.map_ofFn, evalUnivariate_ofFn, Function.comp_apply]

theorem evalML_comb_ofFn (lam : EF) (pt : List EF) {n W : ℕ} (L : Fin (n + 1) → List EF)
    (hL : ∀ t, (L t).length = W) :
    evalMultilinearByEvals (comb lam (List.ofFn L)) pt
      = ∑ t : Fin (n + 1), lam ^ (t : ℕ) * evalMultilinearByEvals (L t) pt := by
  rw [comb_lin lam (evalMultilinearByEvals · pt) (fun A B h => by
      have e : List.zipWith (fun a b => a + lam * b) A B
          = List.zipWith (fun a b => 1 * a + lam * b) A B := by simp only [one_mul]
      rw [e, evalML_zipWith 1 lam pt A B h, one_mul]) (ofFn_ne_nil L) (mem_ofFn_length hL)]
  simp only [List.map_ofFn, evalUnivariate_ofFn, Function.comp_apply]

theorem ext_getD {A B : List EF} (h : A.length = B.length)
    (hi : ∀ i < A.length, A.getD i 0 = B.getD i 0) : A = B := by
  apply List.ext_getElem h
  intro i h1 h2
  simpa [List.getD_eq_getElem?_getD, h1, h2] using hi i h1

/-! ## The three challenges -/

/-- **The group's challenge.** A polynomial that fails a statement of its group fails the
group's combination with the powers of `γ`, outside fewer values of `γ` than the group has
values. -/
theorem gamma_step {nv : ℕ} {stm : List SparseStatement} {P : List EF}
    (hn : ∀ st ∈ stm, st.totalNumVariables = nv) (hfail : ¬ ∀ st ∈ stm, st.HoldsW P) :
    ∃ S : Finset EF, S.card ≤ (rhsVals stm).length - 1 ∧ ∀ gamma ∉ S,
      dotProduct (rhsVals stm) (powers gamma (rhsVals stm).length)
        ≠ inner nv (powers gamma (rhsVals stm).length) stm P := by
  have hlen := length_lhsVals nv P stm
  have hne : rhsVals stm ≠ lhsVals nv P stm := fun e => hfail (holdsW_of_vals_eq hn e.symm)
  refine ⟨coeffsBad (rhsVals stm) (lhsVals nv P stm),
    card_coeffsBad_le (by omega) (by omega), fun gamma hg => ?_⟩
  rw [inner_eq, dotProduct_comm, dotProduct_powers _ _ _ le_rfl, dotProduct_powers _ _ _ hlen.le]
  exact evalUnivariate_ne hlen.symm hne hg

/-- **The polynomials' challenge.** If a row of claimed sums is not what the polynomials give a
combination of statements, then its combination with the powers of `λ` is not what the
polynomials' combination gives, outside fewer values of `λ` than there are polynomials. -/
theorem lambda_step {nv : ℕ} {co : List EF} {stm : List SparseStatement} {Ps : List (List EF)}
    {L : ℕ} (hne : Ps ≠ []) (hL : ∀ P ∈ Ps, P.length = L) {row : List EF}
    (hlen : row.length = Ps.length) (hrow : row ≠ Ps.map (inner nv co stm)) :
    ∃ S : Finset EF, S.card ≤ Ps.length - 1 ∧ ∀ lam ∉ S,
      evalUnivariate row lam ≠ inner nv co stm (comb lam Ps) := by
  refine ⟨coeffsBad row (Ps.map (inner nv co stm)),
    card_coeffsBad_le (by omega) (by rw [List.length_map]; omega), fun lam hl => ?_⟩
  rw [inner_comb nv co stm lam hne hL]
  exact evalUnivariate_ne (by rw [hlen, List.length_map]) hrow hl

/-- **The claim's challenge.** Two different lists of values have different combinations with the
powers of `θ`, outside fewer values of `θ` than the lists have values. -/
theorem theta_step {A B : List EF} (hlen : A.length = B.length) (hne : A ≠ B) :
    ∃ S : Finset EF, S.card ≤ A.length - 1 ∧ ∀ theta ∉ S,
      evalUnivariate A theta ≠ evalUnivariate B theta :=
  ⟨coeffsBad A B, card_coeffsBad_le (by omega) (by omega), fun _ h => evalUnivariate_ne hlen hne h⟩

/-! ## The trees combined -/

/-- **The combination of several trees, from ArkLib's exact agreement on curves.** The verifier
opens the trees' leaves and combines them with the powers of `lam`: outside `e` values of `lam`,
every polynomial close to the combined leaves is the combination of polynomials each close to
its tree. -/
theorem batch_of_power {N m : ℕ} {xs : ℕ → EF} (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j)
    (hN : 2 ^ m ≤ N) {a e ℓ : ℕ} (dom : Fin N ↪ EF) (hdom : ∀ j, dom j = xs j) (hk : 2 ^ m ≤ a)
    (hline : ∀ w : Fin (ℓ + 1) → Fin N → EF,
      ReedSolomon.UniformExactPowerAgreement dom w (2 ^ m) a e)
    (s : ℕ) (us : Fin (ℓ + 1) → ℕ → List EF) (hu : ∀ t, ∀ j < N, (us t j).length = 2 ^ s) :
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ lam ∉ bad, ∀ Q,
      Close N m s xs a (fun j => comb lam (List.ofFn fun t => us t j)) Q →
      ∃ Ps : Fin (ℓ + 1) → List EF, (∀ t, Close N m s xs a (us t) (Ps t)) ∧
        comb lam (List.ofFn Ps) = Q := by
  classical
  obtain ⟨bad, hbad, h⟩ := Code.uniformExactAgreement_moduleInterleavedCode
    (CoreDefinitions.univariatePowersGenerator EF ℓ) (ReedSolomon.code dom (2 ^ m)) a (Or.inl le_rfl)
    (ReedSolomon.determinedByAgreement_code dom hk)
    (fun V => (ReedSolomon.uniformExactPowerAgreement_iff_uniformExactAgreement dom V).mp
      (hline V))
    (fun t (j : Fin N) (b : Fin (2 ^ s)) => (us t j).getD b 0)
  refine ⟨bad, hbad, fun lam hl Q hQ => ?_⟩
  have hmem : ∀ T : List EF, T.length = 2 ^ m →
      (fun j : Fin N => evalMultilinearByEvals T (expandFromUnivariate (xs j) m))
        ∈ ReedSolomon.code dom (2 ^ m) := fun T hT =>
    ReedSolomon.mem_code_iff_eval.mpr
      ⟨uni m T, degree_uni_lt m T, fun j => by rw [hdom, eval_uni m T _ hT]⟩
  have hagree : ∀ j ∈ AgrF N m s xs (fun j => comb lam (List.ofFn fun t => us t j)) Q,
      (fun b : Fin (2 ^ s) =>
        evalMultilinearByEvals (blockAt Q m b) (expandFromUnivariate (xs j) m))
      = ∑ t, CoreDefinitions.univariatePowersGenerator EF ℓ lam t •
          (fun b : Fin (2 ^ s) => (us t j).getD b 0) := fun j hj => by
    rw [mem_AgrF] at hj
    funext b
    have e := congrArg (fun l => l.getD b 0) hj
    simp only [getD_encLeaf m _ _ b.2] at e
    rw [← e, getD_comb_ofFn lam _ _ fun t => hu t j j.2]
    simp [CoreDefinitions.univariatePowersGenerator, Finset.sum_apply]
  obtain ⟨c', hc', hsum, hiff⟩ := h lam hl
    (fun (j : Fin N) (b : Fin (2 ^ s)) =>
      evalMultilinearByEvals (blockAt Q m b) (expandFromUnivariate (xs j) m))
    (fun b => hmem _ (length_blockAt _ _ _))
    (AgrF N m s xs (fun j => comb lam (List.ofFn fun t => us t j)) Q)
    (by rw [card_AgrF]; exact hQ.2) hagree
  choose p hpd hpe using fun t b => ReedSolomon.mem_code_iff_eval.mp (hc' t b)
  have hpos : 0 < 2 ^ s := by positivity
  let fin : ℕ → Fin (2 ^ s) := fun k => ⟨k % 2 ^ s, Nat.mod_lt _ hpos⟩
  have hfin : ∀ b : Fin (2 ^ s), fin b = b := fun b => Fin.ext (Nat.mod_eq_of_lt b.2)
  let Ps : Fin (ℓ + 1) → List EF := fun t => ofBlocks m (2 ^ s) fun b => unInv m (p t (fin b))
  have hPl : ∀ t, (Ps t).length = 2 ^ (s + m) := fun t => by
    rw [length_ofBlocks, ← pow_add]
  have hblk : ∀ t (b : Fin (2 ^ s)), blockAt (Ps t) m b = unInv m (p t b) := fun t b =>
    (blockAt_ofBlocks b.2 (length_unInv _ _)).trans (by
      show unInv m (p t (fin b)) = _
      rw [hfin])
  have hrow : ∀ t (j : Fin N) (b : Fin (2 ^ s)),
      evalMultilinearByEvals (blockAt (Ps t) m b) (expandFromUnivariate (xs j) m) = c' t j b :=
    fun t j b => by
      rw [hblk, evalML_unInv (hpd t b), ← hdom, hpe]
      rfl
  refine ⟨Ps, fun t => ⟨hPl t, ?_⟩, ?_⟩
  · -- each tree holds its polynomial's leaves where the combined leaves hold the combination's
    rw [← card_AgrF]
    refine le_trans (by rw [card_AgrF]; exact hQ.2) (Finset.card_le_card fun j hj => ?_)
    have hall := (hiff j).mp (hagree j hj) t
    rw [mem_AgrF]
    apply ext_getD (by rw [hu t j j.2, length_encLeaf])
    intro i hi
    rw [hu t j j.2] at hi
    rw [getD_encLeaf m _ _ hi]
    exact ((hrow t j ⟨i, hi⟩).trans (congrFun hall ⟨i, hi⟩)).symm
  · -- the combination is the polynomial close to the combined leaves
    have hcl : ∀ b, (comb lam (List.ofFn fun t => blockAt (Ps t) m b)).length = 2 ^ m :=
      fun b => length_comb lam (ofFn_ne_nil _) (mem_ofFn_length fun t => length_blockAt _ _ _)
    refine eq_of_blockAt (m := m) (B := 2 ^ s)
      (by rw [length_comb lam (ofFn_ne_nil _) (mem_ofFn_length hPl), pow_add])
      (by rw [hQ.1, pow_add]) fun b hb => ?_
    have hbl : blockAt (comb lam (List.ofFn Ps)) m b
        = comb lam (List.ofFn fun t => blockAt (Ps t) m b) := by
      apply ext_getD (by rw [length_blockAt, hcl])
      intro i hi
      rw [length_blockAt] at hi
      rw [getD_blockAt _ _ hi, getD_comb_ofFn lam _ Ps hPl,
        getD_comb_ofFn lam _ _ fun t => length_blockAt _ _ _]
      exact Finset.sum_congr rfl fun t _ => by rw [getD_blockAt _ _ hi]
    rw [hbl]
    by_contra hne
    have hcard := card_points_le hinj (hcl b) (length_blockAt Q m b) hne Finset.univ
      fun j _ => by
        have h1 := congrFun (congrFun hsum j) ⟨b, hb⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, CoreDefinitions.univariatePowersGenerator]
          at h1
        rw [evalML_comb_ofFn lam _ _ fun t => length_blockAt _ _ _, h1]
        exact Finset.sum_congr rfl fun t _ => by rw [← hrow t j ⟨b, hb⟩]
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have : 0 < 2 ^ m := by positivity
    omega

open ReedSolomon.HiddenDerivative in
/-- **The combination of several trees, up to the Johnson radius**: at `N` distinct points, for
`ℓ + 1` trees of polynomials of `m ≥ 1` variables once folded and an agreement of at least
`(√((2^m - 1)/N) + η) N`, with `2ℓ` times the Johnson count of exceptions. -/
theorem batch_johnson {N m a e ℓ : ℕ} {xs : ℕ → EF} {η : ℝ}
    (hinj : ∀ i < N, ∀ j < N, xs i = xs j → i = j) (hm : 1 ≤ m) (hN : 2 ^ m + 1 ≤ N)
    (hη : 0 < η) (ha : johnsonAgreement N (2 ^ m - 1) η * N ≤ a) (ha' : 2 ^ m ≤ a)
    (he : 2 * ℓ * johnsonExceptionCount N (2 ^ m - 1) a η ≤ e)
    (s : ℕ) (us : Fin (ℓ + 1) → ℕ → List EF) (hu : ∀ t, ∀ j < N, (us t j).length = 2 ^ s) :
    ∃ bad : Finset EF, bad.card ≤ e ∧ ∀ lam ∉ bad, ∀ Q,
      Close N m s xs a (fun j => comb lam (List.ofFn fun t => us t j)) Q →
      ∃ Ps : Fin (ℓ + 1) → List EF, (∀ t, Close N m s xs a (us t) (Ps t)) ∧
        comb lam (List.ofFn Ps) = Q := by
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  let dom : Fin N ↪ EF := ⟨fun j => xs j, fun i j h => Fin.ext (hinj i i.2 j j.2 h)⟩
  have hline : ∀ w : Fin (ℓ + 1) → Fin N → EF,
      ReedSolomon.UniformExactPowerAgreement dom w (2 ^ m - 1 + 1) a e := fun w => by
    obtain ⟨ex, hc, hg⟩ := ProximityGap.exists_johnson_curve_exactPowerAgreement_of_fintype
      (ℓ := ℓ) dom w (D := 2 ^ m - 1) (by omega) (by simpa using (show 2 ^ m - 1 ≤ N - 2 by omega))
      hη (by simpa using ha)
    exact ⟨ex, by exact_mod_cast (show (ex.card : ℝ) ≤ e from le_trans (by simpa using hc) he),
      hg⟩
  rw [Nat.sub_add_cancel (by omega)] at hline
  exact batch_of_power hinj (by omega) dom (fun _ => rfl) ha' hline s us hu

/-! ## The claim and the weights, as the verifier computes them -/

/-- The sums the first batch uses: a group's own claimed values on its polynomial, the proof's
values on the others. -/
def crossAt (n : ℕ) (values coefficients : List (List EF)) (crossValues : List EF) (i j : ℕ) : EF :=
  if i = j then dotProduct (values.getD i []) (coefficients.getD i [])
  else crossValues.getD (i * (n - 1) + (if j < i then j else j - 1)) 0

/-- The coefficients of the first batch's statements: the powers of `theta` for the out-of-domain
answers, then each group's coefficients times the group's power. -/
def batchCoefficients (nOod n : ℕ) (coefficients : List (List EF)) (theta : EF) : List EF :=
  (powers theta (nOod + n)).take nOod ++ (List.range n).flatMap fun i =>
    (coefficients.getD i []).map ((powers theta (nOod + n)).getD (nOod + i) 0 * ·)

/-- The claim the opening starts from. -/
def batchClaim (nOod n : ℕ) (oodAnswers : List EF) (cross : ℕ → ℕ → EF) (lam theta : EF) : EF :=
  dotProduct oodAnswers ((powers theta (nOod + n)).take nOod) + sum ((List.range n).map fun i =>
    (powers theta (nOod + n)).getD (nOod + i) 0
      * sum ((List.range n).map fun j => (powers lam n).getD j 0 * cross i j))

theorem getD_map_range (n : ℕ) (f : ℕ → EF) {i : ℕ} (h : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_drop (a : List EF) (o i : ℕ) : (a.drop o).getD i 0 = a.getD (o + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

/-- The dot product with a list of `n` values given by index. -/
theorem dotProduct_map_range (a : List EF) (n : ℕ) (f : ℕ → EF) :
    dotProduct a ((List.range n).map f) = ((List.range n).map fun i => a.getD i 0 * f i).sum := by
  rw [dotProduct_eq_sum_range _ _ n (by simp)]
  exact congrArg List.sum (List.map_congr_left fun i hi => by
    rw [getD_map_range n f (List.mem_range.mp hi)])

theorem sum_range_powers (x : EF) (n : ℕ) (f : ℕ → EF) :
    sum ((List.range n).map fun j => (powers x n).getD j 0 * f j)
      = evalUnivariate ((List.range n).map f) x := by
  rw [← dotProduct_powers x _ n (by simp), dotProduct_map_range, sum_eq]

/-- **The claim** is the out-of-domain answers and the groups' rows, each combined with the powers
of `lam`, combined with the powers of `theta`. -/
theorem batchClaim_eq {nOod n : ℕ} {oodAnswers : List EF} (h : oodAnswers.length = nOod)
    (cross : ℕ → ℕ → EF) (lam theta : EF) :
    batchClaim nOod n oodAnswers cross lam theta
      = evalUnivariate (oodAnswers ++ (List.range n).map fun i =>
          evalUnivariate ((List.range n).map (cross i)) lam) theta := by
  rw [← dotProduct_powers theta _ (nOod + n) (by simp [h]), dotProduct_append, h, batchClaim,
    dotProduct_comm oodAnswers, dotProduct_map_range, sum_eq]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun i _ => ?_))
  rw [sum_range_powers, getD_drop]

theorem dotProduct_map_mul (k : EF) : ∀ a b : List EF,
    dotProduct (a.map (k * ·)) b = k * dotProduct a b
  | [], b => by simp [dotProduct_nil_left]
  | _ :: _, [] => by simp [dotProduct_nil_right]
  | x :: a, y :: b => by
    rw [List.map_cons, dotProduct_cons, dotProduct_cons, dotProduct_map_mul k a b]
    ring

/-- The dot product of lists made of blocks of the same lengths: the sum of the blocks'. -/
theorem dotProduct_flatMap (A B : ℕ → List EF) : ∀ l : List ℕ,
    (∀ i ∈ l, (A i).length = (B i).length) →
    dotProduct (l.flatMap A) (l.flatMap B) = (l.map fun i => dotProduct (A i) (B i)).sum
  | [], _ => by simp [dotProduct_nil_left]
  | i :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, dotProduct_append, ← h i List.mem_cons_self,
      List.take_left' rfl, List.drop_left' rfl,
      dotProduct_flatMap A B l fun j hj => h j (List.mem_cons_of_mem _ hj), List.map_cons,
      List.sum_cons]

theorem lhsVals_append (nv : ℕ) (P : List EF) (a b : List SparseStatement) :
    lhsVals nv P (a ++ b) = lhsVals nv P a ++ lhsVals nv P b := by
  simp [lhsVals, weightFns]

theorem lhsVals_flatten (nv : ℕ) (P : List EF) : ∀ groups : List (List SparseStatement),
    lhsVals nv P groups.flatten
      = (List.range groups.length).flatMap fun i => lhsVals nv P (groups.getD i [])
  | [] => by simp [lhsVals, weightFns]
  | g :: groups => by
    rw [List.flatten_cons, lhsVals_append, lhsVals_flatten nv P groups, List.length_cons,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rfl

/-- **The weights**: what a polynomial gives the first batch's statements with the verifier's
coefficients is what it gives the out-of-domain statements and each group's combination,
combined with the powers of `theta`. -/
theorem batch_inner {nv nOod : ℕ} (groups : List (List SparseStatement))
    {oods : List SparseStatement} (g : List EF) (gamma theta : EF)
    (hood : (rhsVals oods).length = nOod) :
    inner nv (batchCoefficients nOod groups.length
        ((groups.map rhsVals).map fun vs => powers gamma vs.length) theta)
        (oods ++ groups.flatten) g
      = evalUnivariate (lhsVals nv g oods ++ (List.range groups.length).map fun i =>
          inner nv (powers gamma (rhsVals (groups.getD i [])).length) (groups.getD i []) g)
          theta := by
  have hl : (lhsVals nv g oods).length = nOod := (length_lhsVals nv g oods).trans hood
  have hco : ∀ i < groups.length,
      (((groups.map rhsVals).map fun vs => powers gamma vs.length).getD i [])
        = powers gamma (rhsVals (groups.getD i [])).length := fun i hi => by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [inner_eq, lhsVals_append, ← dotProduct_powers theta _ (nOod + groups.length) (by simp [hl]),
    dotProduct_append, dotProduct_append, hl, batchCoefficients,
    List.take_left' (by simp [powers]), List.drop_left' (by simp [powers]), lhsVals_flatten,
    dotProduct_map_range,
    dotProduct_flatMap _ _ _ fun i hi => by
      rw [List.length_map, hco i (List.mem_range.mp hi), length_lhsVals]
      simp [powers]]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun i hi => ?_))
  rw [dotProduct_map_mul, hco i (List.mem_range.mp hi), getD_drop, inner_eq]

/-- **The first batch's claim, for a polynomial.** If one group's row, combined with the powers
of `lam`, is not what the polynomial gives that group's combination, then the claim is not what
the polynomial gives the batch's statements, outside fewer values of `theta` than there are
out-of-domain answers and groups. -/
theorem batch_theta {nv nOod : ℕ} (groups : List (List SparseStatement))
    {oods : List SparseStatement} {oodAnswers : List EF} (g : List EF) (gamma lam : EF)
    (cross : ℕ → ℕ → EF) (hood : (rhsVals oods).length = nOod)
    (hans : oodAnswers.length = nOod) {i : ℕ} (hi : i < groups.length)
    (hrow : evalUnivariate ((List.range groups.length).map (cross i)) lam
      ≠ inner nv (powers gamma (rhsVals (groups.getD i [])).length) (groups.getD i []) g) :
    ∃ S : Finset EF, S.card ≤ nOod + groups.length - 1 ∧ ∀ theta ∉ S,
      batchClaim nOod groups.length oodAnswers cross lam theta
        ≠ cubeSum nv fun y => roundWeights y (batchCoefficients nOod groups.length
            ((groups.map rhsVals).map fun vs => powers gamma vs.length) theta)
            (oods ++ groups.flatten) * evalMultilinearByEvals g y := by
  have hl : (lhsVals nv g oods).length = nOod := (length_lhsVals nv g oods).trans hood
  obtain ⟨S, hS, h⟩ := theta_step
    (A := oodAnswers ++ (List.range groups.length).map fun i =>
      evalUnivariate ((List.range groups.length).map (cross i)) lam)
    (B := lhsVals nv g oods ++ (List.range groups.length).map fun i =>
      inner nv (powers gamma (rhsVals (groups.getD i [])).length) (groups.getD i []) g)
    (by simp [hans, hl]) (fun e => hrow (by
      have e2 := (List.append_inj e (hans.trans hl.symm)).2
      have e3 := congrArg (fun l => l.getD i 0) e2
      simp only [getD_map_range _ _ hi] at e3
      exact e3))
  refine ⟨S, hS.trans (by simp [hans]), fun theta ht => ?_⟩
  rw [batchClaim_eq hans]
  exact fun e => h theta ht (e.trans (batch_inner groups g gamma theta hood))

end ZkLeanVM.Terminal
