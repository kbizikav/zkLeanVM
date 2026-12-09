module

public import ZkLeanVM.Sound
public import ZkLeanVM.Fs.Rounds

@[expose] public section

/-!
# No challenge yet is bad

The soundness theorems ask that no challenge of a whole transcript be bad (`SumcheckAvoids`,
`MleAvoids`, `BusAvoids`, `DrawAvoids`, `GkrTranscript.Avoids`). Round by round, the verifier
has only drawn some of them. Here, for each: what it is for the challenges drawn so far not to
be bad, which holds of none drawn, is kept by a challenge outside a set of few elements fixed
by what precedes it, and of all the challenges is the theorem's hypothesis.
-/

namespace ZkLeanVM.Fs

open ZkStatement ZkStatement.Verifier ZkLeanVM.Logup

/-- **Challenges bad for none of a list of candidates**: the union of their bad sets. -/
theorem exists_bad_all {ι : Type} (cs : List ι) (b : ℕ) (P : ι → EF → Prop)
    (h : ∀ i ∈ cs, ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, P i c) :
    ∃ S : Finset EF, S.card ≤ cs.length * b ∧ ∀ c ∉ S, ∀ i ∈ cs, P i c := by
  classical
  induction cs with
  | nil => exact ⟨∅, by simp, fun _ _ _ hi => absurd hi List.not_mem_nil⟩
  | cons a cs ih =>
    obtain ⟨S₁, h₁, hS₁⟩ := h a List.mem_cons_self
    obtain ⟨S₂, h₂, hS₂⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨S₁ ∪ S₂, (Finset.card_union_le _ _).trans (by
      rw [List.length_cons, Nat.succ_mul]
      omega), fun c hc i hi => ?_⟩
    rw [Finset.mem_union, not_or] at hc
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hS₁ c hc.1
    · exact hS₂ c hc.2 i hi

/-! ## Sumcheck -/

/-- No challenge of the rounds so far is bad, of a sumcheck of `n` rounds. -/
def SumcheckKept (d : ℕ) (g : List EF → EF) (n : ℕ) (pre : List (List EF × EF)) : Prop :=
  ∀ post, pre.length + post.length = n → SumcheckAvoids d g (sumcheckPoint pre) post →
    SumcheckAvoids d g [] (pre ++ post)

theorem sumcheckKept_nil (d : ℕ) (g : List EF → EF) (n : ℕ) : SumcheckKept d g n [] :=
  fun _ _ h => h

theorem sumcheckKept_snoc {d : ℕ} {g : List EF → EF} {n : ℕ} {pre : List (List EF × EF)}
    (h : SumcheckKept d g n pre) {coeffs : List EF} {c : EF}
    (hc : c ∉ sumcheckBad d g (n - pre.length - 1) (sumcheckPoint pre) coeffs) :
    SumcheckKept d g n (pre ++ [(coeffs, c)]) := by
  intro post hl hpost
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  have hpt : sumcheckPoint (pre ++ [(coeffs, c)]) = c :: sumcheckPoint pre := by
    simp [sumcheckPoint]
  rw [hpt] at hpost
  rw [List.append_assoc, List.singleton_append]
  refine h _ (by simp only [List.length_cons]; omega) ⟨?_, hpost⟩
  rw [show post.length = n - pre.length - 1 by omega]
  exact hc

theorem sumcheckKept_done {d : ℕ} {g : List EF → EF} {n : ℕ} {rounds : List (List EF × EF)}
    (h : SumcheckKept d g n rounds) (hl : rounds.length = n) : SumcheckAvoids d g [] rounds := by
  have := h [] (by simpa using hl) trivial
  rwa [List.append_nil] at this

/-! ## Two tables at a point -/

/-- The table after the coordinates `pre` are bound. -/
def bindAll (pre : List EF) (A : List EF) : List EF := pre.foldl (fun A p => bindFirst p A) A

theorem bindAll_snoc (pre : List EF) (c : EF) (A : List EF) :
    bindAll (pre ++ [c]) A = bindFirst c (bindAll pre A) := by
  simp [bindAll, List.foldl_append]

theorem length_bindAll : ∀ (pre : List EF) {A : List EF} {n : ℕ}, A.length = 2 ^ n →
    pre.length ≤ n → (bindAll pre A).length = 2 ^ (n - pre.length)
  | [], _, _, h, _ => h
  | p :: pre, A, n, h, hl => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hl; omega⟩
    have := length_bindAll pre (length_bindFirst p h) (by simp at hl; omega)
    simpa [bindAll] using this

/-- No coordinate drawn so far makes two different tables equal. -/
def MleKept (A B pre : List EF) : Prop :=
  bindAll pre A ≠ bindAll pre B
    ∧ ∀ post, MleAvoids (bindAll pre A) (bindAll pre B) post → MleAvoids A B (pre ++ post)

theorem mleKept_nil {A B : List EF} (h : A ≠ B) : MleKept A B [] := ⟨h, fun _ h => h⟩

theorem mleKept_snoc {A B pre : List EF} (h : MleKept A B pre) {c : EF}
    (hc : c ∉ bindFirstBad (bindAll pre A) (bindAll pre B)) : MleKept A B (pre ++ [c]) := by
  refine ⟨?_, fun post hpost => ?_⟩
  · rw [bindAll_snoc, bindAll_snoc]
    simpa [bindFirstBad] using hc
  · rw [bindAll_snoc, bindAll_snoc] at hpost
    rw [List.append_assoc, List.singleton_append]
    exact h.2 _ ⟨hc, hpost⟩

theorem mleKept_done {A B pre : List EF} (h : MleKept A B pre) : MleAvoids A B pre := by
  have := h.2 [] trivial
  rwa [List.append_nil] at this

theorem card_mleBad_le {A B pre : List EF} {n : ℕ} (hA : A.length = 2 ^ n)
    (hB : B.length = 2 ^ n) (hpre : pre.length < n) (h : MleKept A B pre) :
    (bindFirstBad (bindAll pre A) (bindAll pre B)).card ≤ 1 := by
  have hn : n - pre.length = (n - pre.length - 1) + 1 := by omega
  exact card_bindFirstBad_le (k := n - pre.length - 1)
    (by rw [length_bindAll pre hA hpre.le, ← hn]) (by rw [length_bindAll pre hB hpre.le, ← hn]) h.1

/-! ## The bus -/

section Bus

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- No coordinate of `beta` drawn so far is bad, `k` their number: the bus's numerator does not
vanish for some value of those to draw. -/
def BusKept (num : ι → EF) (tup : ι → List EF) (gamma : EF) (k : ℕ) (pre : List EF) : Prop :=
  (∃ suf : List EF, pre.length + suf.length = k ∧ busSum num tup gamma (pre ++ suf) ≠ 0)
    ∧ ∀ post, pre.length + post.length = k → BusAvoids num tup gamma pre post →
      BusAvoids num tup gamma [] (pre ++ post)

theorem busKept_nil {num : ι → EF} {tup : ι → List EF} {gamma : EF} {k : ℕ}
    (h : gamma ∉ busGammaBad num tup k) : BusKept num tup gamma k [] := by
  refine ⟨?_, fun _ _ h => h⟩
  simp only [busGammaBad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at h
  obtain ⟨beta, hl, hne⟩ := h
  exact ⟨beta, by simpa using hl, by simpa using hne⟩

theorem busKept_snoc {num : ι → EF} {tup : ι → List EF} {gamma : EF} {k : ℕ} {pre : List EF}
    (h : BusKept num tup gamma k pre) {c : EF}
    (hc : c ∉ busBetaBad num tup gamma pre (k - pre.length - 1)) (hlt : pre.length < k) :
    BusKept num tup gamma k (pre ++ [c]) := by
  refine ⟨?_, fun post hl hpost => ?_⟩
  · have hc' := hc
    simp only [busBetaBad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hc'
    obtain ⟨suf, hl, hne⟩ := hc'
    exact ⟨suf, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, by
      rwa [List.append_assoc, List.singleton_append]⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hl
    rw [List.append_assoc, List.singleton_append]
    refine h.2 _ (by simp only [List.length_cons]; omega) ⟨?_, hpost⟩
    rw [show post.length = k - pre.length - 1 by omega]
    exact hc

theorem busKept_done {num : ι → EF} {tup : ι → List EF} {gamma : EF} {k : ℕ} {beta : List EF}
    (h : BusKept num tup gamma k beta) (hl : beta.length = k) :
    BusAvoids num tup gamma [] beta := by
  have := h.2 [] (by simpa using hl) trivial
  rwa [List.append_nil] at this

theorem card_busBad_le {num : ι → EF} {tup : ι → List EF} {gamma : EF} {k : ℕ} {pre : List EF}
    (h : BusKept num tup gamma k pre) (hlt : pre.length < k) :
    (busBetaBad num tup gamma pre (k - pre.length - 1)).card ≤ Fintype.card ι - 1 := by
  obtain ⟨suf, hl, hne⟩ := h.1
  match suf, hl, hne with
  | [], hl, _ => simp at hl; omega
  | x :: suf, hl, hne =>
    have := card_busBetaBad_le hne
    rwa [show suf.length = k - pre.length - 1 by simp at hl; omega] at this

end Bus

/-! ## A function that does not vanish everywhere -/

theorem possible_congr {f : List EF → EF} {z z' : List EF} {drawn : List ℕ}
    (hl : z.length = z'.length) (h : ∀ i ∈ drawn, z[i]? = z'[i]?) :
    Possible f z drawn → Possible f z' drawn :=
  fun ⟨x, hx, hxz, hne⟩ => ⟨x, hx.trans hl, fun i hi => (hxz i hi).trans (h i hi), hne⟩

/-- No coordinate drawn so far is bad: `z₀` holds the coordinates `drawn`, `order` are those to
draw, `full` all of them in the order they are drawn in. -/
def DrawKept (f : List EF → EF) (full : List ℕ) (z₀ : List EF) (drawn order : List ℕ) : Prop :=
  ∀ z : List EF, z.length = z₀.length → (∀ i ∈ drawn, z[i]? = z₀[i]?) →
    DrawAvoids f z drawn order → DrawAvoids f z [] full

theorem drawKept_nil (f : List EF → EF) (full : List ℕ) (z₀ : List EF) :
    DrawKept f full z₀ [] full := fun _ _ _ h => h

theorem drawKept_cons {f : List EF → EF} {full : List ℕ} {z₀ : List EF} {drawn : List ℕ} {i : ℕ}
    {rest : List ℕ} (h : DrawKept f full z₀ drawn (i :: rest)) (hnot : i ∉ drawn) {c : EF}
    (hc : c ∉ drawBad f z₀ drawn i) : DrawKept f full (z₀.set i c) (i :: drawn) rest := by
  intro z hl hz hav
  have hl' : z.length = z₀.length := by simpa using hl
  have hz₀ : ∀ j ∈ drawn, z[j]? = z₀[j]? := fun j hj => by
    have hij : i ≠ j := fun h => hnot (h ▸ hj)
    rw [hz j (List.mem_cons_of_mem _ hj), List.getElem?_set_ne hij]
  refine h z hl' hz₀ ⟨fun hpos => ?_, hav⟩
  have hpos₀ : Possible f z₀ drawn := possible_congr hl' hz₀ hpos
  simp only [drawBad, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hc
  exact possible_congr hl.symm (fun j hj => (hz j hj).symm) (hc hpos₀)

theorem drawKept_done {f : List EF → EF} {full : List ℕ} {z₀ : List EF} {drawn : List ℕ}
    (h : DrawKept f full z₀ drawn []) : DrawAvoids f z₀ [] full :=
  h z₀ rfl (fun _ _ => rfl) trivial

/-! ## Sets of bad challenges -/

theorem exists_bad_and {P Q : EF → Prop} {b₁ b₂ : ℕ}
    (h₁ : ∃ S : Finset EF, S.card ≤ b₁ ∧ ∀ c ∉ S, P c)
    (h₂ : ∃ S : Finset EF, S.card ≤ b₂ ∧ ∀ c ∉ S, Q c) :
    ∃ S : Finset EF, S.card ≤ b₁ + b₂ ∧ ∀ c ∉ S, P c ∧ Q c := by
  classical
  obtain ⟨S₁, h₁, hP⟩ := h₁
  obtain ⟨S₂, h₂, hQ⟩ := h₂
  refine ⟨S₁ ∪ S₂, (Finset.card_union_le _ _).trans (by omega), fun c hc => ?_⟩
  rw [Finset.mem_union, not_or] at hc
  exact ⟨hP c hc.1, hQ c hc.2⟩

theorem exists_bad_imp {H : Prop} {P : EF → Prop} {b : ℕ}
    (h : H → ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, P c) :
    ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, H → P c := by
  by_cases hH : H
  · obtain ⟨S, hS, hP⟩ := h hH
    exact ⟨S, hS, fun c hc _ => hP c hc⟩
  · exact ⟨∅, Nat.zero_le _, fun _ _ h' => absurd h' hH⟩

theorem exists_bad_some {α : Type} (o : Option α) {P : α → EF → Prop} {b : ℕ}
    (h : ∀ a, o = some a → ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, P a c) :
    ∃ S : Finset EF, S.card ≤ b ∧ ∀ c ∉ S, ∀ a, o = some a → P a c := by
  cases o with
  | none => exact ⟨∅, Nat.zero_le _, fun _ _ a h => by cases h⟩
  | some a =>
    obtain ⟨S, hS, hP⟩ := h a rfl
    exact ⟨S, hS, fun c hc a' h' => by cases h'; exact hP c hc⟩

/-! ## LogUp's point, as the GKR's last layer draws it -/

/-- LogUp's point so far, in a last layer of `k` rounds: zeros where nothing is drawn yet. -/
def zOf (k : ℕ) (pre : List (List EF × EF)) : List EF :=
  List.replicate (k - pre.length) 0 ++ (sumcheckPoint pre ++ [0])

/-- The coordinates drawn after `j` rounds. -/
def drawnOf (k j : ℕ) : List ℕ := List.range' (k - j) j

/-- The coordinates to draw after `j` rounds, in order. -/
def orderOf (k j : ℕ) : List ℕ := (List.range (k - j)).reverse ++ [k]

theorem orderOf_zero (k : ℕ) : orderOf k 0 = drawOrder (k + 1) := rfl

theorem length_zOf {k : ℕ} {pre : List (List EF × EF)} (h : pre.length ≤ k) :
    (zOf k pre).length = k + 1 := by
  simp [zOf, sumcheckPoint]
  omega

theorem zOf_snoc {k : ℕ} {pre : List (List EF × EF)} (h : pre.length < k) (coeffs : List EF)
    (c : EF) : zOf k (pre ++ [(coeffs, c)]) = (zOf k pre).set (k - pre.length - 1) c := by
  obtain ⟨j, hj⟩ : ∃ j, k - pre.length = j + 1 := ⟨k - pre.length - 1, by omega⟩
  have hj' : k - (pre.length + 1) = j := by omega
  simp only [zOf, List.length_append, List.length_cons, List.length_nil, hj, hj',
    Nat.add_sub_cancel, List.replicate_succ', List.append_assoc]
  rw [List.set_append_right _ _ (by simp)]
  simp [sumcheckPoint]

theorem zOf_done {k : ℕ} {rounds : List (List EF × EF)} (h : rounds.length = k) (beta : EF) :
    (zOf k rounds).set k beta = sumcheckPoint rounds ++ [beta] := by
  have hl : (sumcheckPoint rounds).length = k := by simp [sumcheckPoint, h]
  simp only [zOf, h, Nat.sub_self, List.replicate_zero, List.nil_append]
  rw [List.set_append_right _ _ (by omega)]
  simp [hl]

theorem orderOf_succ {k j : ℕ} (h : j < k) : orderOf k j = (k - j - 1) :: orderOf k (j + 1) := by
  obtain ⟨i, hi⟩ : ∃ i, k - j = i + 1 := ⟨k - j - 1, by omega⟩
  have hi' : k - (j + 1) = i := by omega
  simp [orderOf, hi, hi', List.range_succ]

theorem drawnOf_succ {k j : ℕ} (h : j < k) : drawnOf k (j + 1) = (k - j - 1) :: drawnOf k j := by
  obtain ⟨i, hi⟩ : ∃ i, k - j = i + 1 := ⟨k - j - 1, by omega⟩
  have hi' : k - (j + 1) = i := by omega
  simp [drawnOf, hi, hi', List.range'_succ]

theorem not_mem_drawnOf {k j : ℕ} (h : j < k) : k - j - 1 ∉ drawnOf k j := by
  simp only [drawnOf, List.mem_range'_1]
  omega

theorem not_mem_drawnOf_last (k : ℕ) : k ∉ drawnOf k k := by
  simp [drawnOf, List.mem_range'_1]

theorem orderOf_last (k : ℕ) : orderOf k k = [k] := by simp [orderOf]

/-- A round of the last layer keeps what the coordinates drawn so far are. -/
theorem drawKept_round {f : List EF → EF} {full : List ℕ} {k : ℕ} {pre : List (List EF × EF)}
    (hlt : pre.length < k) (coeffs : List EF) {c : EF}
    (h : DrawKept f full (zOf k pre) (drawnOf k pre.length) (orderOf k pre.length))
    (hc : c ∉ drawBad f (zOf k pre) (drawnOf k pre.length) (k - pre.length - 1)) :
    DrawKept f full (zOf k (pre ++ [(coeffs, c)])) (drawnOf k (pre.length + 1))
      (orderOf k (pre.length + 1)) := by
  rw [orderOf_succ hlt] at h
  have := drawKept_cons h (not_mem_drawnOf hlt) hc
  rwa [← zOf_snoc hlt coeffs, ← drawnOf_succ hlt] at this

/-- The line's challenge is the last coordinate. -/
theorem drawKept_last {f : List EF → EF} {full : List ℕ} {k : ℕ} {rounds : List (List EF × EF)}
    {beta : EF} (hl : rounds.length = k)
    (h : DrawKept f full (zOf k rounds) (drawnOf k rounds.length) (orderOf k rounds.length))
    (hc : beta ∉ drawBad f (zOf k rounds) (drawnOf k rounds.length) k) :
    DrawAvoids f (sumcheckPoint rounds ++ [beta]) [] full := by
  subst hl
  rw [orderOf_last] at h
  have := drawKept_done (drawKept_cons h (not_mem_drawnOf_last _) hc)
  rwa [zOf_done rfl] at this

/-! ## The GKR -/

/-- What the GKR's checks have made of the claims so far. -/
def gkrState (τ : GkrTranscript) : Option (List EF × EF × EF) :=
  gkrClaims τ.point (evalMultilinearByEvals τ.nums τ.point)
    (evalMultilinearByEvals τ.dens τ.point) τ.layers

theorem gkrClaims_snoc_inv : ∀ (pre : List GkrLayer) (point : List EF) (cn cd : EF)
    (s' : List EF × EF × EF) (L : GkrLayer), gkrClaims point cn cd (pre ++ [L]) = some s' →
    ∃ s, gkrClaims point cn cd pre = some s ∧ gkrLayerClaims s.1 s.2.1 s.2.2 L = some s'
  | [], point, cn, cd, s', L, h => by
    simp only [List.nil_append, gkrClaims] at h
    split at h
    · simp at h
    · next p n d hL =>
      exact ⟨(point, cn, cd), rfl, hL.trans h⟩
  | L0 :: rest, point, cn, cd, s', L, h => by
    simp only [List.cons_append, gkrClaims] at h ⊢
    split at h
    · simp at h
    · next p n d hL0 => exact gkrClaims_snoc_inv rest p n d s' L h

theorem gkrLayerClaims_point {point : List EF} {cn cd : EF} {L : GkrLayer}
    {s' : List EF × EF × EF} (h : gkrLayerClaims point cn cd L = some s') :
    s'.1 = sumcheckPoint L.rounds ++ [L.beta] := by
  unfold gkrLayerClaims at h
  split at h
  case isFalse => simp at h
  next =>
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h
        rw [← h]
      · simp at h

theorem gkrState_of_verify {τ : GkrTranscript} {q : EF} {z : List EF} {cn cd : EF}
    (h : gkrVerify τ = some (q, z, cn, cd)) : gkrState τ = some (z, cn, cd) := by
  unfold gkrVerify at h
  split at h
  case isFalse => simp at h
  next =>
    split at h
    · simp at h
    · next p n d hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl, rfl⟩ := h
      exact hc

section GkrKept

variable (t : List EF × List EF) (fs : List (List EF → EF)) (m : ℕ)

/-- No coordinate of the first point drawn so far hides a wrong top layer, `t` the fractions'
tables and `m` the number of layers. -/
def TopKept (nums dens pre : List EF) : Prop :=
  nums.length = 32 ∧ dens.length = 32
    ∧ (nums ≠ (up^[m] t).1 → MleKept nums (up^[m] t).1 pre)
    ∧ (nums = (up^[m] t).1 → dens ≠ (up^[m] t).2 → MleKept dens (up^[m] t).2 pre)

/-- No challenge of the layers so far is bad. -/
def LayersKept (τ : GkrTranscript) : Prop :=
  ∀ rest, τ.layers.length + rest.length = m →
    (∀ p n d, gkrState τ = some (p, n, d) → GkrAvoids t p n d rest) →
    GkrAvoids t τ.point (evalMultilinearByEvals τ.nums τ.point)
      (evalMultilinearByEvals τ.dens τ.point) (τ.layers ++ rest)

/-- **No challenge of the GKR so far is bad**, between two layers: for the fractions `t`, and,
after the last layer, for each of the functions `fs` of the point it hands on. -/
def GkrKept (τ : GkrTranscript) : Prop :=
  τ.point.length = 5
    ∧ (τ.nums ≠ (up^[m] t).1 → MleAvoids τ.nums (up^[m] t).1 τ.point)
    ∧ (τ.nums = (up^[m] t).1 → τ.dens ≠ (up^[m] t).2 → MleAvoids τ.dens (up^[m] t).2 τ.point)
    ∧ LayersKept t m τ
    ∧ (τ.layers.length = m → ∀ s, gkrState τ = some s →
        ∀ f ∈ fs, DrawAvoids f s.1 [] (drawOrder (m + 5)))

/-- **No challenge of the GKR so far is bad**, within a layer: after its first challenge `alpha`
and the rounds `pre` of its sumcheck. -/
def LayerKept (τ : GkrTranscript) (alpha : EF) (pre : List (List EF × EF)) : Prop :=
  GkrKept t fs m τ ∧ ∀ s, gkrState τ = some s →
    alpha ∉ affineBad s.2.1 s.2.2
        (evalMultilinearByEvals (upNum (up^[m - τ.layers.length - 1] t).1
          (up^[m - τ.layers.length - 1] t).2) s.1)
        (evalMultilinearByEvals (upDen (up^[m - τ.layers.length - 1] t).2) s.1)
      ∧ SumcheckKept 3 (layerSummand (up^[m - τ.layers.length - 1] t).1
          (up^[m - τ.layers.length - 1] t).2 s.1 alpha) s.1.length pre
      ∧ (τ.layers.length + 1 = m → pre.length ≤ m + 4 → ∀ f ∈ fs,
          DrawKept f (drawOrder (m + 5)) (zOf (m + 4) pre) (drawnOf (m + 4) pre.length)
            (orderOf (m + 4) pre.length))

variable {t fs m}

theorem topKept_nil {nums dens : List EF} (hn : nums.length = 32) (hd : dens.length = 32) :
    TopKept t m nums dens [] :=
  ⟨hn, hd, mleKept_nil, fun _ h => mleKept_nil h⟩

theorem topKept_step (ht₁ : t.1.length = 2 ^ (5 + m)) (ht₂ : t.2.length = 2 ^ (5 + m))
    {nums dens pre : List EF} (hpre : pre.length < 5) (h : TopKept t m nums dens pre) :
    ∃ S : Finset EF, S.card ≤ 1 ∧ ∀ c ∉ S, TopKept t m nums dens (pre ++ [c]) := by
  obtain ⟨hT₁, hT₂⟩ := length_iterate_up m 5 ht₁ ht₂
  obtain ⟨hn, hd, h₁, h₂⟩ := h
  by_cases hne : nums ≠ (up^[m] t).1
  · exact ⟨_, card_mleBad_le (n := 5) (by rw [hn]; rfl) hT₁ hpre (h₁ hne), fun c hc =>
      ⟨hn, hd, fun _ => mleKept_snoc (h₁ hne) hc, fun heq => absurd heq hne⟩⟩
  · have heq := not_not.mp hne
    by_cases hde : dens ≠ (up^[m] t).2
    · exact ⟨_, card_mleBad_le (n := 5) (by rw [hd]; rfl) hT₂ hpre (h₂ heq hde), fun c hc =>
        ⟨hn, hd, fun hn' => absurd heq hn', fun _ _ => mleKept_snoc (h₂ heq hde) hc⟩⟩
    · exact ⟨∅, Nat.zero_le _, fun c _ =>
        ⟨hn, hd, fun hn' => absurd heq hn', fun _ hd' => absurd hd' hde⟩⟩

theorem gkrKept_start (hm : 0 < m) {nums dens point : List EF} (hl : point.length = 5)
    (h : TopKept t m nums dens point) : GkrKept t fs m ⟨nums, dens, point, []⟩ :=
  ⟨hl, fun hn => mleKept_done (h.2.2.1 hn), fun he hd => mleKept_done (h.2.2.2 he hd),
    fun rest _ H => H point _ _ rfl, fun h0 => absurd h0 (by
      simp only [List.length_nil]
      omega)⟩

theorem layerKept_start {τ : GkrTranscript} (h : GkrKept t fs m τ) :
    ∃ S : Finset EF, S.card ≤ 1 ∧ ∀ alpha ∉ S, LayerKept t fs m τ alpha [] := by
  obtain ⟨S, hS, hP⟩ := exists_bad_some (gkrState τ)
    (P := fun s alpha => alpha ∉ affineBad s.2.1 s.2.2
      (evalMultilinearByEvals (upNum (up^[m - τ.layers.length - 1] t).1
        (up^[m - τ.layers.length - 1] t).2) s.1)
      (evalMultilinearByEvals (upDen (up^[m - τ.layers.length - 1] t).2) s.1))
    (b := 1) fun s _ => ⟨_, card_affineBad_le _ _ _ _, fun _ h => h⟩
  exact ⟨S, hS, fun alpha hα => ⟨h, fun s hs => ⟨hP alpha hα s hs, sumcheckKept_nil _ _ _,
    fun _ _ f _ => drawKept_nil f _ _⟩⟩⟩

theorem layerKept_round (hf : ∀ f ∈ fs, ∀ pre suf : List EF, ∃ a b : EF, ∀ c,
    f (pre ++ c :: suf) = a + b * c) {τ : GkrTranscript} {alpha : EF}
    {pre : List (List EF × EF)} {coeffs : List EF} (h : LayerKept t fs m τ alpha pre)
    (hcoeffs : coeffs.length = 4) :
    ∃ S : Finset EF, S.card ≤ 3 + fs.length ∧
      ∀ c ∉ S, LayerKept t fs m τ alpha (pre ++ [(coeffs, c)]) := by
  obtain ⟨S, hS, hP⟩ := exists_bad_and
    (exists_bad_some (gkrState τ)
      (P := fun s c => c ∉ sumcheckBad 3 (layerSummand (up^[m - τ.layers.length - 1] t).1
        (up^[m - τ.layers.length - 1] t).2 s.1 alpha) (s.1.length - pre.length - 1)
        (sumcheckPoint pre) coeffs) (b := 3)
      fun s _ => ⟨_, card_sumcheckBad_le _ _ _ (by rw [hcoeffs]), fun _ h => h⟩)
    (exists_bad_imp (H := τ.layers.length + 1 = m ∧ pre.length < m + 4) fun hH =>
      exists_bad_all fs 1 (fun f c => c ∉ drawBad f (zOf (m + 4) pre)
        (drawnOf (m + 4) pre.length) (m + 4 - pre.length - 1)) fun f hf' =>
        ⟨_, card_drawBad_le (hf f hf') _ (by rw [length_zOf hH.2.le]; omega)
          (not_mem_drawnOf hH.2), fun _ h => h⟩)
  refine ⟨S, by omega, fun c hc => ⟨h.1, fun s hs => ⟨(h.2 s hs).1,
    sumcheckKept_snoc (h.2 s hs).2.1 ((hP c hc).1 s hs), fun hj hl f hf' => ?_⟩⟩⟩
  rw [List.length_append, List.length_singleton] at hl ⊢
  exact drawKept_round (by omega) coeffs ((h.2 s hs).2.2 hj (by omega) f hf')
    ((hP c hc).2 ⟨hj, by omega⟩ f hf')

theorem gkrKept_layer (hf : ∀ f ∈ fs, ∀ pre suf : List EF, ∃ a b : EF, ∀ c,
    f (pre ++ c :: suf) = a + b * c) {τ : GkrTranscript} {alpha : EF}
    {rounds : List (List EF × EF)} (nl nr dl dr : EF) (h : LayerKept t fs m τ alpha rounds)
    (hrounds : ∀ s, gkrState τ = some s → rounds.length = s.1.length) :
    ∃ S : Finset EF, S.card ≤ 1 + fs.length ∧ ∀ beta ∉ S,
      GkrKept t fs m { τ with layers := τ.layers ++ [⟨alpha, rounds, nl, nr, dl, dr, beta⟩] } := by
  obtain ⟨S, hS, hP⟩ := exists_bad_and
    (P := fun beta => beta ∉ gkrBetaBad (up^[m - τ.layers.length - 1] t).1
      (up^[m - τ.layers.length - 1] t).2 ⟨alpha, rounds, nl, nr, dl, dr, 0⟩)
    ⟨_, card_gkrBetaBad_le _ _ _, fun _ h => h⟩
    (exists_bad_imp (H := τ.layers.length + 1 = m ∧ rounds.length = m + 4) fun hH =>
      exists_bad_all fs 1 (fun f beta => beta ∉ drawBad f (zOf (m + 4) rounds)
        (drawnOf (m + 4) rounds.length) (m + 4)) fun f hf' =>
        ⟨_, card_drawBad_le (hf f hf') _ (by rw [length_zOf hH.2.le]; omega)
          (by rw [hH.2]; exact not_mem_drawnOf_last _), fun _ h => h⟩)
  refine ⟨S, by omega, fun beta hc => ?_⟩
  obtain ⟨hβ, hdraw⟩ := hP beta hc
  obtain ⟨⟨hpt, htop₁, htop₂, hlayers, _⟩, hlayer⟩ := h
  refine ⟨hpt, htop₁, htop₂, fun rest hl H => ?_, fun hlen s' hs' f hf' => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hr : m - τ.layers.length - 1 = rest.length := by omega
    rw [hr] at hlayer hβ
    have := hlayers (⟨alpha, rounds, nl, nr, dl, dr, beta⟩ :: rest)
      (by simp only [List.length_cons]; omega) fun p n d hs =>
        ⟨⟨(hlayer _ hs).1, sumcheckKept_done (hlayer _ hs).2.1 (hrounds _ hs), hβ⟩,
          fun p' n' d' hL => H p' n' d' (gkrClaims_snoc _ _ _ _ _ _ _ hs hL)⟩
    show GkrAvoids t τ.point _ _ ((τ.layers ++ [_]) ++ rest)
    rw [List.append_assoc]
    exact this
  · simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    obtain ⟨s, hs, hL⟩ := gkrClaims_snoc_inv _ _ _ _ _ _ hs'
    have hk : rounds.length = m + 4 := by
      rw [hrounds s hs, length_gkrClaims τ.layers hs, hpt]
      omega
    rw [gkrLayerClaims_point hL]
    exact drawKept_last hk ((hlayer s hs).2.2 hlen hk.le f hf') (hdraw ⟨hlen, hk⟩ f hf')

/-- **No challenge of the whole GKR is bad**, for the fractions. -/
theorem gkrKept_avoids {τ : GkrTranscript} (h : GkrKept t fs m τ) (hl : τ.layers.length = m) :
    τ.Avoids t := by
  unfold GkrTranscript.Avoids
  rw [hl]
  refine ⟨?_, ?_⟩
  · split
    · next hn => exact h.2.1 hn
    · next hn =>
      split
      · next hd => exact h.2.2.1 (not_not.mp hn) hd
      · trivial
  · have := h.2.2.2.1 [] (by simpa using hl) fun _ _ _ _ => trivial
    rwa [List.append_nil] at this

/-- **No coordinate of the point the GKR hands on is bad**, for the functions. -/
theorem gkrKept_draw {τ : GkrTranscript} (h : GkrKept t fs m τ) (hl : τ.layers.length = m)
    {q : EF} {z : List EF} {cn cd : EF} (hv : gkrVerify τ = some (q, z, cn, cd)) :
    ∀ f ∈ fs, DrawAvoids f z [] (drawOrder (m + 5)) :=
  h.2.2.2.2 hl (z, cn, cd) (gkrState_of_verify hv)

end GkrKept

end ZkLeanVM.Fs
