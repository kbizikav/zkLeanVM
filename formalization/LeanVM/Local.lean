module

public import LeanVM.PiopZk

@[expose] public section

/-!
# Forms read the pads spent so far

A form the masked verifier holds reads pads it has allocated: its value is the same on pads that
agree below the ledger's count (`Local`). This for the forms of a line, of a masked sumcheck and
of their combinations; then what the masked GKR's layers leave, as a function of what was read
and drawn (`ZkGkrInv`).
-/

namespace LeanVM

open LeanVMStatement LeanVMStatement.Verifier

/-- The form's value is the same on pads that agree below `N`. -/
def Local (N : ℕ) (a : Affine) : Prop :=
  ∀ pad pad' : ℕ → EF, (∀ i < N, pad i = pad' i) → padEval pad a = padEval pad' a

theorem Local.mono {N N' : ℕ} {a : Affine} (h : Local N a) (hN : N ≤ N') : Local N' a :=
  fun pad pad' hp => h pad pad' fun i hi => hp i (lt_of_lt_of_le hi hN)

theorem local_of_below {N : ℕ} {a : Affine} (h : ∀ p ∈ a.pads, p.1 < N) : Local N a := by
  intro pad pad' hp
  unfold padEval
  congr 2
  exact List.map_congr_left fun x hx => by rw [hp x.1 (h x hx)]

theorem local_const (N : ℕ) (c : EF) : Local N (Affine.const c) :=
  local_of_below fun _ hp => absurd hp List.not_mem_nil

theorem local_combine {N : ℕ} {parts : List (EF × Affine)} (h : ∀ p ∈ parts, Local N p.2) :
    Local N (Affine.combine parts) := by
  intro pad pad' hp
  rw [padEval_combine, padEval_combine]
  congr 1
  exact List.map_congr_left fun p hp' => by rw [h p hp' pad pad' hp]

theorem local_getD {N : ℕ} {forms : List Affine} (h : ∀ a ∈ forms, Local N a) (j : ℕ) :
    Local N (forms.getD j (Affine.const 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : forms[j]? with
  | none => exact local_const N 0
  | some a => exact h a (List.mem_of_getElem? hj)

/-- The forms of a line's values read the pads of its direction. -/
theorem local_lineValues {N : ℕ} (direction coefficients degree : ℕ) (f : List EF → EF)
    (sent : List EF) (t : EF) (w : List EF) (h : direction + w.length ≤ N) :
    ∀ a ∈ (lineForms direction coefficients degree f sent t w).1, Local N a := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  refine local_of_below fun p hp => ?_
  rw [List.mem_singleton.mp hp]
  have := List.snd_lt_of_mem_zipIdx hx
  dsimp only
  omega

/-- The form of a line's image reads the pads of its coefficients. -/
theorem local_lineImage {N : ℕ} (direction coefficients degree : ℕ) (f : List EF → EF)
    (sent : List EF) (t : EF) (w : List EF) (h : coefficients + degree ≤ N) :
    Local N (lineForms direction coefficients degree f sent t w).2 := by
  refine local_of_below fun p hp => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  have := List.snd_lt_of_mem_zipIdx hx
  have hl : ((powers t (degree + 1)).drop 1).length = degree := by simp [powers]
  dsimp only
  omega

/-- The form of a masked sumcheck's last value reads the pads of its mask. -/
theorem local_unmask {N : ℕ} (first degree : ℕ) (eps : EF) (challenges : List EF) (value : EF)
    (h : first + challenges.length * (degree + 1) ≤ N) :
    Local N (unmask first degree eps challenges value) := by
  refine local_of_below fun p hp => ?_
  obtain ⟨rj, hrj, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hp
  have h1 := List.snd_lt_of_mem_zipIdx hrj
  have h2 := List.snd_lt_of_mem_zipIdx hpc
  have hl : (powers rj.1 (degree + 1)).length = degree + 1 := by simp [powers]
  have h3 := Nat.mul_le_mul_right (degree + 1) (show rj.2 + 1 ≤ challenges.length from h1)
  rw [Nat.succ_mul] at h3
  dsimp only
  omega

/-- The form of a mask's sum reads the pads of the mask. -/
theorem local_maskSum {N : ℕ} (first n degree : ℕ) (h : first + n * (degree + 1) ≤ N) :
    Local N (maskSum first n degree) := by
  refine local_of_below fun p hp => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have := List.mem_range.mp hi
  dsimp only
  omega

/-! ## A masked layer's forms -/

/-- **A masked layer's forms**: the forms of the claims handed on stand for the layer's, and the
layer's two checks are the layer's two forms that must vanish. -/
theorem zkLayer_forms (pad : ℕ → EF) {point : List EF} (num den : Affine)
    {alpha eps value last : EF} (t beta : EF) {rounds : List (List EF × EF)} {sent w : List EF}
    (first direction : ℕ) (hk : 0 < point.length) (heps : eps ≠ 0)
    (hrounds : rounds.length = point.length) (hclaim : sumcheckClaim value rounds = some last)
    (hsent : sent.length = 2) (hw : w.length = 4) :
    ((rounds.map (·.2)).reverse ++ [beta],
        padEval pad (Affine.combine
          [(1 - beta, (lineForms direction (direction + 4) 2 (layerCheck alpha) sent t w).1.getD 0
            (.const 0)),
           (beta, (lineForms direction (direction + 4) 2 (layerCheck alpha) sent t w).1.getD 1
            (.const 0))]),
        padEval pad (Affine.combine
          [(1 - beta, (lineForms direction (direction + 4) 2 (layerCheck alpha) sent t w).1.getD 2
            (.const 0)),
           (beta, (lineForms direction (direction + 4) 2 (layerCheck alpha) sent t w).1.getD 3
            (.const 0))]))
      = zkLayerNext pad ⟨alpha, eps, value, rounds, sent, t, w, beta, first, direction⟩
    ∧ (padEval pad (Affine.combine [(eps, Affine.combine [(1, num), (alpha, den)]),
          (1, maskSum first point.length 3), (0 - value, .const 1)]) = 0 →
        padEval pad (Affine.combine [(1, unmask first 3 eps (rounds.map (·.2)) last),
          (0 - eqPoly point (rounds.map (·.2)).reverse,
            (lineForms direction (direction + 4) 2 (layerCheck alpha) sent t w).2)]) = 0 →
        ZkLayerOk pad point (padEval pad num) (padEval pad den)
          ⟨alpha, eps, value, rounds, sent, t, w, beta, first, direction⟩) := by
  have hf : lineForms direction (direction + 4) 2 (layerCheck alpha) sent t w
      = lineForms direction (direction + 4) sent.length (layerCheck alpha) sent t w := by
    rw [hsent]
  rw [hf]
  refine ⟨?_, fun hA hB => ?_⟩
  · simp only [zkLayerNext, ZkGkrLayer.plain, ZkGkrLayer.vals, padEval_combine, padEval_getD,
      padEval_lineValues, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sumcheckPoint]
  · simp only [padEval_combine, padEval_maskSum pad first 3 hk, padEval_const, padEval_unmask,
      padEval_lineImage, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      layerCheck] at hA hB
    refine ⟨heps, hrounds, hw, hsent, by simp [hclaim], ?_, ?_⟩
    · linear_combination hA
    · simp only [ZkGkrLayer.summand, layerCheck, hclaim, Option.getD_some, sumcheckPoint]
      linear_combination hB

theorem zkGkrOk_snoc (pad : ℕ → EF) : ∀ (layers : List ZkGkrLayer) (point : List EF) (cn cd : EF)
    (out : List EF × EF × EF) (L : ZkGkrLayer), ZkGkrOk pad point cn cd layers out →
    ZkLayerOk pad out.1 out.2.1 out.2.2 L →
    ZkGkrOk pad point cn cd (layers ++ [L]) (zkLayerNext pad L)
  | [], _, _, _, _, _, h, hL => by
    obtain rfl := h
    exact ⟨hL, rfl⟩
  | _ :: rest, _, _, _, out, L, h, hL => ⟨h.1, zkGkrOk_snoc pad rest _ _ _ out L h.2 hL⟩

/-! ## What the masked GKR's layers leave -/

/-- **What the masked GKR's layers so far have left**, from the ledger `l₀` after the top line:
checks, two a layer, that read pads spent; forms of the claims that do; and, on pads on which the
checks hold, the layers' checks, with the claims the forms stand for. -/
structure ZkGkrInv (l₀ : Ledger) (τ : ZkGkrTranscript) (s : List EF × Affine × Affine)
    (lk : Ledger) : Prop where
  rels : ∃ rels : List Affine, lk.relations = l₀.relations ++ rels
    ∧ rels.length = 2 * τ.layers.length ∧ (∀ r ∈ rels, Local lk.next r)
    ∧ ∀ pad : ℕ → EF, (∀ r ∈ rels, padEval pad r = 0) →
      ZkGkrOk pad τ.point (evalMultilinearByEvals ((τ.vals pad).take 32) τ.point)
        (evalMultilinearByEvals ((τ.vals pad).drop 32) τ.point) τ.layers
        (s.1, padEval pad s.2.1, padEval pad s.2.2)
  next : l₀.next ≤ lk.next
  num : Local lk.next s.2.1
  den : Local lk.next s.2.2
  len : s.1.length = τ.point.length + τ.layers.length

/-- Before the first layer: the forms of the top layer's extensions at the point. -/
theorem zkGkrInv_start (l : Ledger) (sent : List EF) (t : EF) {w : List EF} (hw : w.length = 64)
    {point : List EF} (hpoint : point.length = 5) :
    ZkGkrInv { l with next := l.next + 64 + 32 } ⟨sent, t, w, l.next, point, []⟩
      (point,
        Affine.combine (List.zip (evalEq point)
          ((lineForms l.next (l.next + 64) 32 topNumerator sent t w).1.take 32)),
        Affine.combine (List.zip (evalEq point)
          ((lineForms l.next (l.next + 64) 32 topNumerator sent t w).1.drop 32)))
      { l with next := l.next + 64 + 32 } := by
  have hloc := local_lineValues (N := l.next + 64 + 32) l.next (l.next + 64) 32 topNumerator sent
    t w (by omega)
  have hlen : ∀ fs : List Affine, fs.length = 32 → fs.length = 2 ^ point.length :=
    fun fs h => by rw [h, hpoint]; rfl
  refine ⟨⟨[], by simp, rfl, fun _ hr => absurd hr List.not_mem_nil, fun pad _ => ?_⟩, le_rfl,
    local_combine fun p hp => hloc _ (List.mem_of_mem_take (List.of_mem_zip hp).2),
    local_combine fun p hp => hloc _ (List.mem_of_mem_drop (List.of_mem_zip hp).2), by simp⟩
  show (_, _, _) = (_, _, _)
  dsimp only
  rw [padEval_atPoint pad point _ (hlen _ (by simp [lineForms, hw])),
    padEval_atPoint pad point _ (hlen _ (by simp [lineForms, hw])), List.map_take,
    List.map_drop, padEval_lineValues]
  rfl

/-- A layer more. -/
theorem zkGkrInv_snoc {l₀ : Ledger} {τ : ZkGkrTranscript} {s : List EF × Affine × Affine}
    {lk : Ledger} (h : ZkGkrInv l₀ τ s lk) {alpha eps value last : EF} (t beta : EF)
    {rounds : List (List EF × EF)} {sent w : List EF} (hk : 0 < s.1.length) (heps : eps ≠ 0)
    (hrounds : rounds.length = s.1.length) (hclaim : sumcheckClaim value rounds = some last)
    (hsent : sent.length = 2) (hw : w.length = 4) :
    ZkGkrInv l₀
      { τ with layers := τ.layers ++ [⟨alpha, eps, value, rounds, sent, t, w, beta, lk.next,
        lk.next + s.1.length * (3 + 1)⟩] }
      ((rounds.map (·.2)).reverse ++ [beta],
        Affine.combine
          [(1 - beta, (lineForms (lk.next + s.1.length * (3 + 1))
            (lk.next + s.1.length * (3 + 1) + 4) 2 (layerCheck alpha) sent t w).1.getD 0
            (.const 0)),
           (beta, (lineForms (lk.next + s.1.length * (3 + 1))
            (lk.next + s.1.length * (3 + 1) + 4) 2 (layerCheck alpha) sent t w).1.getD (0 + 1)
            (.const 0))],
        Affine.combine
          [(1 - beta, (lineForms (lk.next + s.1.length * (3 + 1))
            (lk.next + s.1.length * (3 + 1) + 4) 2 (layerCheck alpha) sent t w).1.getD 2
            (.const 0)),
           (beta, (lineForms (lk.next + s.1.length * (3 + 1))
            (lk.next + s.1.length * (3 + 1) + 4) 2 (layerCheck alpha) sent t w).1.getD (2 + 1)
            (.const 0))])
      { next := lk.next + s.1.length * (3 + 1) + 4 + 2
        relations := (lk.relations ++ [Affine.combine
            [(eps, Affine.combine [(1, s.2.1), (alpha, s.2.2)]),
              (1, maskSum lk.next s.1.length 3), (0 - value, .const 1)]])
          ++ [Affine.combine [(1, unmask lk.next 3 eps (rounds.map (·.2)) last),
            (0 - eqPoly s.1 (rounds.map (·.2)).reverse,
              (lineForms (lk.next + s.1.length * (3 + 1)) (lk.next + s.1.length * (3 + 1) + 4) 2
                (layerCheck alpha) sent t w).2)]] } := by
  obtain ⟨⟨rels, hrels, hcount, hlocal, hok⟩, hnext, hnum, hden, hlen⟩ := h
  have hvals := local_lineValues (N := lk.next + s.1.length * (3 + 1) + 4 + 2)
    (lk.next + s.1.length * (3 + 1)) (lk.next + s.1.length * (3 + 1) + 4) 2 (layerCheck alpha)
    sent t w (by omega)
  have hforms := fun pad => zkLayer_forms pad s.2.1 s.2.2 (alpha := alpha) t beta lk.next
    (lk.next + s.1.length * (3 + 1)) hk heps hrounds hclaim hsent hw
  have hmono : lk.next ≤ lk.next + s.1.length * (3 + 1) + 4 + 2 := by omega
  have hr1 : Local (lk.next + s.1.length * (3 + 1) + 4 + 2) (Affine.combine
      [(eps, Affine.combine [(1, s.2.1), (alpha, s.2.2)]),
        (1, maskSum lk.next s.1.length 3), (0 - value, .const 1)]) := by
    refine local_combine fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine local_combine fun p hp => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hnum.mono hmono
      · exact hden.mono hmono
    · exact local_maskSum _ _ _ (by omega)
    · exact local_const _ _
  have hr2 : Local (lk.next + s.1.length * (3 + 1) + 4 + 2) (Affine.combine
      [(1, unmask lk.next 3 eps (rounds.map (·.2)) last),
        (0 - eqPoly s.1 (rounds.map (·.2)).reverse,
          (lineForms (lk.next + s.1.length * (3 + 1)) (lk.next + s.1.length * (3 + 1) + 4) 2
            (layerCheck alpha) sent t w).2)]) := by
    refine local_combine fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact local_unmask _ _ _ _ _ (by rw [List.length_map, hrounds]; omega)
    · exact local_lineImage (lk.next + s.1.length * (3 + 1)) _ 2 (layerCheck alpha) sent t w
        (by omega)
  refine ⟨⟨rels ++ [_, _], by simp only [hrels, List.append_assoc]; rfl, by simp [hcount]; omega, fun r hr => ?_,
    fun pad hzero => ?_⟩, by dsimp only; omega,
    local_combine fun p hp => ?_, local_combine fun p hp => ?_, by
      simp [hlen, hrounds]; omega⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | rfl | rfl
    · exact (hlocal r hr).mono hmono
    · exact hr1
    · exact hr2
  · have h1 := hok pad fun r hr => hzero r (List.mem_append_left _ hr)
    have h2 := (hforms pad).2 (hzero _ (by simp)) (hzero _ (by simp))
    have := zkGkrOk_snoc pad _ _ _ _ _ _ h1 h2
    rw [← (hforms pad).1] at this
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact local_getD hvals _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact local_getD hvals _

/-! ## What the claims hold was read -/

section Atoms

set_option linter.overlappingInstances false

variable {n : Type → Type} [Monad n] [Alternative n] {σ : Type} [RetMonad n σ]

open RetMonad in
/-- A loop whose body always continues, each pass keeping an invariant of the loop's state and
the monad's: the loop keeps it. -/
theorem RetMonad.forIn_inv {β γ : Type} (f : γ → β → n (ForInStep β)) (Inv : β → σ → Prop) :
    ∀ (l : List γ), (∀ x ∈ l, ∀ r s r' s', Inv r s → ret (f x r) s r' s' →
        ∃ r'', r' = ForInStep.yield r'' ∧ Inv r'' s') →
      ∀ (init : β) (s : σ) (b : β) (s' : σ), Inv init s → ret (forIn l init f) s b s' → Inv b s'
  | [], _, init, s, b, s', hi, h => by
    rw [List.forIn_nil, ret_pure] at h
    rw [h.1, h.2]
    exact hi
  | x :: l, hf, init, s, b, s', hi, h => by
    rw [List.forIn_cons, ret_bind] at h
    obtain ⟨r', s₁, hbody, hrest⟩ := h
    obtain ⟨r'', rfl, hstep⟩ := hf x (by simp) init s r' s₁ hi hbody
    exact RetMonad.forIn_inv f Inv l (fun y hy => hf y (by simp [hy])) r'' s₁ b s' hstep hrest

/-- Every value the claims hold satisfies `Q`. -/
def AllClaims {V : Type} (Q : V → Prop) (c : LogupClaims V) : Prop :=
  Q c.memoryEval ∧ Q c.memoryAccEval ∧ Q c.bytecodeAccEval ∧ (∀ v ∈ c.precompileNums, Q v)
    ∧ (∀ v ∈ c.precompileDens, Q v) ∧ ∀ known ∈ c.columnEvals, ∀ p ∈ known, Q p.2

variable {V : Type} [LinearValue V] (Rel : σ → σ → Prop) (Q : σ → V → Prop)

omit [LinearValue V] in
open RetMonad in
/-- `mapM` of a computation that keeps a relation between the states and returns values with a
property the relation keeps: its values have the property. -/
theorem all_mapM (hrefl : ∀ s, Rel s s) (htrans : ∀ a b c, Rel a b → Rel b c → Rel a c)
    (hmono : ∀ s s' v, Rel s s' → Q s v → Q s' v) {α : Type} (f : α → n V)
    (hf : ∀ a s b s', ret (f a) s b s' → Rel s s' ∧ Q s' b) (xs : List α) {s s' : σ} {l : List V}
    (h : ret (xs.mapM f) s l s') : Rel s s' ∧ ∀ v ∈ l, Q s' v := by
  have loop : ∀ (xs : List α) (acc : List V) (s : σ) (l : List V) (s' : σ),
      (∀ v ∈ acc, Q s v) → ret (List.mapM.loop f xs acc) s l s' → Rel s s' ∧ ∀ v ∈ l, Q s' v := by
    intro xs
    induction xs with
    | nil =>
      intro acc s l s' hacc h
      obtain ⟨rfl, rfl⟩ := (RetMonad.ret_pure (n := n) acc.reverse l s s').mp h
      exact ⟨hrefl _, fun v hv => hacc v (List.mem_reverse.mp hv)⟩
    | cons x xs ih =>
      intro acc s l s' hacc h
      obtain ⟨b, s₁, h1, h2⟩ := (RetMonad.ret_bind (f x)
        (fun b => List.mapM.loop f xs (b :: acc)) s l s').mp h
      obtain ⟨hr, hq⟩ := hf x s b s₁ h1
      obtain ⟨hr', hq'⟩ := ih (b :: acc) s₁ l s' (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hq
        · exact hmono _ _ _ hr (hacc v hv)) h2
      exact ⟨htrans _ _ _ hr hr', hq'⟩
  exact loop xs [] s l s' (by simp) h

open RetMonad in
/-- **Every value `logupClaims` hands on was read**: it has a property that the values read
have, the relation between the states keeping it. -/
theorem all_logupClaims (hrefl : ∀ s, Rel s s) (htrans : ∀ a b c, Rel a b → Rel b c → Rel a c)
    (hmono : ∀ s s' v, Rel s s' → Q s v → Q s' v)
    (hfail : ∀ (s : σ) (a : V) (s' : σ), ¬ ret (failure : n V) s a s')
    (next : ℕ → n (List V))
    (hnext : ∀ k s l s', ret (next k) s l s' → Rel s s' ∧ ∀ v ∈ l, Q s' v)
    (gamma : EF) (beta betaEq : List EF) (logMemory : ℕ) (bytecode : List F)
    (tables : List (Table × ℕ)) (gkrPoint : List EF) {s s' : σ} {claims : LogupClaims V}
    {num den : V}
    (h : ret (logupClaims next gamma beta betaEq logMemory bytecode tables gkrPoint) s
      (claims, num, den) s') : Rel s s' ∧ AllClaims (Q s') claims := by
  -- one value read
  have one : ∀ {l : List V} {t₀ t t' : σ} {a : V}, ret (next 1) t₀ l t →
      ret (match l with
        | [v] => @Pure.pure n (@Applicative.toPure n Monad.toApplicative) V v
        | _ => failure) t a t' → t' = t ∧ Rel t₀ t ∧ Q t a := by
    intro l t₀ t t' a hn hm
    obtain ⟨hr, hq⟩ := hnext _ _ _ _ hn
    split at hm
    · simp only [RetMonad.ret_pure] at hm
      exact ⟨hm.2, hr, hm.1 ▸ hq _ (by simp)⟩
    · exact absurd hm (hfail _ _ _)
  unfold logupClaims at h
  simp only [RetMonad.pure_eq, RetMonad.ret_bind, RetMonad.ret_pure] at h
  obtain ⟨memAcc, s1, ⟨l1, t1, hn1, hm1⟩, mem, s2, ⟨l2, t2, hn2, hm2⟩, bcAcc, s3,
    ⟨l3, t3, hn3, hm3⟩, lay', s4, hlay, R, s5, htables, hout, rfl⟩ := h
  obtain ⟨rfl, r1, q1⟩ := one hn1 hm1
  obtain ⟨rfl, r2, q2⟩ := one hn2 hm2
  obtain ⟨rfl, r3, q3⟩ := one hn3 hm3
  -- the layout reads nothing
  have e4 : s4 = s3 := RetMonad.forIn_inv _ (fun _ t => t = s3) _ (fun x _ r t r' t' ht hb => by
    rw [RetMonad.ret_pure] at hb
    exact ⟨_, hb.1, hb.2.trans ht⟩) _ _ _ _ rfl hlay
  subst e4
  -- the tables
  have hT := RetMonad.forIn_inv _
    (fun R t => Rel s4 t ∧ (∀ v ∈ R.2.2.2.1, Q t v) ∧ (∀ v ∈ R.2.2.2.2.1, Q t v)
      ∧ ∀ known ∈ R.2.2.2.2.2, ∀ p ∈ known, Q t p.2) tables
    (fun x _ R t R' t' ⟨hr, hN, hD, hC⟩ hb => by
      simp only [RetMonad.ret_bind, RetMonad.ret_pure] at hb
      obtain ⟨B, t₁, hbuses, rfl, rfl⟩ := hb
      have hB := RetMonad.forIn_inv _
        (fun r u => Rel t u ∧ (∀ v ∈ r.2.2.2.1, Q u v) ∧ (∀ v ∈ r.2.2.2.2.1, Q u v)
          ∧ ∀ p ∈ r.2.2.2.2.2, Q u p.2) x.1.buses
        (fun bus _ r u r' u' ⟨hr', hN', hD', hK'⟩ hb => by
          split at hb
          · simp only [RetMonad.ret_bind, RetMonad.ret_pure] at hb
            obtain ⟨nmr, u1, ⟨ln, w1, hnn, hmn⟩, dnm, u2, ⟨ld, w2, hnd, hmd⟩, rfl, rfl⟩ := hb
            obtain ⟨rfl, ra, qa⟩ := one hnn hmn
            obtain ⟨rfl, rb, qb⟩ := one hnd hmd
            have hab := htrans _ _ _ ra rb
            refine ⟨_, rfl, htrans _ _ _ hr' hab, fun v hv => ?_, fun v hv => ?_,
              fun p hp => hmono _ _ _ hab (hK' p hp)⟩
            · rcases List.mem_append.mp hv with hv | hv
              · exact hmono _ _ _ hab (hN' v hv)
              · obtain rfl : v = nmr := by simpa using hv
                exact hmono _ _ _ rb qa
            · rcases List.mem_append.mp hv with hv | hv
              · exact hmono _ _ _ hab (hD' v hv)
              · obtain rfl : v = dnm := by simpa using hv
                exact qb
          · simp only [RetMonad.ret_bind, RetMonad.ret_pure,
              Std.Legacy.Range.forIn_eq_forIn_range'] at hb
            obtain ⟨q, u₃, hterms, rfl, rfl⟩ := hb
            have hL := RetMonad.forIn_inv _ (fun r w => Rel u w ∧ ∀ p ∈ r.2.2.2, Q w p.2) _
              (fun i _ r w r' w' ⟨hr'', hK''⟩ hb => by
                simp only [RetMonad.ret_bind, RetMonad.ret_pure] at hb
                obtain ⟨read, w₁, hread, rfl, rfl⟩ := hb
                obtain ⟨hrw, hqr⟩ := hnext _ _ _ _ hread
                refine ⟨_, rfl, htrans _ _ _ hr'' hrw, fun p hp => ?_⟩
                rcases List.mem_append.mp hp with hp | hp
                · exact hmono _ _ _ hrw (hK'' p hp)
                · exact hqr _ (List.of_mem_zip hp).2) _ _ _ _ ⟨hrefl u, hK'⟩ hterms
            exact ⟨_, rfl, htrans _ _ _ hr' hL.1, fun v hv => hmono _ _ _ hL.1 (hN' v hv),
              fun v hv => hmono _ _ _ hL.1 (hD' v hv), hL.2⟩) _ _ _ _
        ⟨hrefl t, hN, hD, by simp⟩ hbuses
      refine ⟨_, rfl, htrans _ _ _ hr hB.1, hB.2.1, hB.2.2.1, fun known hk p hp => ?_⟩
      rcases List.mem_append.mp hk with hk | hk
      · exact hmono _ _ _ hB.1 (hC known hk p hp)
      · obtain rfl : known = _ := by simpa using hk
        exact hB.2.2.2 p hp) _ _ _ _ ⟨hrefl _, by simp, by simp, by simp⟩ htables
  simp only [Prod.mk.injEq] at hout
  obtain ⟨rfl, rfl, rfl⟩ := hout
  have h23 := htrans _ _ _ r3 hT.1
  exact ⟨htrans _ _ _ r1 (htrans _ _ _ r2 h23), hmono _ _ _ h23 q2,
    hmono _ _ _ (htrans _ _ _ r2 h23) q1, hmono _ _ _ hT.1 q3, hT.2.1, hT.2.2.1, hT.2.2.2⟩

end Atoms

/-! ## The claims' sums read the values the claims hold -/

section Congr

open Logup

variable {V : Type} [LinearValue V] {S S' : LinearSem V}

theorem valOf_congr {known : List (ℕ × V)} (h : ∀ p ∈ known, S.sem p.2 = S'.sem p.2) :
    valOf S known = valOf S' known := by
  funext c
  unfold valOf
  cases hf : known.find? (·.1 == c) with
  | none => rfl
  | some x => simp [h x (List.mem_of_find?_eq_some hf)]

theorem tablesDen_congr (gamma : EF) (betaEq gkrPoint : List EF) (nVars : ℕ) (offs : String → ℕ) :
    ∀ (tables : List (Table × ℕ)) (ps : List EF) (ks : List (List (ℕ × V))),
      (∀ known ∈ ks, ∀ p ∈ known, S.sem p.2 = S'.sem p.2) →
      tablesDen S gamma betaEq gkrPoint nVars offs tables ps ks
        = tablesDen S' gamma betaEq gkrPoint nVars offs tables ps ks
  | [], _, _, _ => by simp [tablesDen]
  | _ :: _, [], _, _ => by simp [tablesDen]
  | _ :: _, _ :: _, [], _ => by simp [tablesDen]
  | x :: rest, p :: ps, known :: ks, h => by
    simp only [tablesDen]
    rw [valOf_congr (h known (by simp)),
      tablesDen_congr gamma betaEq gkrPoint nVars offs rest ps ks
        fun k hk => h k (List.mem_cons_of_mem _ hk)]

/-- The numerator the claims stand for reads the values they hold. -/
theorem claimsNum_congr {claims : LogupClaims V}
    (h : AllClaims (fun v => S.sem v = S'.sem v) claims) (gkrPoint : List EF)
    (nVars logMemory lb : ℕ) (lay : List (String × ℕ)) (tables : List (Table × ℕ)) :
    claimsNum S gkrPoint nVars logMemory lb lay tables claims
      = claimsNum S' gkrPoint nVars logMemory lb lay tables claims := by
  obtain ⟨-, h2, h3, h4, -, -⟩ := h
  unfold claimsNum
  rw [h2, h3, List.map_congr_left h4]

/-- The denominator the claims stand for reads the values they hold. -/
theorem claimsDen_congr {claims : LogupClaims V}
    (h : AllClaims (fun v => S.sem v = S'.sem v) claims) (gamma : EF)
    (betaEq gkrPoint : List EF) (nVars logMemory lb lbPad : ℕ) (lay : ℕ × List (String × ℕ))
    (beta : List EF) (bytecode : List F) (tables : List (Table × ℕ)) :
    claimsDen S gamma betaEq gkrPoint nVars logMemory lb lbPad lay beta bytecode tables claims
      = claimsDen S' gamma betaEq gkrPoint nVars logMemory lb lbPad lay beta bytecode tables
          claims := by
  obtain ⟨h1, -, -, -, h5, h6⟩ := h
  unfold claimsDen
  rw [h1, List.map_congr_left h5, tablesDen_congr gamma betaEq gkrPoint nVars _ tables _ _ h6]

/-- The values the claims hold being local, they stand for the same on pads that agree. -/
theorem allClaims_local {N : ℕ} {claims : LogupClaims Affine}
    (h : AllClaims (fun a => Local N a) claims) {pad pad' : ℕ → EF}
    (hp : ∀ i < N, pad i = pad' i) :
    AllClaims (fun v => (LinearSem.pads pad).sem v = (LinearSem.pads pad').sem v) claims :=
  ⟨h.1 pad pad' hp, h.2.1 pad pad' hp, h.2.2.1 pad pad' hp,
    fun v hv => h.2.2.2.1 v hv pad pad' hp, fun v hv => h.2.2.2.2.1 v hv pad pad' hp,
    fun k hk p hp' => h.2.2.2.2.2 k hk p hp' pad pad' hp⟩

omit [LinearValue V] in
theorem AllClaims.imp {Q Q' : V → Prop} (hQ : ∀ v, Q v → Q' v) {claims : LogupClaims V}
    (h : AllClaims Q claims) : AllClaims Q' claims :=
  ⟨hQ _ h.1, hQ _ h.2.1, hQ _ h.2.2.1, fun v hv => hQ _ (h.2.2.2.1 v hv),
    fun v hv => hQ _ (h.2.2.2.2.1 v hv), fun k hk p hp => hQ _ (h.2.2.2.2.2 k hk p hp)⟩

end Congr

end LeanVM
