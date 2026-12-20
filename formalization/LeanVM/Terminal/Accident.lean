module

public import LeanVM.Terminal.Trees

@[expose] public section

/-!
# An accident's probability

A fresh digest is an accident (`Fresh` fails) only if its limbs are among a list of limbs the
log and the new string fix (`pats`): those of the digests before it, and for each place of each
string hashed, those the 32 bytes there would be a form of. Each limbs are those of `256^2` of
the `256^32` digests. So a fresh digest is an accident with probability at most four times the
log's size over `256^30` (`ex_not_fresh`).
-/

namespace LeanVM.Terminal

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

/-- The 32 bytes of `y` from `o`. -/
def win (y : List UInt8) (o : ℕ) : List UInt8 := (y.drop o).take 32

theorem win_of_infix {p y : List UInt8} (hp : p.length = 32) (h : p <:+: y) :
    ∃ o, o < y.length + 1 ∧ win y o = p := by
  obtain ⟨s, t, rfl⟩ := h
  refine ⟨s.length, by simp, ?_⟩
  rw [win, List.append_assoc, List.drop_left' rfl, ← hp, List.take_left' rfl]

open Classical in
/-- The limbs a node hashes as `w`, if any. -/
noncomputable def limbsOfChild (w : List UInt8) : List F :=
  if h : ∃ v, decode240 v = some w then Classical.choose h else []

open Classical in
/-- The limbs written as the bytes `w`, if any. -/
noncomputable def limbsOfBytes (w : List UInt8) : List F :=
  if h : ∃ v : List F, v.flatMap leBytes = w then Classical.choose h else []

theorem limbsOfChild_spec {v : List F} {w : List UInt8} (h : decode240 v = some w) :
    limbsOfChild w = v := by
  unfold limbsOfChild
  split
  · next hex => exact decode240_inj (Classical.choose_spec hex) h
  · next hne => exact absurd ⟨v, h⟩ hne

theorem limbsOfBytes_spec (v : List F) : limbsOfBytes (v.flatMap leBytes) = v := by
  unfold limbsOfBytes
  split
  · next hex => exact flatMap_leBytes_inj (Classical.choose_spec hex)
  · next hne => exact absurd ⟨v, rfl⟩ hne

/-- **The limbs a fresh digest must not have**, after the log `E` at the string `x`. -/
noncomputable def pats (E : HLog) (x : List UInt8) : List (List F) :=
  E.map (fun e => encode240 e.2) ++
    (x :: E.map (·.1)).flatMap fun y => (List.range (y.length + 1)).flatMap fun o =>
      [encode240 (win y o), limbsOfChild (win y o), limbsOfBytes (win y o)]

theorem length_le_logSize : ∀ E : HLog, E.length ≤ logSize E
  | [] => le_rfl
  | (x, d) :: E => by
    rw [logSize_cons, List.length_cons]
    have := length_le_logSize E
    omega

theorem length_windows (f : List UInt8 → ℕ → List (List F))
    (hf : ∀ y o, (f y o).length = 3) : ∀ ys : List (List UInt8),
    (ys.flatMap fun y => (List.range (y.length + 1)).flatMap (f y)).length
      = 3 * (ys.map fun y => y.length + 1).sum
  | [] => rfl
  | y :: ys => by
    rw [List.flatMap_cons, List.length_append, length_windows f hf ys, List.map_cons,
      List.sum_cons, Nat.mul_add]
    congr 1
    rw [List.length_flatMap, List.map_congr_left fun o _ => hf y o]
    simp [Nat.mul_comm]

theorem length_pats (E : HLog) (x d : List UInt8) :
    (pats E x).length ≤ 4 * logSize ((x, d) :: E) := by
  have h1 := length_le_logSize E
  have h2 : logSize ((x, d) :: E) = ((x :: E.map (·.1)).map fun y => y.length + 1).sum := by
    simp [logSize, List.map_map, Function.comp_def]
  rw [pats, List.length_append, List.length_map, length_windows _ (fun _ _ => rfl), ← h2,
    logSize_cons]
  omega

/-- **A fresh digest that is an accident has limbs among `pats`.** -/
theorem mem_pats_of_not_fresh {E : HLog} {x d : List UInt8} (hd : d.length = 32)
    (hx : ∀ e ∈ E, e.1 ≠ x) (h : ¬ Fresh E x d) : encode240 d ∈ pats E x := by
  by_contra hn
  have hwin : ∀ e ∈ (x, d) :: E, ∀ o < e.1.length + 1, ∀ v ∈
      [encode240 (win e.1 o), limbsOfChild (win e.1 o), limbsOfBytes (win e.1 o)],
      v ≠ encode240 d := fun e he o ho v hv heq => by
    apply hn
    rw [← heq]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e.1, ?_, List.mem_flatMap.mpr
      ⟨o, List.mem_range.mpr ho, hv⟩⟩)
    rcases List.mem_cons.mp he with rfl | he
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  refine h ⟨hd, hx, fun e he heq => hn (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, heq⟩)),
    fun e he => ⟨fun hin => ?_, fun hin => ?_, fun hin => ?_⟩⟩
  · obtain ⟨o, ho, hw⟩ := win_of_infix hd hin
    exact hwin e he o ho (encode240 (win e.1 o)) (by simp) (by rw [hw])
  · obtain ⟨o, ho, hw⟩ := win_of_infix (length_of_decode240 (decode240_encode240 d)) hin
    exact hwin e he o ho (limbsOfChild (win e.1 o)) (by simp)
      (by rw [hw, limbsOfChild_spec (decode240_encode240 d)])
  · have hl : (limbBytes d).length = 32 := by
      simp [limbBytes, encode240_eq, limbs4, length_leBytes, List.range_succ]
    obtain ⟨o, ho, hw⟩ := win_of_infix hl hin
    exact hwin e he o ho (limbsOfBytes (win e.1 o)) (by simp)
      (by rw [hw, limbBytes, limbsOfBytes_spec])

theorem length_bytes (D : Digest) : D.bytes.length = 32 := by simp [Digest.bytes]

/-- Limbs are those of at most `256^2` digests. (Through the subtype: a hypothesis of membership
in a `Finset` of digests is unfolded into the digests' enumeration by the elaborator.) -/
theorem card_encode_le (v : List F) :
    (Finset.univ.filter fun D : Digest => encode240 D.bytes = v).card ≤ 256 ^ 2 := by
  have hinj : Function.Injective fun D : {D : Digest // encode240 D.bytes = v} =>
      (D.1 ⟨30, by omega⟩, D.1 ⟨31, by omega⟩) := fun D D' he => by
    have ht := encode240_inj (length_bytes D.1) (length_bytes D'.1) (D.2.trans D'.2.symm)
    obtain ⟨h30, h31⟩ := Prod.mk.inj he
    apply Subtype.ext
    funext i
    by_cases hi : i.val < 30
    · have := congrArg (fun l => l[i.val]?) ht
      simp only [Digest.bytes, List.getElem?_take, hi, ↓reduceIte, List.getElem?_ofFn,
        i.isLt, ↓reduceDIte, Fin.eta, Option.some.injEq] at this
      have := congrArg UInt8.toNat this
      simp only [UInt8.toNat_ofNat'] at this
      apply Fin.ext
      have h1 := (D.1 i).isLt
      have h2 := (D'.1 i).isLt
      omega
    · have : i = ⟨30, by omega⟩ ∨ i = ⟨31, by omega⟩ := by
        rcases (show i.val = 30 ∨ i.val = 31 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases this with h | h
      · rw [h]; exact h30
      · rw [h]; exact h31
  have := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fin] at this
  exact this.trans (by norm_num)

theorem sum_mem_le : ∀ L : List (List F),
    (∑ D : Digest, if encode240 D.bytes ∈ L then (1 : ℚ) else 0) ≤ L.length * 256 ^ 2
  | [] => by simp
  | v :: L => by
    have h1 : ∀ D : Digest, (if encode240 D.bytes ∈ v :: L then (1 : ℚ) else 0)
        ≤ (if encode240 D.bytes = v then 1 else 0) + if encode240 D.bytes ∈ L then 1 else 0 :=
      fun D => by
        by_cases a : encode240 D.bytes = v
        · rw [ite_eq_left (List.mem_cons.mpr (Or.inl a)), ite_eq_left a]
          split <;> norm_num
        · by_cases b : encode240 D.bytes ∈ L
          · rw [ite_eq_left (List.mem_cons_of_mem _ b), ite_eq_left b, ite_eq_right a]
            norm_num
          · rw [ite_eq_right (fun h => (List.mem_cons.mp h).elim a b), ite_eq_right a,
              ite_eq_right b]
            norm_num
    refine (Finset.sum_le_sum fun D _ => h1 D).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole, List.length_cons]
    have h2 : ((Finset.univ.filter fun D : Digest => encode240 D.bytes = v).card : ℚ)
        ≤ 256 ^ 2 := by exact_mod_cast card_encode_le v
    have h3 := sum_mem_le L
    push_cast
    linarith

/-- **A fresh digest is an accident with probability at most four times the log's size over
`256^30`.** -/
theorem ex_not_fresh (E : HLog) (x : List UInt8) (hx : ∀ e ∈ E, e.1 ≠ x) :
    Ex (uniformBytes 32) (fun d => open Classical in if Fresh E x d then (0 : ℚ) else 1)
      ≤ 4 * logSize ((x, []) :: E) / 256 ^ 30 := by
  classical
  rw [ex_digest, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (∑ D : Digest, if Fresh E x D.bytes then (0 : ℚ) else 1)
      ≤ ∑ D : Digest, if encode240 D.bytes ∈ pats E x then (1 : ℚ) else 0 :=
    Finset.sum_le_sum fun D _ => by
      by_cases hf : Fresh E x D.bytes
      · rw [ite_eq_left hf]; split <;> norm_num
      · rw [ite_eq_right hf, ite_eq_left (mem_pats_of_not_fresh (length_bytes D) hx hf)]
  have h2 := sum_mem_le (pats E x)
  have h3 : ((pats E x).length : ℚ) ≤ 4 * logSize ((x, []) :: E) := by
    exact_mod_cast length_pats E x []
  have h4 : (0 : ℚ) ≤ ∑ D : Digest, if Fresh E x D.bytes then (0 : ℚ) else 1 :=
    Finset.sum_nonneg fun D _ => by split <;> norm_num
  have e : (256 : ℚ) ^ 32 = 256 ^ 2 * 256 ^ 30 := by norm_num
  rw [e]
  nlinarith [h1.trans h2, mul_le_mul_of_nonneg_right h3 (show (0 : ℚ) ≤ 256 ^ 2 by norm_num)]

end LeanVM.Terminal
