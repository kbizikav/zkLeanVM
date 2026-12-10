module

public import ZkLeanVM.Terminal.Mean
public import ZkLeanVM.Terminal.Code
public import ZkLeanVM.Terminal.Bytes

@[expose] public section

/-!
# The terminal verifier's challenges are uniform

Every byte drawn being uniform (`Mean.lean`), four bytes are a uniform number below `2^32`
(`mE_drawU32P`), its low bits a uniform index (`avg_mod`), and a field element drawn by rejection
is uniform, but for the proofs rejected when the fuel runs out (`mE_drawBaseP_le`). So what the
rest escapes with after `n` extension challenges is at most its mean over the lists of `n`
extension elements (`mE_drawEFsP_le`).
-/

namespace ZkLeanVM.Terminal

open ZkStatement ZkStatement.Verifier
open ZkLeanVM.Fs (Word avg avg_mono avg_const avg_le avg_nonneg avg_equiv avg_prod avgList
  avgList_zero avgList_succ avgList_congr avgList_const avgList_add avgList_mono avgList_embedEF)

variable {α β : Type} {ε : ℚ}

/-! ## Means over numbers -/

/-- Two means, in either order. -/
theorem avg_comm {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → ℚ) :
    (avg fun a => avg fun b => f a b) = avg fun b => avg fun a => f a b :=
  (avg_prod (fun p : ι × κ => f p.1 p.2)).symm.trans
    ((avg_equiv (Equiv.prodComm κ ι) (fun p : ι × κ => f p.1 p.2)).symm.trans
      (avg_prod (fun p : κ × ι => f p.2 p.1)))

/-- A uniform number below `m n` is a uniform one below `n` and `n` times one below `m`. -/
theorem avg_fin_mul (m n : ℕ) (g : ℕ → ℚ) :
    (avg fun y : Fin n => avg fun x : Fin m => g (y.val + n * x.val))
      = avg fun u : Fin (m * n) => g u.val := by
  refine Eq.trans ?_ (avg_equiv (finProdFinEquiv (m := m) (n := n)) (fun u => g u.val))
  refine Eq.trans ?_ (avg_prod (fun p : Fin m × Fin n => g (finProdFinEquiv p).val)).symm
  refine Eq.trans ?_ (avg_comm (fun (y : Fin n) (x : Fin m) => g (finProdFinEquiv (x, y)).val))
  rfl

/-- **The low part of a uniform number is uniform.** -/
theorem avg_mod {N a : ℕ} (ha : 0 < a) (b : ℕ) (hN : N = a * b) (g : ℕ → ℚ) :
    avg (fun u : Fin N => g (u.val % b)) = avg fun v : Fin b => g v.val := by
  subst hN
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  refine (avg_fin_mul a b (fun u => g (u % b))).symm.trans ?_
  refine congrArg avg (funext fun y => ?_)
  have : ∀ x : Fin a, g ((y.val + b * x.val) % b) = g y.val := fun x => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]
  simp only [this]
  exact avg_const _

theorem byteOf_toNat (y : Fin 256) : (byteOf y).toNat = y.val := by
  simp [byteOf]

variable {h : List KEv}

/-- **Four bytes are a uniform number below `2^32`.** -/
theorem mE_drawU32P {K : ℕ → List KEv → ℚ} :
    mE ε drawU32P K h = avg fun u : Fin 4294967296 => K u.val h := by
  have h1 : mE ε drawU32P K h = avg fun y0 : Fin 256 => avg fun y1 : Fin 256 =>
      avg fun y2 : Fin 256 => avg fun y3 : Fin 256 =>
        K (y0.val + 256 * (y1.val + 256 * (y2.val + 256 * y3.val))) h := by
    simp only [drawU32P, drawByteP, KP.bind_eq, KP.bind, KP.pure_eq, mE, byteOf_toNat]
    refine congrArg avg (funext fun y0 => congrArg avg (funext fun y1 =>
      congrArg avg (funext fun y2 => congrArg avg (funext fun y3 => ?_))))
    congr 1
    omega
  rw [h1]
  calc _ = avg fun y0 : Fin 256 => avg fun y1 : Fin 256 => avg fun u : Fin 65536 =>
          K (y0.val + 256 * (y1.val + 256 * u.val)) h :=
        congrArg avg (funext fun y0 => congrArg avg (funext fun y1 =>
          avg_fin_mul 256 256 fun t => K (y0.val + 256 * (y1.val + 256 * t)) h))
    _ = avg fun y0 : Fin 256 => avg fun u : Fin 16777216 => K (y0.val + 256 * u.val) h :=
        congrArg avg (funext fun y0 => avg_fin_mul 65536 256 fun t => K (y0.val + 256 * t) h)
    _ = _ := avg_fin_mul 16777216 256 fun t => K t h

/-! ## A field element -/

/-- A number below `2^31` that is uniform, read as a field element if it is one and else drawn
again as a uniform element, is a uniform element. -/
theorem avg_lt_P (f : F → ℚ) :
    avg (fun v : Fin 2147483648 => if v.val < P then f (natToF v.val) else avg f) = avg f := by
  have h1 : (∑ i ∈ Finset.range P, if i < P then f (natToF i) else avg f) = ∑ c : F, f c := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i < P then f (natToF i) else avg f) P]
    refine Fintype.sum_congr _ _ fun c => ?_
    rw [ite_eq_left c.isLt]
    exact congrArg f (Fin.ext (Nat.mod_eq_of_lt c.isLt))
  have h2 : (∑ x ∈ Finset.range 16777215, if P + x < P then f (natToF (P + x)) else avg f)
      = 16777215 * avg f := by
    rw [Finset.sum_congr rfl fun x _ => ite_eq_right (show ¬ P + x < P by omega),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  have hsum : (∑ v : Fin 2147483648, if v.val < P then f (natToF v.val) else avg f)
      = (∑ c : F, f c) + 16777215 * avg f := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < P then f (natToF i) else avg f) 2147483648,
      show (2147483648 : ℕ) = P + 16777215 from by rw [P_eq], Finset.sum_range_add, h1, h2]
  have hP : (P : ℚ) = 2130706433 := by rw [P_eq, Nat.cast_ofNat]
  unfold avg at hsum ⊢
  rw [hsum, Fintype.card_fin, Fintype.card_fin, hP, Nat.cast_ofNat]
  field_simp
  ring

/-- **A field element drawn by rejection is uniform**, but for the proofs rejected. -/
theorem mE_drawBaseFuelP_le {K : F → List KEv → ℚ} (hK : ∀ c, 0 ≤ K c h) : ∀ fuel : ℕ,
    mE ε (drawBaseFuelP fuel) K h ≤ avg fun c : F => K c h
  | 0 => by
    rw [drawBaseFuelP, mE_failure]
    exact avg_nonneg hK
  | fuel + 1 => by
    rw [drawBaseFuelP, mE_seq, mE_drawU32P]
    refine le_trans (avg_mono (g := fun u : Fin 4294967296 =>
      if u.val % 2147483648 < P then K (natToF (u.val % 2147483648)) h
      else avg fun c : F => K c h) fun u => ?_) (le_of_eq ?_)
    · show mE ε (if u.val % 2 ^ 31 < P then pure (natToF (u.val % 2 ^ 31))
        else drawBaseFuelP fuel) K h ≤ _
      rw [show (2 : ℕ) ^ 31 = 2147483648 from by norm_num]
      split
      · rw [mE_pure]
      · exact mE_drawBaseFuelP_le hK fuel
    · exact (avg_mod (N := 4294967296) (a := 2) (by norm_num) 2147483648 (by norm_num) (fun v =>
        if v < P then K (natToF v) h else avg fun c : F => K c h)).trans
        (avg_lt_P fun c => K c h)

theorem mE_drawBaseP_le {K : F → List KEv → ℚ} (hK : ∀ c, 0 ≤ K c h) :
    mE ε drawBaseP K h ≤ avg fun c : F => K c h :=
  mE_drawBaseFuelP_le hK _

/-! ## Lists of challenges -/

/-- A list of `n + 1` uniform elements is one and `n` more, drawn after it. -/
theorem avgList_cons {γ : Type} [Fintype γ] [Nonempty γ] (n : ℕ) (g : List γ → ℚ) :
    avgList (n + 1) g = avg fun x : γ => avgList n fun l => g (x :: l) := by
  rw [Nat.add_comm n 1, avgList_add]
  exact (avgList_succ 0 _).trans (avgList_zero _)

/-- **Challenges drawn one after another**, each uniform over `γ`, read by `e`: what the rest
escapes with is at most its mean over the lists. -/
theorem mE_mapM_le {γ ι β : Type} [Fintype γ] [Nonempty γ] (e : γ → β) (g : ι → KP β)
    (hg : ∀ (i : ι) (K : β → List KEv → ℚ) (h : List KEv), (∀ b h, 0 ≤ K b h) →
      mE ε (g i) K h ≤ avg fun c : γ => K (e c) h) :
    ∀ (l : List ι) (K : List β → List KEv → ℚ) (h : List KEv), (∀ bs h, 0 ≤ K bs h) →
      mE ε (l.mapM g) K h ≤ avgList l.length fun cs : List γ => K (cs.map e) h
  | [], K, h, _ => by
    rw [List.mapM_nil, mE_pure, List.length_nil, avgList_zero]
    rfl
  | a :: l, K, h, hK => by
    rw [List.mapM_cons, mE_seq, List.length_cons, avgList_cons]
    refine (hg a _ h fun b h' => mE_nonneg _ hK h').trans (avg_mono fun c => ?_)
    rw [mE_seq]
    refine (mE_mapM_le e g hg l (fun bs h => mE ε (pure (e c :: bs)) K h) h fun bs h' => by
      rw [mE_pure]
      exact hK _ _).trans (le_of_eq ?_)
    simp only [mE_pure, List.map_cons]

/-- **Extension challenges are uniform**, but for the proofs rejected. -/
theorem mE_drawEFsP_le (n : ℕ) {K : List EF → List KEv → ℚ} (hK : ∀ a h, 0 ≤ K a h) :
    mE ε (drawEFsP n) K h ≤ avgList n fun cs => K cs h := by
  unfold drawEFsP
  rw [mE_seq]
  refine (mE_mapM_le id (fun _ => drawBaseP) (fun _ K h hK => mE_drawBaseP_le fun c => hK c h)
    _ _ _ fun bs h => by
      rw [mE_pure]
      exact hK _ _).trans (le_of_eq ?_)
  rw [List.length_range]
  refine Eq.trans (avgList_congr _ fun l _ => ?_) (avgList_embedEF n fun cs => K cs h)
  rw [mE_pure, List.map_id]

theorem mE_drawEFP_le {K : EF → List KEv → ℚ} (hK : ∀ a h, 0 ≤ K a h) :
    mE ε drawEFP K h ≤ avg fun c : EF => K c h := by
  unfold drawEFP
  rw [mE_seq]
  refine (mE_drawEFsP_le 1 fun l h => ?_).trans (le_of_eq ?_)
  · split
    · rw [mE_pure]
      exact hK _ _
    · rw [mE_failure]
  · refine (avgList_succ 0 _).trans ((avgList_zero _).trans (congrArg avg (funext fun c => ?_)))
    show mE ε (pure c) K h = K c h
    exact mE_pure c

/-- **An index is uniform** below `2 ^ bits`. -/
theorem mE_drawIndexP {bits : ℕ} (hb : bits ≤ 32) {K : ℕ → List KEv → ℚ} :
    mE ε (do pure ((← drawU32P) % 2 ^ bits) : KP ℕ) K h
      = avg fun v : Fin (2 ^ bits) => K v.val h := by
  rw [mE_seq, mE_drawU32P]
  simp only [mE_pure]
  exact avg_mod (a := 2 ^ (32 - bits)) (Nat.two_pow_pos _) (2 ^ bits) (by
    rw [← pow_add, Nat.sub_add_cancel hb]
    norm_num) fun v => K v h

/-- **Indices are uniform** below `2 ^ bits`. -/
theorem mE_drawIndicesP_le {bits : ℕ} (hb : bits ≤ 32) (n : ℕ) {K : List ℕ → List KEv → ℚ}
    (hK : ∀ a h, 0 ≤ K a h) :
    mE ε (drawIndicesP bits n) K h
      ≤ avgList n fun cs : List (Fin (2 ^ bits)) => K (cs.map fun v => v.val) h := by
  unfold drawIndicesP
  have := mE_mapM_le (ε := ε) (γ := Fin (2 ^ bits)) (fun v => v.val)
    (fun _ : ℕ => (do pure ((← drawU32P) % 2 ^ bits) : KP ℕ))
    (fun _ K h _ => (mE_drawIndexP hb).le) (List.range n) K h hK
  rwa [List.length_range] at this

/-! ## Messages and the proof of work -/

/-- **Elements of the proof**: the group ends, and what follows starts a new one. -/
theorem mE_readBaseP_succ {n : ℕ} {K : List F → List KEv → ℚ}
    (hK : ∀ values : List F, values.length = n + 1 → K values (h ++ [KEv.read values]) ≤ ε) :
    mE ε (readBaseP (n + 1)) K h = 0 := by
  simp only [readBaseP, mE]
  exact ite_eq_left hK

/-- The mean of what a single number gives. -/
theorem avg_fin_zero {b : ℕ} (hb : 0 < b) (c : ℚ) :
    avg (fun v : Fin b => if v.val = 0 then c else 0) = c / b := by
  unfold avg
  rw [Fintype.card_fin, Finset.sum_eq_single (⟨0, hb⟩ : Fin b) (fun v _ hv =>
    ite_eq_right fun h0 => hv (Fin.ext h0)) fun h0 => absurd (Finset.mem_univ _) h0]
  rfl

/-- **A proof of work**: the nonce is a message, and the group after it escapes with the fraction
of the numbers that pass, times what the rest does. -/
theorem mE_checkPowP {bits : ℕ} (hb : bits ≠ 0) (hb32 : bits ≤ 32) {K : Unit → List KEv → ℚ}
    {c : ℚ} (hcε : c / 2 ^ bits ≤ ε) (hK : ∀ h', h <+: h' → K () h' ≤ c) :
    mE ε (checkPowP bits) K h = 0 := by
  unfold checkPowP
  rw [ite_eq_right hb, mE_seq]
  refine mE_readBaseP_succ (n := 0) fun values _ => ?_
  rw [mE_seq, mE_drawU32P]
  refine le_trans (avg_mono (g := fun u : Fin 4294967296 =>
    if u.val % 2 ^ bits = 0 then c else 0) fun u => ?_) (le_trans (le_of_eq ?_) hcε)
  · show mE ε (needP (u.val % 2 ^ bits == 0)) K _ ≤ if u.val % 2 ^ bits = 0 then c else 0
    rw [mE_needP]
    by_cases hp : u.val % 2 ^ bits = 0
    · rw [ite_eq_left hp, ite_eq_left (by simpa using hp)]
      exact hK _ (List.prefix_append h _)
    · rw [ite_eq_right hp, ite_eq_right (by simpa using hp)]
  · refine (avg_mod (a := 2 ^ (32 - bits)) (Nat.two_pow_pos _) (2 ^ bits) (by
      rw [← pow_add, Nat.sub_add_cancel hb32]
      norm_num) fun v => if v = 0 then c else 0).trans ?_
    rw [avg_fin_zero (Nat.two_pow_pos _), Nat.cast_pow, Nat.cast_ofNat]

end ZkLeanVM.Terminal
