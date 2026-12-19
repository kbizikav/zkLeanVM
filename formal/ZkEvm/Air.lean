module

public import ZkEvm.Util
public import ZkEvm.Inline

@[expose] public section

/-!
# Grouped lookups and AIR constraints

The compiler hoists array checks out of the lookup loops. Each proof identifies
the checked lengths in the caller's locals before analyzing the corresponding
block of the optimized Yul.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- The checks moved out of the first grouped lookup loop. They cover the largest index
of beta (15) and all the helper coefficients, through index 20 of the flat row. -/
theorem fractions_bounds_spec (henv : env.self.funs = funs) {l : List Word} (hl : 27 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, l'.length = l.length → (∀ i, i < 25 → l'.getD i 0 = l.getD i 0) →
      15 < (m.load (l.getD 16 0)).toNat → 20 < (m.load (l.getD 3 0)).toNat →
      8 ≤ (l.getD 24 0).toNat → Q .next l' m) :
    SExecs R env (((yesAt fun_fractions.body 8).drop 6).take 5) l m Q := by
  yul_run using henv
  all_goals
    refine fun_inBounds_spec fun h1 => ?_
    yul_run using henv
    refine fun_inBounds_spec fun h2 => ?_
    yul_run using henv
    yul_locals
    subst_vars
    simp only [bool_eq_zero, bool_ne_zero, decide_eq_false_iff_not, decide_eq_true_iff,
      BitVec.lt_def, Nat.not_lt] at *
    refine h _ (by simp) (fun i hi => ?_) (by assumption) h2 (by assumption)
    simp (disch := omega) only [getD_set_ne]

def lookupBeta (m : Machine) (kind beta : Word) : Word :=
  if kind = 0 then m.load (beta + 32#256) else m.load (beta + 416#256)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- The first two lookup kinds choose beta[0] or beta[12] for the scalar step, then read
beta[15] for the last term. Their length checks occur before either read. -/
theorem fractions_beta_spec (henv : env.self.funs = funs)
    {l : List Word} (hl : 35 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, 15 < (m.load (l.getD 16 0)).toNat →
      20 < (m.load (l.getD 3 0)).toNat → 8 ≤ (l.getD 24 0).toNat →
      (1#256 <<< (l.getD 1 0).toNat).toNat < 2130706433 →
      l'.getD 30 0 = lookupBeta m (l.getD 0 0) (l.getD 16 0) →
      l'.getD 32 0 = scalarW (1#256 <<< (l.getD 1 0).toNat).toNat (l'.getD 30 0) →
      l'.getD 33 0 = mulW (l'.getD 30 0) (l.getD 17 0) →
      l'.getD 34 0 = m.load (l.getD 16 0 + 512#256) → Q .next l' m) :
    SExecs R env (((yesAt fun_fractions.body 8).drop 6).take 15) l m Q := by
  refine SExecs.append (a := ((yesAt fun_fractions.body 8).drop 6).take 5)
    (b := ((yesAt fun_fractions.body 8).drop 11).take 10) ?_
  refine fractions_bounds_spec henv (by omega) fun l1 hlen hkeep hβ hf hbad => ?_
  rw [andThen_next]
  yul_run using henv
  all_goals
    refine fun_mulPacked_spec ?_
    intro term hterm
    yul_run using henv
    yul_locals
    rename_i k hk _ _ sw ix hix val scalar step last hsw hcase _ hval hscalar hlt hstep _ hlast
    rw [hkeep 0 (by decide)] at hk
    rw [hkeep 1 (by decide)] at hscalar
    rw [hkeep 16 (by decide)] at hval hlast
    rw [hkeep 17 (by decide)] at hterm
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not, BitVec.lt_def, hscalar] at hlt
    rw [hsw, hk] at hcase
    have hlookup : val = lookupBeta m (l.getD 0 0) (l.getD 16 0) := by
      rw [hval, hix, lookupBeta]
      simp only [show (0#256 : Word) = 0 by rfl, bool_ne_zero, bool_eq_zero, decide_eq_true_iff, decide_eq_false_iff_not,
        not_not] at hcase
      first
      | rw [ite_eq_right hcase, BitVec.add_assoc]; rfl
      | rw [ite_eq_left hcase, BitVec.add_assoc]; rfl
    refine h _ hβ hf hbad hlt ?_ ?_ ?_ ?_
    · yul_locals
      exact hlookup
    · yul_locals
      rw [← hscalar]
      exact hstep
    · yul_locals
      exact hterm
    · yul_locals
      exact hlast

/-- AIR dispatch first branches on the table kind, then on which lookup the table serves. -/
def airDispatch : List Stmt :=
  yesAt (loopAt (yesAt (yesAt Constraints.main 1) 0) 81) 12

def airBeta (m : Machine) : Word :=
  m.load (((m.load 320#256 + 27#256) &&& (~~~31#256)) + 672#256)

set_option maxRecDepth 4096 in
/-- A single check covers the execution row's flat, shifted and beta arrays. -/
theorem execution_bounds_spec (henv : env.self.funs = funs) {l : List Word} (hl : 329 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, l'.length = l.length → (∀ j, j < 326 → l'.getD j 0 = l.getD j 0) →
      l'.getD 326 0 = airBeta m → 19 < (m.load (m.load 640#256)).toNat → 1 < (m.load (m.load 608#256)).toNat →
      15 < (m.load (airBeta m)).toNat → Q .next l' m) :
    SExecs R env ((noAt airDispatch 13).take 6) l m Q := by
  yul_run using henv
  all_goals
    refine fun_inBounds_spec fun h1 => ?_
    yul_run using henv
    yul_locals
    subst_vars
    simp only [bool_eq_zero, bool_ne_zero, decide_eq_false_iff_not, decide_eq_true_iff,
      BitVec.lt_def, Nat.not_lt] at *
    first | omega | refine h _ ?_ (fun j hj => ?_) ?_ (by assumption) (by assumption) h1
  all_goals yul_locals
  rfl

set_option maxRecDepth 4096 in
/-- A single check covers the quintic row's flat, shifted and beta arrays. -/
theorem quintic_bounds_spec (henv : env.self.funs = funs) {l : List Word} (hl : 255 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l', 28 < (m.load (m.load 640#256)).toNat → 12 < (m.load (m.load 608#256)).toNat →
      15 < (m.load (airBeta m)).toNat → Q .next l' m) :
    SExecs R env ((noAt (yesAt airDispatch 13) 2).take 6) l m Q := by
  yul_run using henv
  all_goals
    refine fun_inBounds_spec fun h1 => ?_
    yul_run using henv
    yul_locals
    subst_vars
    simp only [bool_eq_zero, bool_ne_zero, decide_eq_false_iff_not, decide_eq_true_iff,
      BitVec.lt_def, Nat.not_lt] at *
    first | omega | exact h _ (by assumption) (by assumption) h1

def hashAir : List Stmt := yesAt (yesAt airDispatch 13) 2

set_option maxRecDepth 4096 in
/-- Hash rows permit a short last block, with the length test performed modulo 2^256. -/
theorem hash_bounds_spec (henv : env.self.funs = funs) {l : List Word} (hl : 45 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l', 15 < (m.load (airBeta m)).toNat →
      (109 < (m.load (m.load 640#256)).toNat ∨
        58 ≤ (m.load (m.load 640#256)).toNat ∧ (m.load (m.load 640#256)).toNat < 78) →
      Q .next l' m) :
    SExecs R env (hashAir.take 4) l m Q := by
  yul_run using henv
  all_goals
    refine fun_inBounds_spec fun h1 => ?_
    yul_run using henv
    yul_locals
    subst_vars
    simp only [bool_eq_zero, bool_ne_zero, decide_eq_false_iff_not, decide_eq_true_iff,
      BitVec.lt_def, Nat.not_lt] at *
  · rename_i hb _
    refine h _ hb (Or.inr ?_)
    rw [BitVec.toNat_add, BitVec.toNat_not, show (57#256).toNat = 57 from rfl,
      show (20#256).toNat = 20 from rfl] at h1
    omega
  · rename_i hb _
    exact h _ hb (Or.inl h1)
  · exact absurd rfl h1

/-- The hash AIR copies sixteen consecutive elements to its fixed-size state. The addresses
of both arrays live in spilled variables in the contract's memory. -/
def copyHashState (m : Machine) : ℕ → Machine
  | 0 => m
  | i + 1 =>
    let prev := copyHashState m i
    let j := BitVec.ofNat 256 i
    prev.store (prev.load 448#256 + j <<< 5)
      (prev.load (prev.load 640#256 + (10#256 + j) <<< 5 + 32#256))

set_option maxRecDepth 4096 in
theorem copyHashState_spec {l : List Word} (hl : 78 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l', Q .next l' (copyHashState m 16)) :
    SExecs R env ((hashAir.drop 196).take 2) l m Q := by
  yul_run
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ i : ℕ, i ≤ 16 ∧ 78 ≤ l'.length ∧
      l'.getD 77 0 = BitVec.ofNat 256 i ∧ m' = copyHashState m i) ?_ ?_
  · subst_vars
    exact ⟨0, Nat.zero_le _, by simpa, getD_set_self hl, rfl⟩
  rintro l' m' ⟨i, hi, hl', hget, rfl⟩
  have hiN : (BitVec.ofNat 256 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  yul_run
  · rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, hget, hiN,
      show (16#256).toNat = 16 by rfl] at hz
    rw [show i = 16 by omega]
    exact h _
  · rename_i hlt _ _ _ _ j hj
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, hget, hiN,
      show (16#256).toNat = 16 by rfl] at hlt
    subst j
    rw [hget, ← BitVec.ofNat_add]
    exact fun _ => ⟨i + 1, hlt, by simpa, getD_set_self hl', rfl⟩

/-- Reducing degree `k` adds its coefficient at `k - 5` and subtracts it at `k - 3`.
The loop starts at 8, so each access lies within the nine-word product. -/
def reduceQuintic (m : Machine) (p : Word) : ℕ → Machine
  | 0 => m
  | i + 1 =>
    let prev := reduceQuintic m p i
    let t := prev.load (p + BitVec.ofNat 256 (8 - i) <<< 5)
    let lo := p + BitVec.ofNat 256 (3 - i) <<< 5
    let hi := p + BitVec.ofNat 256 (5 - i) <<< 5
    let mid := prev.store lo (addW (prev.load lo) t)
    mid.store hi (subW (mid.load hi) t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem reduceQuintic_spec (henv : env.self.funs = funs) {l : List Word} (hl : 48 ≤ l.length)
    {Q : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, l'.length = l.length →
      (∀ j, j < 44 → l'.getD j 0 = l.getD j 0) →
      Q .next l' (reduceQuintic m (l.getD 4 0) 4)) :
    SExecs R env ((fun_quinticProduct.body.drop 57).take 2) l m Q := by
  yul_run using henv
  refine SExecs.loop ?_
  refine STurns.inv (fun l' m' => ∃ i : ℕ, i ≤ 4 ∧ l'.length = l.length ∧
      (∀ j, j < 44 → l'.getD j 0 = l.getD j 0) ∧ l'.getD 44 0 = BitVec.ofNat 256 (8 - i) ∧
      m' = reduceQuintic m (l.getD 4 0) i) ?_ ?_
  · subst_vars
    exact ⟨0, Nat.zero_le _, by simp, fun j hj => getD_set_ne (by omega), getD_set_self (by omega), rfl⟩
  rintro l' m' ⟨i, hi, hl', hkeep, hidx, rfl⟩
  have hptr := hkeep 4 (by decide)
  yul_run using henv
  · rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not,
      not_not, BitVec.lt_def, hidx, BitVec.toNat_ofNat, show (5#256).toNat = 5 by rfl] at hz
    rw [show i = 4 by omega]
    exact h _ hl' hkeep
  refine usr_addLanes_c_spec ?_
  rw [one_one]
  yul_run using henv
  refine usr_subLanes_d_spec ?_
  rw [one_one]
  yul_run using henv
  yul_locals
  rename_i hz _ t ht lo hi' j hlo _ _ hhi _ _ hj
  rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    hidx, BitVec.toNat_ofNat, show (5#256).toNat = 5 by rfl] at hz
  have hi4 : i < 4 := by omega
  rw [hptr, hidx] at hlo hhi ht
  rw [hidx] at hj
  have h5 : BitVec.ofNat 256 (8 - i) + ~~~4#256 = BitVec.ofNat 256 (3 - i) := by
    interval_cases i <;> rfl
  have h3 : BitVec.ofNat 256 (8 - i) + ~~~2#256 = BitVec.ofNat 256 (5 - i) := by
    interval_cases i <;> rfl
  have h1 : BitVec.ofNat 256 (8 - i) + ~~~0#256 = BitVec.ofNat 256 (8 - (i + 1)) := by
    interval_cases i <;> rfl
  rw [h5] at hlo
  rw [h3] at hhi
  rw [h1] at hj
  subst t lo hi'
  refine fun _ => ⟨i + 1, hi4, hl', fun j hj => ?_, hj, rfl⟩
  simp (disch := omega) only [getD_set_ne]
  exact hkeep j hj

end ZkEvm
