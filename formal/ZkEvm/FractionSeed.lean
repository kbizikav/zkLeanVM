module

public import ZkEvm.FractionPoint

@[expose] public section

/-! Initialization of the rolling address term in the low sections. -/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkStatement.Verifier ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}


def lowWeight (bs : List EF) (kind : Word) := bs.getD (if kind = 0 then 0 else 12) 0

def lowOffset (bs : List EF) (kind : Word) :=
  if kind = 0 then bs.getD 15 0 else bs.getD 15 0 + bs.getD 15 0

def lowTerm (bs : List EF) (kind : Word) (height : ℕ) (address : EF) (i : ℕ) :=
  lowWeight bs kind * (address + const (i * 2 ^ height))

theorem lowTerm_next (bs : List EF) (kind : Word) (height : ℕ) (address : EF) (i : ℕ) :
    lowTerm bs kind height address i + const (2 ^ height) * lowWeight bs kind =
      lowTerm bs kind height address (i + 1) := by
  simp only [lowTerm, const_cast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem low_scalar {height : Word} (hh : height.toNat < 256)
    (ok : Evm.bool (Evm.bool (1#256 <<< height.toNat < 2130706433#256) = 0) = 0) (x : EF) :
    scalarW (1#256 <<< height.toNat).toNat (packed x) = packed (const (2 ^ height.toNat) * x) := by
  have he : (1#256 <<< height.toNat).toNat = 2 ^ height.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#256 : Word).toNat = 1 from rfl,
      one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hh)]
  rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
    BitVec.lt_def] at ok
  have hit : (1#256 <<< height.toNat).toNat = (natToF (2 ^ height.toNat)).val := by
    rw [he] at ok ⊢
    exact (Nat.mod_eq_of_lt ok).symm
  rw [hit, scalarW_packed]
  rfl


set_option maxRecDepth 8000 in
private theorem low_weight {l : List Word} (hl : 71 ≤ l.length)
    {bs : List EF} (hb : 16 ≤ bs.length) (beta : Arr m (l.getD 16 0) (bs.map packed))
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, 71 ≤ l'.length → (∀ i, i < 27 → l'.getD i 0 = l.getD i 0) →
      l'.getD 27 0 = Evm.bool (l.getD 0 0 = 0) →
      l'.getD 30 0 = packed (lowWeight bs (l.getD 0 0)) → K .next l' m) :
    SExecs R env ((lowPart.drop 11).take 5) l m K := by
  yul_run
  all_goals
    yul_locals
    subst_vars
    refine h _ (by simpa only [List.length_set] using hl) (fun i hi => ?_) ?_ ?_
  all_goals yul_locals
  · rename_i branch _
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero', decide_eq_false_iff_not] at branch
    rw [lowWeight, ite_eq_right branch]
    exact (beta.2.2 12 (by rw [List.length_map]; omega)).trans (getD_map_packed (by omega))
  · rename_i branch _
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero', decide_eq_false_iff_not,
      not_not] at branch
    rw [lowWeight, ite_eq_left branch]
    exact (beta.2.2 0 (by rw [List.length_map]; omega)).trans (getD_map_packed (by omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 700000 in
private theorem low_delta (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {weight address : EF} (hh : (l.getD 1 0).toNat < 256)
    (pt : l.getD 17 0 = packed address) (b : l.getD 30 0 = packed weight)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, 71 ≤ l'.length → (∀ i, i < 31 → l'.getD i 0 = l.getD i 0) →
      l'.getD 32 0 = packed (const (2 ^ (l.getD 1 0).toNat) * weight) →
      l'.getD 33 0 = packed (weight * address) → K .next l' m) :
    SExecs R env ((lowPart.drop 16).take 4) l m K := by
  yul_run using henv
  refine fun_mulPacked_spec ?_
  rw [one_one]
  yul_run
  yul_locals
  rename_i x hx y z safe hy hz
  change y = scalarW x.toNat (l.getD 30 0) at hy
  subst x
  rw [b, low_scalar hh safe] at hy
  rw [b, pt, mulW_packed] at hz
  refine h _ (by simpa only [List.length_set] using hl) (fun i hi => ?_) ?_ ?_
  all_goals yul_locals
  · exact hy
  · exact hz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem low_seed (henv : env.self.funs = funs) {l : List Word} (hl : 71 ≤ l.length)
    {bs : List EF} {kind height : Word} {address : EF}
    (ck : l.getD 0 0 = kind) (ch : l.getD 1 0 = height) (hk : kind < 2#256)
    (hh : height.toNat < 256) (hb : 16 ≤ bs.length)
    (beta : Arr m (l.getD 16 0) (bs.map packed)) (pt : l.getD 17 0 = packed address)
    {K : Flow → List Word → Machine → Prop}
    (h : ∀ l' : List Word, 71 ≤ l'.length → (∀ i, i < 17 → l'.getD i 0 = l.getD i 0) →
      l'.getD 27 0 = Evm.bool (kind = 0) →
      l'.getD 32 0 = packed (const (2 ^ height.toNat) * lowWeight bs kind) →
      l'.getD 33 0 = packed (lowTerm bs kind height.toNat address 0) →
      l'.getD 34 0 = packed (lowOffset bs kind) → K .next l' m) :
    SExecs R env ((lowPart.drop 11).take 11) l m K := by
  refine SExecs.append (a := (lowPart.drop 11).take 5) (b := (lowPart.drop 16).take 6) ?_
  refine low_weight hl hb beta fun u hu eq₁ zero weight => ?_
  rw [andThen_next]
  refine SExecs.append (a := (lowPart.drop 16).take 4) (b := (lowPart.drop 20).take 2) ?_
  refine low_delta henv hu (by rw [eq₁ _ (by decide), ch]; exact hh)
    ((eq₁ _ (by decide)).trans pt) weight fun v hv eq₂ step init => ?_
  rw [andThen_next]
  have keep : ∀ i, i < 27 → v.getD i 0 = l.getD i 0 :=
    fun i hi => (eq₂ i (by omega)).trans (eq₁ i hi)
  rw [ck] at init step zero
  rw [eq₁ 1 (by decide), ch] at step
  have last : m.load (v.getD 16 0 + 512#256) = packed (bs.getD 15 0) := by
    rw [keep _ (by decide)]
    exact beta.at (j := 15) (by omega)
  have first : v.getD 27 0 = Evm.bool (kind = 0) := (eq₂ 27 (by decide)).trans zero
  have starting : v.getD 33 0 = packed (lowTerm bs kind height.toNat address 0) := by
    simpa [lowTerm, const_cast] using init
  yul_run using henv
  all_goals try (refine fun_add_b_spec ?_; rw [one_one]; yul_run)
  all_goals
    yul_locals
    refine h _ (by simpa only [List.length_set] using hv) (fun i hi => ?_) ?_ ?_ ?_ ?_
  all_goals yul_locals
  all_goals try exact keep _ (by omega)
  all_goals try assumption
  · rename_i x hx y one hy
    rw [keep _ (by decide), ck, bool_ne_zero, decide_eq_true_iff] at one
    rw [hy, hx, last, addW_packed, lowOffset, one, ite_eq_right (by decide)]
  · rename_i x hx other
    rw [keep _ (by decide), ck, bool_eq_zero, decide_eq_false_iff_not] at other
    have eq : kind = 0 := by
      rw [BitVec.lt_def, show (2#256 : Word).toNat = 2 from rfl] at hk
      have ne : kind.toNat ≠ 1 := fun e => other (BitVec.eq_of_toNat_eq e)
      exact BitVec.eq_of_toNat_eq (show kind.toNat = 0 by omega)
    rw [hx, last, lowOffset, ite_eq_left eq]

end ZkEvm
