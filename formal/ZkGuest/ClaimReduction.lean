module

public import ZkGuest.Dot
public import ZkGuest.Replay

@[expose] public section

/-!
# Reducing bytecode claims

The two reductions use the same three loops. They absorb all but the
last claim, collect the values, and evaluate the equality polynomials
at the point drawn by the quadratic sumcheck.
-/

namespace ZkGuest.ClaimReduction

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Guest
open ZkLeanVM.Chain

variable (m : Memory)

/-- The index is slot 2. The bound may itself be the last argument. -/
structure Scan where
  stride : F
  bound : F
  item : F → F → F → F → Prop

namespace Scan

variable (s : Scan)

def Exit (fp : F) : Prop := cell m (fp + 2) = cell m (fp + s.bound)

def Body (fp : F) : Prop :=
  let next := cell m (fp + s.stride)
  s.item (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5)) ∧
  cell m (next + 2) = cell m (fp + 2) + 1 ∧
  cell m (next + 3) = cell m (fp + 3) ∧ cell m (next + 4) = cell m (fp + 4) ∧
  cell m (next + 5) = cell m (fp + 5) ∧ cell m (next + s.bound) = cell m (fp + s.bound)

def Spec (fp : F) : Prop :=
  cell m (fp + 2) = 0 → ∀ i < (cell m (fp + s.bound)).val,
    s.item (natToF i) (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5))

theorem exit_z {fp t u v w : F} (h0 : cell m (fp + 2) = t + cell m (fp + s.bound))
    (h1 : u = t * v) (h2 : 1 = w + u) (h3 : 0 = w * t) (hz : u = 0) : Exit m s fp :=
  eq_of_test h0 h1 h2 h3 hz

theorem body_o {fp next : F}
    (item : s.item (cell m (fp + 2)) (cell m (fp + 3)) (cell m (fp + 4)) (cell m (fp + 5)))
    (hn : next = cell m (fp + 2) + 1)
    (hi : cell m (cell m (fp + s.stride) + 2) = next)
    (ha : cell m (cell m (fp + s.stride) + 3) = cell m (fp + 3))
    (hb : cell m (cell m (fp + s.stride) + 4) = cell m (fp + 4))
    (hc : cell m (cell m (fp + s.stride) + 5) = cell m (fp + 5))
    (hl : cell m (cell m (fp + s.stride) + s.bound) = cell m (fp + s.bound)) :
    Body m s fp := ⟨item, hi.trans hn, ha, hb, hc, hl⟩

theorem spec {fp : F} (h : ∃ k,
    (∀ j < k, Body m s ((fun p => cell m (p + s.stride))^[j] fp)) ∧
      Exit m s ((fun p => cell m (p + s.stride))^[k] fp)) : Spec m s fp := by
  obtain ⟨k, fr, rfl, hn, hb, he⟩ := frames h
  simp only [Body, hn] at hb
  intro hz i hi
  have count := iter_count (f := fun j => cell m (fr j + 2)) (k := k)
    (fun j hj => (hb j hj).2.1)
  have fixed (a : F) := @iter_const F (fun j => cell m (fr j + a)) k
  have bound := fixed s.bound (fun j hj => (hb j hj).2.2.2.2.2)
  have hk : i < k := by
    unfold Exit at he
    rw [← bound k le_rfl, ← he, count k le_rfl, hz, zero_add] at hi
    exact lt_of_lt_of_le hi (Nat.mod_le k P)
  have v := (hb i hk).1
  rw [count i hk.le, hz, zero_add, fixed 3 (fun j hj => (hb j hj).2.2.1) i hk.le,
    fixed 4 (fun j hj => (hb j hj).2.2.2.1) i hk.le,
    fixed 5 (fun j hj => (hb j hj).2.2.2.2.1) i hk.le] at v
  exact v

end Scan

def values (n : ℕ) (stride : F) : Scan :=
  ⟨stride, 5, fun i dest ptrs _ =>
    ef m (dest + 5 * i) = ef m (cell m (ptrs + i) + natToF (5 * n)) * ef m 32⟩

def weights (n : ℕ) (stride : F) : Scan :=
  ⟨stride, 6, fun i ptrs ch dest =>
    ef m (dest + 5 * i) = extVal m .eq false (cell m (ptrs + i)) ch 0 n⟩

theorem powers_prefix {a b : F} {k t : ℕ} (h : k ≤ t) (hp : Powers m t a b) :
    Powers m k a b := fun j hj => hp j (lt_of_lt_of_le hj h)

theorem dot {fp : F} {k : ℕ} (hk : k ≤ 4) (hc : cell m (fp + 5) = natToF k)
    (h : DotEE.Spec m fp) :
    ef m (cell m (fp + 4)) = dotSum m false (cell m (fp + 2)) (cell m (fp + 3)) k := by
  obtain ⟨i, hi, he, hv⟩ := h
  obtain rfl := natToF_inj (a := i) (b := k) (by unfold P; omega) (by unfold P; omega)
    (he.symm.trans hc)
  exact hv

private theorem weighted {a b x : F} {k : ℕ} (f : ℕ → EF)
    (hf : ∀ i < k, ef m (a + natToF (5 * i)) = f i) (hp : Powers m k x b) :
    dotSum m false a b k = evalUnivariate ((List.range k).map f) (ef m x) := by
  rw [← dotProduct_powers _ _ k (by simp), Verifier.dotProduct, powers, sum_eq,
    List.zipWith_map, List.zipWith_self]
  apply congrArg List.sum
  refine List.map_congr_left fun i hi => ?_
  have h := List.mem_range.mp hi
  simp only [Nat.zero_add, extA, Bool.false_eq_true, ↓reduceIte, ExtensionOp.term,
    hf i h, hp i h, EF_pow_eq]
  exact mul_comm _ _

private theorem equality {n : ℕ} (hn : 0 < n) {a b : F} :
    extVal m .eq false a b 0 n = eqPoly (efs m a n) (efs m b n) := by
  rw [extVal_eq m false a b n 0 hn, eqPoly, efs, efs, prod_eq, List.zipWith_map,
    List.zipWith_self]
  apply congrArg List.prod
  refine List.map_congr_left fun i _ => ?_
  simp only [Nat.zero_add, extA, Bool.false_eq_true, ↓reduceIte, ExtensionOp.term]
  ring

variable (π : List F → List F)

/-- The final call retains both halves. Before it only the first eight
cells of each output need to have been copied by the guest. -/
private theorem split_absorb {k l : ℕ} {xs : List F} (st ys : List F)
    (hx : xs.length = 8 * k) :
    absorb π (k + (l + 1)) st (xs ++ ys) =
      absorb π (l + 1) (absorbHalf π k (st.take 8) xs) ys := by
  induction k generalizing xs st with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp hx
    rw [Nat.zero_add, List.nil_append, absorbHalf, absorb, absorb, List.take_take]
    rfl
  | succ k ih =>
    have ht : (xs ++ ys).take 8 = xs.take 8 := List.take_append_of_le_length (by omega)
    rw [Nat.succ_add, absorb, ht, List.drop_append_of_le_length (by omega),
      ih _ (by rw [List.length_drop]; omega), List.take_take, absorbHalf]
    rfl

def Prefix (k : ℕ) (start data last : F) : Prop :=
  cells m last 8 = absorbHalf π k (cells m start 8) (cells m data (8 * k))

theorem first {a b c : F} (h : Pos π m a b c true none true) : Prefix m π 1 a b c := by
  rw [Prefix, absorbHalf, absorbHalf, Nat.mul_one, List.take_of_length_le (length_cells m b 8).le]
  exact pos_half π m h

theorem Prefix.more {k : ℕ} {a b c x y z : F}
    (prev : Prefix m π k a b c) (h : Pos π m x y z true none true)
    (hx : x = c) (hy : y = b + natToF (8 * k)) : Prefix m π (k + 1) a b z := by
  subst x y
  rw [Prefix, absorbHalf_add, Nat.mul_succ, cells_add, take_cells_append, drop_cells_append,
    ← show cells m c 8 = _ from prev]
  exact first m π h

theorem Prefix.full {k : ℕ} {a b c x y z : F}
    (prev : Prefix m π k a b c) (h : Pos π m x y z false none true)
    (hx : cells m x 8 = cells m c 8) (hy : y = b + natToF (8 * k)) :
    cells m z 16 = absorb π (k + 1) (cells m a 8) (cells m b (8 * (k + 1))) := by
  subst y
  rw [Nat.mul_succ, cells_add, split_absorb π (l := 0) _ _ (length_cells _ _ _),
    List.take_of_length_le (by rw [length_cells] : (cells m a 8).length ≤ 8),
    ← show cells m c 8 = _ from prev, ← hx, absorb, absorb,
    List.take_of_length_le (length_cells m x 8).le,
    List.take_of_length_le (length_cells m (b + natToF (8 * k)) 8).le]
  exact pos_full π m h

def padding (n : ℕ) := (8 - 5 * (n + 1) % 8) % 8

theorem padded {b : F} {n t : ℕ} (ht : 5 * (n + 1) + padding n = 8 * t)
    (hz : cells m (b + natToF (5 * (n + 1))) (padding n) = List.replicate (padding n) 0) :
    flatClaim (claimAt m b n) = cells m b (8 * t) := by
  rw [flatClaim_claimAt, ← ht, cells_add, hz]
  rfl

def hashes (n t : ℕ) (stride : F) : Scan :=
  ⟨stride, 6, fun i ptrs _ buf =>
    cells m (cell m (buf + i + 1)) 8 = absorbHalf π t (cells m (cell m (buf + i)) 8)
      (flatClaim (claimAt m (cell m (ptrs + i)) n))⟩

def inputs (n : ℕ) (ptrs : F) (k : ℕ) : List BClaim :=
  (List.range k).map fun i => claimAt m (cell m (ptrs + natToF i)) n

private theorem inputs_succ (n : ℕ) (ptrs : F) (k : ℕ) :
    inputs m n ptrs (k + 1) =
      inputs m n ptrs k ++ [claimAt m (cell m (ptrs + natToF k)) n] := by
  rw [inputs, List.range_succ, List.map_append, List.map_singleton]
  rfl

private theorem input_length {n t : ℕ} (ht : 5 * (n + 1) + padding n = 8 * t)
    (ptrs : F) (k : ℕ) :
    ((inputs m n ptrs k).flatMap flatClaim).length = 8 * (k * t) := by
  induction k with
  | zero => simp [inputs]
  | succ k ih =>
    rw [inputs_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      flatClaim_length (n := n) (by simp [claimAt, efs]), Nat.succ_mul k t, Nat.mul_add 8, ← ht]
    rfl

/-- The step uses the big-endian tag "PCR1". A lift reduces claims on
the very same program, so the program's capacity alone cannot select it. -/
def domain (masked : Bool) : F := if masked then 1346589233 else 1

def ivFor (masked : Bool) (cap : List F) : List F :=
  cap.modifyHead (· + domain masked)

theorem domains_ne {cap : List F} (len : cap.length = 8) : ivFor true cap ≠ ivFor false cap := by
  cases cap with
  | nil => contradiction
  | cons x xs =>
    intro h
    exact (by decide : domain true ≠ domain false) (add_left_cancel (List.cons.inj h).1)

structure Start where
  iv : List F
  nonce : Fin 7 → F

/-- The private nonce is the seven hint cells immediately after the count.
The public reductions constrain all seven cells to zero. -/
def startAt (masked : Bool) (fp : F) (cap : List F) : Start :=
  ⟨ivFor masked cap, if masked then fun i => cell m (fp + (360 + natToF i.val)) else fun _ => 0⟩

def Start.block (s : Start) (k : ℕ) := natToF k :: List.ofFn s.nonce

theorem Start.block_length (s : Start) (k : ℕ) : (s.block k).length = 8 := by
  simp [Start.block]

/-- Even an all-zero nonce cannot put a masked reduction in the public domain. -/
theorem first_input_ne (m m' : Memory) (fp gp : F) (j k : ℕ) {cap : List F}
    (hc : cap.length = 8) :
    (startAt m true fp cap).iv ++ (startAt m true fp cap).block j ≠
      (startAt m' false gp cap).iv ++ (startAt m' false gp cap).block k := by
  intro he
  exact domains_ne hc (List.append_inj' he (by rw [Start.block_length, Start.block_length])).1

theorem public_block (m : Memory) (fp : F) (cap : List F) (n : ℕ) :
    (startAt m false fp cap).block n = natToF n :: List.replicate 7 0 := rfl

theorem step_block (m : Memory) (fp : F) (cap : List F) (n : ℕ) :
    (startAt m true fp cap).block n =
      natToF n :: List.ofFn (fun i : Fin 7 => cell m (fp + (360 + natToF i.val))) := rfl

def initial (masked : Bool) (fp : F) : Start :=
  startAt m masked fp (cells m (cell m (fp + 5)) 8)

def Seed (fs : F) (s : Start) (cs : List BClaim) : Prop :=
  let bytes := cs.flatMap flatClaim
  cells m fs 16 = absorb π (bytes.length / 8 + 1) s.iv (s.block cs.length ++ bytes)

private theorem seed {n t k : ℕ} {ptrs buf fs : F} {s : Start}
    (hiv : s.iv.length = 8) (ht : 5 * (n + 1) + padding n = 8 * (t + 1))
    (start : cells m (cell m buf) 8 = (π (s.iv ++ s.block (k + 1))).take 8)
    (step : ∀ i < k, cells m (cell m (buf + natToF i + 1)) 8 =
      absorbHalf π (t + 1) (cells m (cell m (buf + natToF i)) 8)
        (flatClaim (claimAt m (cell m (ptrs + natToF i)) n)))
    (last : cells m fs 16 = absorb π (t + 1) (cells m (cell m (buf + natToF k)) 8)
      (flatClaim (claimAt m (cell m (ptrs + natToF k)) n))) :
    Seed m π fs s (inputs m n ptrs (k + 1)) := by
  have pre : ∀ j ≤ k, cells m (cell m (buf + natToF j)) 8 =
      absorbHalf π (j * (t + 1)) (cells m (cell m buf) 8) ((inputs m n ptrs j).flatMap flatClaim) := by
    intro j hj
    induction j with
    | zero => rw [Nat.zero_mul, absorbHalf, natToF_zero, add_zero]
    | succ j ih =>
      rw [← natToF_succ, ← add_assoc, step j hj, inputs_succ, List.flatMap_append,
        List.flatMap_singleton, Nat.succ_mul, absorbHalf_add π (j * (t + 1)),
        List.take_left' (input_length m ht _ _), List.drop_left' (input_length m ht _ _),
        ← ih (by omega)]
  have len : (inputs m n ptrs (k + 1)).length = k + 1 := by simp [inputs]
  unfold Seed
  dsimp only
  rw [len, input_length m ht, Nat.mul_div_cancel_left _ (by decide), absorb,
    List.take_of_length_le hiv.le, List.take_left' (s.block_length (k + 1)),
    List.drop_left' (s.block_length (k + 1)), inputs_succ,
    List.flatMap_append, List.flatMap_singleton, Nat.succ_mul, split_absorb π _ _ (input_length m ht _ _),
    List.take_take, show min 8 16 = 8 from rfl, ← start, ← pre k le_rfl, last]

/-- The state address is retained so a log can be checked against this
particular call, including the transcript pointer stored just after it. -/
def Computed (n : ℕ) (fs : F) (s : Start) (cs : List BClaim) (out : BClaim) : Prop :=
  n < P ∧ cs.length ≤ 4 ∧ (∀ c ∈ cs, c.1.length = n) ∧ Seed m π fs s cs ∧
  ∃ target new final ch,
    Summed m (Round π m 2) (natToF n) fs target new final ch ∧
    ef m target = evalUnivariate (cs.map Prod.snd) (ef m (fs + 8)) ∧
    out.1 = efs m ch n ∧
    ef m final = out.2 * claimsWeight (ef m (fs + 8)) (cs.map Prod.fst) out.1

def Spec (n : ℕ) (offset : F) (masked : Bool) (fp : F) : Prop :=
  Computed m π n (fp + offset) (initial m masked fp)
    (inputs m n (cell m (fp + 2)) (cell m (fp + 3)).val) (claimAt m (cell m (fp + 4)) n)

theorem Computed.checked {key : Reduction.Key} {E : Edges} {fs : F} {s : Start}
    {cs : List BClaim} {out : BClaim}
    (h : Computed m π key.n fs s cs out) (hi : s.iv = List.ofFn key.iv)
    (start : Logged π E ((cs.flatMap flatClaim).length / 8 + 1) s.iv
      (s.block cs.length ++ cs.flatMap flatClaim))
    (loop : Logged π E (2 * key.n) (cells m fs 16)
      (cells m (cell m (fs + 16)) (16 * key.n))) : key.Checked E cs out := by
  obtain ⟨hn, hc, hw, hs, _, _, _, _, hround, ht, hp, hv⟩ := h
  unfold Seed at hs
  rw [hi] at hs start
  exact hround.checked ⟨cs, s.nonce, hc, hw⟩ (Nat.mod_eq_of_lt hn) start hs loop ht hp hv

theorem of (n : ℕ) (offset : F) (masked : Bool) {fp : F} (_ : Ones m) (h32 : ef m 32 = 1)
    (K : ℕ) (hlo : 2 ≤ K) (hhi : K ≤ 4) (harg : cell m (fp + 3) = natToF K)
    (t : ℕ) (hn : 0 < n ∧ n < P) (ht : 5 * (n + 1) + padding n = 8 * (t + 1))
    {buf pred pow vs ws target new final ch weight : F}
    (start : cells m (cell m buf) 8 =
      (π ((initial m masked fp).iv ++ (initial m masked fp).block K)).take 8)
    (hp : cell m (fp + 3) = pred + 1)
    (step : ∀ i < pred.val, cells m (cell m (buf + natToF i + 1)) 8 =
      absorbHalf π (t + 1) (cells m (cell m (buf + natToF i)) 8)
        (flatClaim (claimAt m (cell m (cell m (fp + 2) + natToF i)) n)))
    (last : cells m (fp + offset) 16 = absorb π (t + 1) (cells m (cell m (buf + pred)) 8)
      (flatClaim (claimAt m (cell m (cell m (fp + 2) + pred)) n)))
    (powers : Powers m K (fp + offset + 8) pow)
    (vals : ∀ i < (cell m (fp + 3)).val, ef m (vs + 5 * natToF i) =
      ef m (cell m (cell m (fp + 2) + natToF i) + natToF (5 * n)) * ef m 32)
    (firstDot : ef m target = dotSum m false vs pow K)
    (rounds : Summed m (Round π m 2) (natToF n) (fp + offset) target new final ch)
    (eqs : ∀ i < (cell m (fp + 3)).val, ef m (ws + 5 * natToF i) =
      extVal m .eq false (cell m (cell m (fp + 2) + natToF i)) ch 0 n)
    (secondDot : ef m weight = dotSum m false ws pow K)
    (point : efs m (cell m (fp + 4)) n = efs m ch n)
    (result : ef m final = ef m weight * ef m (cell m (fp + 4) + natToF (5 * n))) :
    Spec m π n offset masked fp := by
  have len : (cell m (fp + 3)).val = K := by
    rw [harg]; exact Nat.mod_eq_of_lt (by unfold P; omega)
  unfold Spec
  rw [len] at vals eqs ⊢
  refine ⟨hn.2, by simpa [inputs], ?_, ?_, target, new, final, ch, rounds, ?_, point, ?_⟩
  · intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp [claimAt, efs]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
    have he : pred = natToF k :=
      add_right_cancel (hp.symm.trans (harg.trans (natToF_succ k).symm))
    subst pred
    rw [show (natToF k).val = k from Nat.mod_eq_of_lt (by unfold P; omega)] at step
    refine seed m π ?_ ht start step last
    simp [initial, startAt, ivFor, length_cells]
  · rw [firstDot, inputs, List.map_map]
    apply weighted m _ _ powers
    intro i hi
    rw [natToF_mul 5 i, show natToF 5 = 5 from rfl, vals i hi, h32, mul_one]
    rfl
  · rw [result, mul_comm, secondDot, claimsWeight, inputs, List.map_map, List.map_map]
    congr 1
    apply weighted m _ _ powers
    intro i hi
    rw [natToF_mul 5 i, show natToF 5 = 5 from rfl, eqs i hi, equality m hn.1]
    simp only [Function.comp_apply, claimAt, point]

end ZkGuest.ClaimReduction
