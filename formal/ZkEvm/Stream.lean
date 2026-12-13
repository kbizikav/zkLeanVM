module

public import ZkEvm.Transcript
public import Batteries.Control.Lemmas

@[expose] public section

/-!
# The contracts' transcript library on the challenger

`LeanVmTranscript` holds a pointer to the challenger's state and reads it at each call. What a
caller holds in the memory apart from the challenger (`Held`: here that pointer) it keeps over
the challenger's functions, and so `sample` is five elements drawn one after the other, an
extension element in the contracts' form (`fun_sample_spec`), and `duplex` is the Lean
verifier's `absorbZeros` (`fun_duplex_spec`).

The four contracts are compiled apart, and where the compiler inlined differently a function
has two forms (`fun_sample_b`, `fun_duplex_b`, and `fun_sampleBase_b` with the draw of four bytes
inlined): both are proved, `sample` once for the two by the function it calls (`sampleCode`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- Bytes a caller of the transcript's functions holds: below the free pointer, and apart from
the state, its buffer and the free pointer. -/
def Held (m : Machine) (ch : Word) (lo hi : Nat) : Prop :=
  hi ≤ free m ∧ ∀ i, lo ≤ i → i < hi →
    ¬(ch.toNat ≤ i ∧ i < ch.toNat + 128) ∧ ¬(64 ≤ i ∧ i < 96) ∧ ¬inBuf m ch i

/-- They are held, and the same, after the transcript's functions. -/
theorem Held.step {m m' : Machine} {ch : Word} {lo hi : Nat} (hh : Held m ch lo hi)
    (hs : Step m m' ch) :
    Held m' ch lo hi ∧ ∀ i, lo ≤ i → i < hi → m'.byte i = m.byte i := by
  refine ⟨⟨hh.1.trans hs.free, fun i h1 h2 => ?_⟩, fun i h1 h2 => ?_⟩
  · obtain ⟨a, b, c⟩ := hh.2 i h1 h2
    refine ⟨a, b, fun hb => ?_⟩
    rcases hs.moved i hb with h | h
    · exact c h
    · have := hh.1; omega
  · obtain ⟨a, b, c⟩ := hh.2 i h1 h2
    exact hs.kept i (lt_of_lt_of_le h2 hh.1) a b c

/-- A word held is read the same after. -/
theorem Held.load {m m' : Machine} {ch p : Word} (hh : Held m ch p.toNat (p.toNat + 32))
    (hs : Step m m' ch) : m'.load p = m.load p :=
  load_kept fun i h1 h2 => (hh.step hs).2 i h1 h2

theorem runK_failure {α : Type} (s : KState) : runK (failure : KM Id α) s = none := by
  simp only [runK, StateT.run_failure, OptionT.run_failure]
  rfl

theorem drawBaseFuel_mono : ∀ (fuel : Nat) (s : KState) (r : F × KState),
    runK (drawBaseFuel khash fuel) s = some r → runK (drawBaseFuel khash (fuel + 1)) s = some r
  | 0, s, r, h => by rw [drawBaseFuel, runK_failure] at h; exact absurd h (by simp)
  | fuel + 1, s, r, h => by
    rw [runK_drawBaseFuel_succ] at h ⊢
    cases hd : runK (drawU32 khash) s with
    | none => rw [hd] at h; exact absurd h (by simp)
    | some p =>
      rw [hd] at h
      show (if p.1 % 2 ^ 31 < P then _ else _) = _
      change (if p.1 % 2 ^ 31 < P then _ else _) = _ at h
      by_cases hp : p.1 % 2 ^ 31 < P
      · rw [ite_eq_left hp] at h ⊢; exact h
      · rw [ite_eq_right hp] at h ⊢; exact drawBaseFuel_mono fuel p.2 r h

theorem drawBaseFuel_le {fuel fuel' : Nat} (hle : fuel ≤ fuel') {s : KState} {r : F × KState}
    (h : runK (drawBaseFuel khash fuel) s = some r) :
    runK (drawBaseFuel khash fuel') s = some r := by
  induction hle with
  | refl => exact h
  | step _ ih => exact drawBaseFuel_mono _ _ _ ih

/-- `n` elements drawn one after the other, with `fuel` for each. -/
def drawBases (fuel : Nat) : Nat → KM Id (List F)
  | 0 => pure []
  | n + 1 => do
    let xs ← drawBases fuel n
    let x ← drawBaseFuel khash fuel
    pure (xs ++ [x])

theorem runK_drawBases_succ (fuel n : Nat) (s : KState) :
    runK (drawBases fuel (n + 1)) s = (runK (drawBases fuel n) s).bind fun p =>
      (runK (drawBaseFuel khash fuel) p.2).map fun q => (p.1 ++ [q.1], q.2) := by
  rw [drawBases, runK_bind]
  congr 1

theorem drawBases_le {fuel fuel' : Nat} (hle : fuel ≤ fuel') : ∀ (n : Nat) {s : KState}
    {r : List F × KState}, runK (drawBases fuel n) s = some r →
    runK (drawBases fuel' n) s = some r
  | 0, _, _, h => h
  | n + 1, s, r, h => by
    rw [runK_drawBases_succ] at h ⊢
    cases hd : runK (drawBases fuel n) s with
    | none => rw [hd] at h; exact absurd h (by simp)
    | some p =>
      rw [hd] at h
      rw [drawBases_le hle n hd]
      change (runK (drawBaseFuel khash fuel) p.2).map _ = _ at h
      show (runK (drawBaseFuel khash fuel') p.2).map _ = _
      cases hq : runK (drawBaseFuel khash fuel) p.2 with
      | none => rw [hq] at h; exact absurd h (by simp)
      | some q => rw [hq] at h; rw [drawBaseFuel_le hle hq]; exact h

/-- Elements in 32 bits each, the first the most significant. -/
def packN (xs : List F) : ℕ := xs.foldl (fun acc x => acc * 2 ^ 32 + x.val) 0

theorem packN_snoc (xs : List F) (x : F) : packN (xs ++ [x]) = packN xs * 2 ^ 32 + x.val := by
  rw [packN, List.foldl_append]; rfl

theorem packN_lt : ∀ xs : List F, packN xs < 2 ^ (32 * xs.length) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => exact Nat.one_pos
  | append_singleton xs x ih =>
    have hx : x.val < 2 ^ 32 := lt_trans x.isLt (by decide)
    rw [packN_snoc, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one, pow_add]
    generalize 2 ^ (32 * xs.length) = T at *
    omega

theorem toNat_ofNat_small {n : ℕ} (h : n ≤ 2 ^ 32) : (BitVec.ofNat 256 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- `sample`'s code, by the function it draws an element with: the contracts differ in it. -/
def sampleCode (k : ℕ) : Fun := ⟨1, [1], 3,
    [.set [1] (.lit 0), .set [2] (.lit 0), .set [2] (.lit 0), .loop (.op .lt [(.var 2), (.lit 5)])
    [.set [2] (.op .add [(.var 2), (.lit 1)])] [.set [1] (.op .or [(.op .shl [(.lit 32), (.var 1)]),
    (.call k [(.op .mload [(.var 0)])])])], .set [1] (.op .shl [(.lit 96), (.var 1)])]⟩

/-- What is asked of the function `sample` draws with: `sampleBase`'s specification. -/
def DrawsBase (R : Array UInt8 → Prop) (env : Env) (g : Fun) : Prop :=
  ∀ (m : Machine) (self : Word) (s : KState) (Q : List Word → Machine → Prop), KRel m self s →
    (∀ m' fuel x s', runK (drawBaseFuel khash fuel) s = some (x, s') → KRel m' self s' →
      Step m m' self → Q [BitVec.ofNat 256 x.val] m') → SCall R env g [self] m Q

theorem sampleCode_spec {k : ℕ} {g : Fun} (hg : env.self.funs k = some g)
    (hbase : DrawsBase R env g) {st ch : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hch : m.load st = ch) (hr : KRel m ch s)
    (hh : Held m ch st.toNat (st.toNat + 32))
    (h : ∀ m' fuel x0 x1 x2 x3 x4 s',
      runK (drawBases fuel 5) s = some ([x0, x1, x2, x3, x4], s') → KRel m' ch s' →
      Step m m' ch → Q [packed ⟨x0, x1, x2, x3, x4⟩] m') :
    SCall R env (sampleCode k) [st] m Q := by
  refine SCall.intro ?_
  simp only [sampleCode, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (i : ℕ) (v : Word) (s1 : KState) (fuel : ℕ) (xs : List F),
      l = [st, v, BitVec.ofNat 256 i] ∧ i ≤ 5 ∧ KRel m1 (m.load st) s1 ∧ Step m m1 (m.load st) ∧
      xs.length = i ∧ runK (drawBases fuel i) s = some (xs, s1) ∧ v.toNat = packN xs)
    ⟨0, _, s, 0, [], rfl, by decide, hr, Step.refl _ _, rfl, rfl, rfl⟩ ?_
  rintro l m1 ⟨i, v, s1, fuel, xs, rfl, hi, hr1, hst1, hlen, hrun, hv⟩
  yul_run
  · yul_vars
    subst_vars
    have hz : Evm.bool (decide (BitVec.ofNat 256 xs.length < 5#256)) = 0 := by
      with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, toNat_ofNat_small (by omega)] at hz
    have h5 : xs.length = 5 := by
      have : (5#256 : Word).toNat = 5 := rfl
      omega
    rw [h5] at hrun
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, t⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at h5 <;> try omega
    have hx0 : x0.val < 2 ^ 31 := lt_trans x0.isLt (by decide)
    have hx1 : x1.val < 2 ^ 31 := lt_trans x1.isLt (by decide)
    have hx2 : x2.val < 2 ^ 31 := lt_trans x2.isLt (by decide)
    have hx3 : x3.val < 2 ^ 31 := lt_trans x3.isLt (by decide)
    have hx4 : x4.val < 2 ^ 31 := lt_trans x4.isLt (by decide)
    have hp : packN [x0, x1, x2, x3, x4] =
        ((((0 * 2 ^ 32 + x0.val) * 2 ^ 32 + x1.val) * 2 ^ 32 + x2.val) * 2 ^ 32 + x3.val) * 2 ^ 32 +
          x4.val := rfl
    have e : (v <<< 96).toNat = packedNat ⟨x0, x1, x2, x3, x4⟩ := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hv, hp, packedNat]
      show _ = x0.val * 2 ^ 224 + x1.val * 2 ^ 192 + x2.val * 2 ^ 160 + x3.val * 2 ^ 128 +
        x4.val * 2 ^ 96
      omega
    rw [word_eq_ofNat e]
    exact h m1 fuel x0 x1 x2 x3 x4 s1 hrun hr1 hst1
  · refine SEval1.call hg ?_
    yul_run
    yul_vars
    rw [Held.load hh hst1]
    refine hbase _ _ _ _ hr1 fun m2 fuel2 x s2 hrun2 hr2 hst2 => ?_
    yul_run
    yul_vars
    subst_vars
    have hlt : Evm.bool (decide (BitVec.ofNat 256 xs.length < 5#256)) ≠ 0 := by
      with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, toNat_ofNat_small (by omega)] at hlt
    have hlt' : xs.length < 5 := hlt
    have hx : x.val < 2 ^ 32 := lt_trans x.isLt (by decide)
    have hp := packN_lt xs
    have hT : 2 ^ (32 * xs.length) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by omega)
    intro _
    refine ⟨xs.length + 1, _, s2, max fuel fuel2, xs ++ [x], by rw [BitVec.ofNat_add], by omega,
      hr2, hst1.trans hst2, by rw [List.length_append]; rfl, ?_, ?_⟩
    · rw [runK_drawBases_succ, drawBases_le (le_max_left _ _) _ hrun]
      show (runK (drawBaseFuel khash (max fuel fuel2)) s1).map _ = _
      rw [drawBaseFuel_le (le_max_right _ _) hrun2]
      rfl
    · rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hv, toNat_ofNat_small (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mul_comm, or_disj 32 _ _ hx, packN_snoc]
      omega

/-- `sample`: five elements drawn, an extension element in the contracts' form. -/
theorem fun_sample_spec (henv : env.self.funs = funs) {st ch : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hch : m.load st = ch) (hr : KRel m ch s)
    (hh : Held m ch st.toNat (st.toNat + 32))
    (h : ∀ m' fuel x0 x1 x2 x3 x4 s',
      runK (drawBases fuel 5) s = some ([x0, x1, x2, x3, x4], s') → KRel m' ch s' →
      Step m m' ch → Q [packed ⟨x0, x1, x2, x3, x4⟩] m') :
    SCall R env fun_sample [st] m Q :=
  sampleCode_spec (k := 61) (congrFun henv _)
    (fun _ _ _ _ hr h => fun_sampleBase_spec henv hr h) hch hr hh h

/-- `sample`, as the other contracts have it. -/
theorem fun_sample_b_spec (henv : env.self.funs = funs) {st ch : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hch : m.load st = ch) (hr : KRel m ch s)
    (hh : Held m ch st.toNat (st.toNat + 32))
    (h : ∀ m' fuel x0 x1 x2 x3 x4 s',
      runK (drawBases fuel 5) s = some ([x0, x1, x2, x3, x4], s') → KRel m' ch s' →
      Step m m' ch → Q [packed ⟨x0, x1, x2, x3, x4⟩] m') :
    SCall R env fun_sample_b [st] m Q :=
  sampleCode_spec (k := 88) (congrFun henv _)
    (fun _ _ _ _ hr h => fun_sampleBase_b_spec henv hr h) hch hr hh h

/-- The Lean verifier's state after an element is absorbed. -/
def absorbed (x : F) (s : KState) : KState :=
  { s with input := s.input ++ leBytes x, remaining := 0 }

/-- A word whose first four bytes are an element's, stored past the bytes absorbed in a buffer
grown to hold it: the element absorbed. -/
theorem absorb_word {m m1 : Machine} {ch : Word} {s : KState} (hr : KRel m ch s) {W : Word}
    {x : F} (hb : (bytesOfWord W).take 4 = leBytes x)
    (hG : (m.load (ch + 32#256) + 32#256).toNat ≤ 2 ^ 40 →
      Grown m m1 ch (m.load (ch + 32#256) + 32#256) s.input (wordOfBytes s.output)
        (BitVec.ofNat 256 s.remaining))
    (t1 : tooFar (m1.load ch + m.load (ch + 32#256) + 32#256) 32 = false) :
    KRel (((m1.store (m1.load ch + m.load (ch + 32#256) + 32#256) W).store (ch + 32#256)
      (m.load (ch + 32#256) + 4#256)).store (ch + 96#256) 0#256) ch (absorbed x s) ∧
    Step m (((m1.store (m1.load ch + m.load (ch + 32#256) + 32#256) W).store (ch + 32#256)
      (m.load (ch + 32#256) + 4#256)).store (ch + 96#256) 0#256) ch := by
  have hlen := hr.chal.len
  have htop := hr.chal.top
  have l32 : (m.load (ch + 32#256) + 32#256).toNat = s.input.length + 32 := by
    rw [toNat_addLit (by omega), hlen]
  have hG' := hG (by rw [l32]; omega)
  have hcap := hG'.cap
  have htop1 := hG'.chal.top
  rw [l32] at hcap
  have ad : (m1.load ch + m.load (ch + 32#256) + 32#256).toNat =
      (m1.load ch).toNat + s.input.length + 32 := by
    have e1 : (m1.load ch + m.load (ch + 32#256)).toNat = (m1.load ch).toNat + s.input.length := by
      rw [BitVec.toNat_add, hlen]; exact Nat.mod_eq_of_lt (by omega)
    rw [toNat_addLit (by omega), e1]
  have t1' := tooFar32 t1
  obtain ⟨hC, hS⟩ := append_word W (k := 4) (by decide) hG'.chal rfl hlen hcap (by omega)
  rw [hb] at hC
  exact ⟨⟨hC, rfl, Nat.zero_le _, fun h0 => absurd rfl h0⟩, hG'.step.trans hS⟩

theorem zero_bytes : (bytesOfWord 0#256).take 4 = leBytes 0 := by decide

theorem runK_absorbZeros (s : KState) :
    runK absorbZeros s = some ((), (absorbed 0)^[8] s) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, absorbed,
    List.append_assoc]
  rfl

/-- `duplex` absorbs eight zeros: the Lean verifier's `absorbZeros`. -/
theorem fun_duplex_spec (henv : env.self.funs = funs) {st ch : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hch : m.load st = ch) (hr : KRel m ch s)
    (hh : Held m ch st.toNat (st.toNat + 32))
    (h : ∀ m' s', runK absorbZeros s = some ((), s') → KRel m' ch s' → Step m m' ch → Q [] m') :
    SCall R env fun_duplex [st] m Q := by
  refine SCall.intro ?_
  simp only [fun_duplex, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (i : ℕ) (v2 v3 v4 v5 v6 : Word),
      l = [st, BitVec.ofNat 256 i, v2, v3, v4, v5, v6] ∧ i ≤ 8 ∧
      KRel m1 (m.load st) ((absorbed 0)^[i] s) ∧ Step m m1 (m.load st))
    ⟨0, _, _, _, _, _, rfl, by decide, hr, Step.refl _ _⟩ ?_
  rintro l m1 ⟨i, v2, v3, v4, v5, v6, rfl, hi, hr1, hst1⟩
  have c8 : (8#256 : Word).toNat = 8 := rfl
  yul_run using henv
  · yul_vars
    have hz : Evm.bool (decide (BitVec.ofNat 256 i < 8#256)) = 0 := by with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, toNat_ofNat_small (by omega)] at hz
    obtain rfl : i = 8 := by omega
    exact h m1 _ (runK_absorbZeros s) hr1 hst1
  · yul_vars
    subst_vars
    have hlt : Evm.bool (decide (BitVec.ofNat 256 i < 8#256)) ≠ 0 := by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, toNat_ofNat_small (by omega)] at hlt
    rw [Held.load hh hst1]
    refine fun_ensureCapacity_spec hr1.chal fun m2 hG => ?_
    yul_run
    yul_vars
    subst_vars
    have t1 : tooFar (m2.load (m.load st) + m1.load (m.load st + 32#256) + 32#256) 32 = false := by
      with_reducible assumption
    obtain ⟨hK, hS⟩ := absorb_word hr1 zero_bytes hG t1
    refine fun _ => ⟨i + 1, _, _, _, _, _, by rw [BitVec.ofNat_add], by omega, ?_, hst1.trans hS⟩
    rw [Function.iterate_succ_apply']
    exact hK

/-- `duplex`, as the other contracts have it. -/
theorem fun_duplex_b_spec (henv : env.self.funs = funs) {st ch : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hch : m.load st = ch) (hr : KRel m ch s)
    (hh : Held m ch st.toNat (st.toNat + 32))
    (h : ∀ m' s', runK absorbZeros s = some ((), s') → KRel m' ch s' → Step m m' ch → Q [] m') :
    SCall R env fun_duplex_b [st] m Q := by
  refine SCall.intro ?_
  simp only [fun_duplex_b, Nat.reduceSub, List.reduceReplicate, List.cons_append,
    List.nil_append]
  yul_run using henv
  yul_vars
  subst_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (i : ℕ) (v2 v3 v4 v5 v6 v7 : Word),
      l = [st, BitVec.ofNat 256 i, v2, v3, v4, v5, v6, v7] ∧ i ≤ 8 ∧
      KRel m1 (m.load st) ((absorbed 0)^[i] s) ∧ Step m m1 (m.load st))
    ⟨0, _, _, _, _, _, _, rfl, by decide, hr, Step.refl _ _⟩ ?_
  rintro l m1 ⟨i, v2, v3, v4, v5, v6, v7, rfl, hi, hr1, hst1⟩
  have c8 : (8#256 : Word).toNat = 8 := rfl
  yul_run using henv
  · yul_vars
    have hz : Evm.bool (decide (BitVec.ofNat 256 i < 8#256)) = 0 := by with_reducible assumption
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, toNat_ofNat_small (by omega)] at hz
    obtain rfl : i = 8 := by omega
    exact h m1 _ (runK_absorbZeros s) hr1 hst1
  · yul_vars
    subst_vars
    have hlt : Evm.bool (decide (BitVec.ofNat 256 i < 8#256)) ≠ 0 := by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, toNat_ofNat_small (by omega)] at hlt
    rw [Held.load hh hst1]
    refine fun_ensureCapacity_spec hr1.chal fun m2 hG => ?_
    yul_run
    yul_vars
    subst_vars
    have t1 : tooFar (m2.load (m.load st) + m1.load (m.load st + 32#256) + 32#256) 32 = false := by
      with_reducible assumption
    obtain ⟨hK, hS⟩ := absorb_word hr1 zero_bytes hG t1
    refine fun _ => ⟨i + 1, _, _, _, _, _, _, by rw [BitVec.ofNat_add], by omega, ?_, hst1.trans hS⟩
    rw [Function.iterate_succ_apply']
    exact hK

end ZkEvm
