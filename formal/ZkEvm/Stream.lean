module

public import ZkEvm.Transcript
public import Batteries.Control.Lemmas

@[expose] public section

/-!
# The contracts' transcript library on the challenger

The caller's memory (`Held`) survives a change to the challenger. The draw helpers below
describe the verifier's repeated sampling. The optimized code's batch reads are proved in
`ZkEvm.Sampling`.

The compiler emits both a transcript wrapper (`fun_duplex`) and a direct call on the
challenger (`fun_appendWord8`). Both absorb eight zeros with the verifier's `absorbZeros` effect.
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

/-- The Lean verifier's state after an element is absorbed. -/
def absorbed (x : F) (s : KState) : KState :=
  { s with input := s.input ++ leBytes x, remaining := 0 }


theorem runK_absorbZeros (s : KState) :
    runK absorbZeros s = some ((), (absorbed 0)^[8] s) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, absorbed,
    List.append_assoc]
  rfl


/-! ## The input buffer -/

/-- Bytes written past those absorbed, in a buffer that has room for them: they are absorbed. -/
theorem append_bytes {m m' : Machine} {self : Word} {input : List UInt8} (bs : List UInt8)
    {out idx out' idx' : Word} (hc : Chal m self input out idx)
    (hcap : input.length + bs.length ≤ (m.load (m.load self)).toNat)
    (htop : (m.load self).toNat + 32 + input.length + bs.length ≤ 2 ^ 32)
    (hnew : readBytes m'.memory ((m.load self).toNat + 32 + input.length) bs.length = bs)
    (hlen : (m'.load (self + 32#256)).toNat = input.length + bs.length)
    (hout : m'.load (self + 64#256) = out') (hidx : m'.load (self + 96#256) = idx')
    (kept : ∀ i, ¬((m.load self).toNat + 32 + input.length ≤ i ∧
        i < (m.load self).toNat + 32 + (m.load (m.load self)).toNat) →
      ¬(self.toNat + 32 ≤ i ∧ i < self.toNat + 128) → m'.byte i = m.byte i) :
    Chal m' self (input ++ bs) out' idx' ∧ Step m m' self := by
  have hlo := hc.lo
  have hhi := hc.hi
  have hF : free m < 2 ^ 256 := (m.load 64#256).isLt
  have c64 := c64
  have hbuf := hc.buf
  have hcap0 := hc.cap
  have e0 : m'.load self = m.load self :=
    load_kept fun i h1 h2 => kept i (by omega) (by omega)
  have e2 : m'.load (m.load self) = m.load (m.load self) :=
    load_kept fun i h1 h2 => kept i (by omega) (by omega)
  have ef : free m' = free m := by
    show (m'.load 64#256).toNat = (m.load 64#256).toNat
    rw [load_kept fun i h1 h2 => kept i (by omega) (by omega)]
  refine ⟨⟨hlo, by omega, ?_, hout, hidx, ?_, ?_, ?_, ?_⟩, ⟨by omega, ?_, ?_⟩⟩
  · rw [hlen, List.length_append]
  · rw [e0, e2, List.length_append]; exact hcap
  · rw [e0, List.length_append, readBytes_add]
    refine congrArg₂ (· ++ ·) ?_ hnew
    exact (Machine.read_congr fun i hi => kept _ (by omega) (by omega)).trans hc.bytes
  · rw [e0, List.length_append]; omega
  · rw [e0, e2, ef]; exact hbuf
  · intro i hi hs hf hb
    exact kept i (fun h => hb ⟨by omega, h.2⟩) (by omega)
  · exact fun i hi => moved_of_kept (fun j hj => kept j (by omega) (by omega)) i hi |> Or.inl


/-- Eight successive four-byte appends use two overlapping writes. The first clears the
last 28 bytes beyond the new input, which is why 60 bytes of capacity are required. -/
def write8 (m : Machine) (ch len w : Word) : Machine :=
  (((m.store (m.load ch + len + 60#256) 0#256).store (m.load ch + len + 32#256) w).store
    (ch + 32#256) (len + 32#256)).store (ch + 96#256) 0#256

theorem write8_spec {m' : Machine} {ch : Word} {s : KState} (w : Word)
    (hr : KRel m ch s) (hc : Chal m' ch s.input (wordOfBytes s.output) (BitVec.ofNat 256 s.remaining))
    (hs : Step m m' ch)
    (hcap : (m.load (ch + 32#256) + 60#256).toNat ≤ (m'.load (m'.load ch)).toNat)
    (tdst : tooFar (m'.load ch + m.load (ch + 32#256) + 32#256) 32 = false) :
    KRel (write8 m' ch (m.load (ch + 32#256)) w) ch
      { s with input := s.input ++ bytesOfWord w, remaining := 0 } ∧
    Step m (write8 m' ch (m.load (ch + 32#256)) w) ch := by
  have hlen := hr.chal.len
  have htop := hr.chal.top
  have htop' := hc.top
  have hbuf := hc.buf
  have hhi := hc.hi
  have hF : free m' < 2 ^ 256 := (m'.load 64#256).isLt
  have ad := tooFar32 tdst
  generalize m.load (ch + 32#256) = len at hlen ad hcap ⊢
  rw [toNat_addLit (by omega), hlen] at hcap
  have a32 : (ch + 32#256).toNat = ch.toNat + 32 := toNat_addLit (by omega)
  have a64 : (ch + 64#256).toNat = ch.toNat + 64 := toNat_addLit (by omega)
  have a96 : (ch + 96#256).toNat = ch.toNat + 96 := toNat_addLit (by omega)
  have a : (m'.load ch + len).toNat = (m'.load ch).toNat + s.input.length := by
    rw [BitVec.toNat_add, hlen, Nat.mod_eq_of_lt (by omega)]
  have a1 : (m'.load ch + len + 32#256).toNat = (m'.load ch).toNat + 32 + s.input.length := by
    rw [toNat_addLit (by omega), a]; omega
  have a2 : (m'.load ch + len + 60#256).toNat = (m'.load ch).toNat + 60 + s.input.length := by
    rw [toNat_addLit (by omega), a]; omega
  have hl := bytesOfWord_length w
  unfold write8
  refine (fun r => ?_) (append_bytes (bytesOfWord w) hc (by omega) (by omega)
    (m' := (((m'.store (m'.load ch + len + 60#256) 0#256).store
      (m'.load ch + len + 32#256) w).store (ch + 32#256) (len + 32#256)).store
      (ch + 96#256) 0#256)
    ?_ ?_ (out' := wordOfBytes s.output) ?_ (idx' := 0#256) (Machine.load_store _ _ _) ?_)
  · exact ⟨⟨r.1, rfl, Nat.zero_le _, fun h0 => absurd rfl h0⟩, hs.trans r.2⟩
  · rw [hl, ← a1]
    refine Eq.trans (Machine.read_congr fun i hi => ?_)
      (Machine.read_store (m'.store (m'.load ch + len + 60#256) 0#256) (m'.load ch + len + 32#256) w)
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store, toNat_addLit (by omega), hlen, hl]
  · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega), hc.block]
  · intro i hi hc'
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]

theorem append8_bound {ch : Word} {s : KState} (hr : KRel m ch s) :
    (m.load (ch + 32#256) + 32#256).toNat ≤ 2 ^ 40 ∧
    (m.load (ch + 32#256) + 60#256).toNat ≤ 2 ^ 40 ∧
    Evm.bool (decide (Evm.bool (decide
      (m.load (ch + 32#256) + 60#256 < m.load (ch + 32#256) + 32#256)) = 0)) ≠ 0 := by
  have hlen := hr.chal.len
  have htop := hr.chal.top
  rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
    toNat_addLit (by omega), toNat_addLit (by omega)]
  omega

theorem append8_capacity {n cap : Word} (h : 0 = Evm.bool (decide (cap < n))) :
    n.toNat ≤ cap.toNat := by
  symm at h
  rwa [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at h

/-- The compiler inlines the two guarded grow calls with distinct local numbers at
the two zero-append sites and at the digest site. -/
macro "yul_append8 " henv:ident hr:ident w:term:max finish:ident : tactic => `(tactic| (
  have bounds := append8_bound $hr
  yul_run using $henv
  all_goals yul_vars
  all_goals subst_vars
  · refine fun_ensureCapacity_spec (KRel.chal $hr) fun m1 hg => ?_
    have h1 := hg bounds.1
    yul_run using $henv
    yul_vars
    refine fun_ensureCapacity_spec h1.chal fun m2 hg' => ?_
    have h2 := hg' bounds.2.1
    yul_run
    yul_vars
    subst_vars
    obtain ⟨hk, hs⟩ := write8_spec $w $hr h2.chal (h1.step.trans h2.step) h2.cap
      (by with_reducible assumption)
    exact $finish _ hk hs
  · obtain ⟨hk, hs⟩ := write8_spec $w $hr (KRel.chal $hr) (Step.refl _ _)
      (append8_capacity (by with_reducible assumption)) (by with_reducible assumption)
    exact $finish _ hk hs
  · exact absurd (by with_reducible assumption) bounds.2.2
  · have hz : Evm.bool (decide ((0 : Word) = 0)) = 0 := by with_reducible assumption
    exact absurd hz (by decide)))

theorem absorbZeros_word (s : KState) :
    runK absorbZeros s = some ((), { s with input := s.input ++ bytesOfWord 0#256, remaining := 0 }) := by
  rw [runK_absorbZeros]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, absorbed,
    List.append_assoc]
  rfl

/-- The transcript wrapper reads its challenger pointer once, before the two writes. -/
theorem fun_duplex_spec (henv : env.self.funs = funs) {st : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m (m.load st) s)
    (h : ∀ m' s', runK absorbZeros s = some ((), s') → KRel m' (m.load st) s' →
      Step m m' (m.load st) → Q [] m') :
    SCall R env fun_duplex [st] m Q := by
  refine SCall.intro ?_
  simp only [fun_duplex, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  have finish := fun m' => h m' _ (absorbZeros_word s)
  yul_append8 henv hr 0#256 finish

/-- The other call sites pass the challenger itself to `appendWord8`. -/
theorem fun_appendWord8_spec (henv : env.self.funs = funs) {ch : Word} {s : KState}
    {Q : List Word → Machine → Prop} (hr : KRel m ch s)
    (h : ∀ m' s', runK absorbZeros s = some ((), s') → KRel m' ch s' → Step m m' ch → Q [] m') :
    SCall R env fun_appendWord8 [ch] m Q := by
  refine SCall.intro ?_
  simp only [fun_appendWord8, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  have finish := fun m' => h m' _ (absorbZeros_word s)
  yul_append8 henv hr 0#256 finish

end ZkEvm
