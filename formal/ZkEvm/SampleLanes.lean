module

public import ZkEvm.Stream

@[expose] public section

/-!
# Packed transcript sampling

The optimized loop consumes up to five 32-bit candidates from the current digest. A
successful batch advances by all of them. A failed batch retries the first candidate
alone, so a rejection still advances the cursor by exactly four bytes.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-- Draws one after the other are one run of draws. -/
theorem drawBases_add {fuel a : Nat} {s s1 : KState} {xs : List F}
    (h1 : runK (drawBases fuel a) s = some (xs, s1)) : ∀ (b : Nat) {ys : List F} {s2 : KState},
    runK (drawBases fuel b) s1 = some (ys, s2) →
    runK (drawBases fuel (a + b)) s = some (xs ++ ys, s2)
  | 0, ys, s2, h => by
    obtain ⟨rfl, rfl⟩ : [] = ys ∧ s1 = s2 := by
      simpa only [drawBases, runK_pure, Option.some.injEq, Prod.mk.injEq] using h
    rw [List.append_nil]
    exact h1
  | b + 1, ys, s2, h => by
    rw [runK_drawBases_succ] at h
    show runK (drawBases fuel (a + b + 1)) s = _
    rw [runK_drawBases_succ]
    cases hd : runK (drawBases fuel b) s1 with
    | none => rw [hd] at h; exact absurd h (by simp)
    | some p =>
      rw [hd] at h
      rw [drawBases_add h1 b hd]
      change (runK (drawBaseFuel khash fuel) p.2).map _ = _ at h
      show (runK (drawBaseFuel khash fuel) p.2).map _ = _
      cases hq : runK (drawBaseFuel khash fuel) p.2 with
      | none => rw [hq] at h; exact absurd h (by simp)
      | some q =>
        rw [hq] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
        exact ⟨by rw [← h.1, List.append_assoc], h.2⟩

theorem drawBases_one {fuel : Nat} {s t : KState} {x : F}
    (h : runK (drawBaseFuel khash fuel) s = some (x, t)) :
    runK (drawBases fuel 1) s = some ([x], t) := by
  rw [runK_drawBases_succ]
  change (runK (drawBaseFuel khash fuel) s).map _ = _
  rw [h]
  rfl

theorem drawBases_split {fuel a : Nat} {s : KState} :
    ∀ (b : Nat) {zs : List F} {t : KState}, runK (drawBases fuel (a + b)) s = some (zs, t) →
    ∃ xs ys u, runK (drawBases fuel a) s = some (xs, u) ∧
      runK (drawBases fuel b) u = some (ys, t) ∧ zs = xs ++ ys
  | 0, zs, t, h => ⟨zs, [], t, h, rfl, by rw [List.append_nil]⟩
  | b + 1, zs, t, h => by
    change runK (drawBases fuel (a + b + 1)) s = _ at h
    rw [runK_drawBases_succ] at h
    cases hp : runK (drawBases fuel (a + b)) s with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some p =>
      obtain ⟨xs, ys, u, hx, hy, he⟩ := drawBases_split b hp
      rw [hp] at h
      change (runK (drawBaseFuel khash fuel) p.2).map _ = _ at h
      cases hq : runK (drawBaseFuel khash fuel) p.2 with
      | none => rw [hq] at h; exact absurd h (by simp)
      | some q =>
        rw [hq] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        refine ⟨xs, ys ++ [q.1], u, hx, ?_, by rw [← h.1, he, List.append_assoc]⟩
        rw [runK_drawBases_succ, hy]
        change (runK (drawBaseFuel khash fuel) p.2).map _ = _
        rw [hq, ← h.2]
        rfl

/-- Only the first coefficient may already have used part of its retry budget. -/
def Remaining (s : KState) (r : Word) (n : Nat) (ys : List F) (u : KState) : Prop :=
  ∃ xs zs v, runK (drawBases (2^20 - r.toNat) (min 1 n)) s = some (xs, v) ∧
    runK (drawBases (2^20) (n-1)) v = some (zs, u) ∧ ys = xs ++ zs

theorem Remaining.full {s u : KState} {n : Nat} {ys : List F} :
    Remaining s 0 n ys u ↔ runK (drawBases (2^20) n) s = some (ys, u) := by
  have eq : min 1 n + (n-1) = n := by omega
  constructor
  · rintro ⟨xs, zs, v, hx, hz, rfl⟩
    change runK (drawBases (2^20) (min 1 n)) s = _ at hx
    simpa only [eq] using drawBases_add hx _ hz
  intro h
  rw [← eq] at h
  exact drawBases_split _ h

theorem Remaining.first {s t u : KState} {r r' : Word} {n : Nat} {ys : List F}
    (hn : 0 < n) (h : Remaining t r' n ys u)
    (transfer : ∀ x v, runK (drawBaseFuel khash (2^20 - r'.toNat)) t = some (x, v) →
      runK (drawBaseFuel khash (2^20 - r.toNat)) s = some (x, v)) : Remaining s r n ys u := by
  obtain ⟨xs, zs, v, hx, hz, rfl⟩ := h
  refine ⟨xs, zs, v, ?_, hz, rfl⟩
  rw [Nat.min_eq_left hn] at hx ⊢
  rw [runK_drawBases_succ] at hx
  change (runK (drawBaseFuel khash (2^20 - r'.toNat)) t).map _ = _ at hx
  obtain ⟨⟨x, w⟩, hd, he⟩ := Option.map_eq_some_iff.mp hx
  cases he
  exact drawBases_one (transfer x w hd)

theorem Remaining.prepend {s t u : KState} {r : Word} {n k : Nat} {xs ys : List F}
    (hr : r.toNat < 2^20) (hn : 0 < n) (h : runK (drawBases 1 n) s = some (xs, t))
    (rest : Remaining t 0 k ys u) : Remaining s r (n + k) (xs ++ ys) u := by
  rw [Remaining.full] at rest
  rw [show n = 1 + (n-1) by omega] at h
  obtain ⟨first, tail, v, hf, ht, rfl⟩ := drawBases_split (n-1) h
  refine ⟨first, tail ++ ys, v, ?_, ?_, List.append_assoc ..⟩
  · rw [Nat.min_eq_left (by omega)]
    exact drawBases_le (by omega) _ hf
  rw [show n+k-1 = n-1+k by omega]
  exact drawBases_add (drawBases_le (by decide) _ ht) _ rest

theorem packN_append (xs ys : List F) :
    packN (xs ++ ys) = packN xs * 2 ^ (32 * ys.length) + packN ys := by
  induction ys using List.reverseRecOn with
  | nil => simp [packN]
  | append_singleton ys y ih =>
    rw [← List.append_assoc, packN_snoc, packN_snoc, ih, List.length_append,
      List.length_singleton, Nat.mul_add, Nat.mul_one, pow_add]
    ring

/-- The counter starts again at zero after every accepted coefficient. -/
structure SampleProgress (result : List F → KState → Prop) (t : KState)
    (acc pending rejected : Word) : Prop where
  limit : rejected.toNat < 2^20
  draws : ∃ xs : List F, acc.toNat = packN xs.reverse ∧ xs.length + pending.toNat = 5 ∧
    ∀ ys u, Remaining t rejected pending.toNat ys u → result (xs ++ ys) u

def sampleResult (s : KState) (xs : List F) (u : KState) : Prop :=
  runK (drawBases (2^20) 5) s = some (xs, u)

theorem SampleProgress.init (s : KState) : SampleProgress (sampleResult s) s 0 5 0 :=
  ⟨by decide, [], rfl, rfl, fun _ _ h => Remaining.full.mp h⟩

/-- Starting with four packed lanes leaves precisely one scalar draw. -/
def lastResult (s : KState) (x0 x1 x2 x3 : F) (xs : List F) (u : KState) : Prop :=
  ∃ x, xs = [x0, x1, x2, x3, x] ∧ runK (drawBase khash) s = some (x, u)

def firstFour (x0 x1 x2 x3 : F) : Word :=
  BitVec.ofNat 256 (packN [x3, x2, x1, x0])

theorem SampleProgress.last (s : KState) (x0 x1 x2 x3 : F) :
    SampleProgress (lastResult s x0 x1 x2 x3) s (firstFour x0 x1 x2 x3) 1 0 := by
  refine ⟨by decide, [x0, x1, x2, x3], ?_, rfl, fun ys u h => ?_⟩
  · have hlt : packN [x3, x2, x1, x0] < 2 ^ 128 := packN_lt _
    rw [firstFour, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  · have hd := Remaining.full.mp h
    change runK (drawBases (2^20) 1) s = _ at hd
    rw [runK_drawBases_succ] at hd
    change (runK (drawBase khash) s).map _ = _ at hd
    obtain ⟨⟨x, v⟩, hx, he⟩ := Option.map_eq_some_iff.mp hd
    cases he
    exact ⟨x, rfl, hx⟩

variable {s t u : KState} {acc pending rejected : Word} {result : List F → KState → Prop}

theorem SampleProgress.small (hp : SampleProgress result t acc pending rejected) :
    pending.toNat ≤ 5 := by
  obtain ⟨xs, -, hl, -⟩ := hp.draws
  omega

theorem SampleProgress.next (hp : SampleProgress result t acc pending rejected)
    (hn : pending ≠ 0) {r : Word} (limit : r.toNat < 2^20)
    (first : ∀ x v, runK (drawBaseFuel khash (2^20 - r.toNat)) u = some (x, v) →
      runK (drawBaseFuel khash (2^20 - rejected.toNat)) t = some (x, v)) :
    SampleProgress result u acc pending r := by
  obtain ⟨xs, ha, hl, h⟩ := hp.draws
  have pos : 0 < pending.toNat := Nat.pos_of_ne_zero fun e => hn (BitVec.eq_of_toNat_eq e)
  exact ⟨limit, xs, ha, hl, fun ys v hy => h ys v (Remaining.first pos hy first)⟩

theorem SampleProgress.refresh (hp : SampleProgress result t acc pending rejected)
    (hn : pending ≠ 0) (hd : runK (drawU32 khash) t = runK (drawU32 khash) u) :
    SampleProgress result u acc pending rejected := by
  refine hp.next hn hp.limit fun x v h => ?_
  have := hp.limit
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^20 - rejected.toNat ≠ 0 by omega)
  rw [he, runK_drawBaseFuel_succ] at h ⊢
  rw [hd]
  exact h

def addCandidates (acc pending chunk : Word) : Word :=
  acc ||| chunk <<< ((5#256 - pending) <<< 5).toNat

theorem SampleProgress.advance (hp : SampleProgress result t acc pending rejected) {chunk n : Word}
    {ys : List F} (pos : 0 < n.toNat) (hn : n.toNat ≤ pending.toNat) (hl : ys.length = n.toNat)
    (hc : chunk.toNat = packN ys.reverse) (hd : runK (drawBases 1 n.toNat) t = some (ys, u)) :
    SampleProgress result u (addCandidates acc pending chunk) (pending - n) 0 := by
  obtain ⟨xs, ha, hx, h⟩ := hp.draws
  have hn' : (pending - n).toNat = pending.toNat - n.toNat := by
    rw [BitVec.toNat_sub]; omega
  refine ⟨by decide, xs ++ ys, ?_, by rw [List.length_append, hn', hl]; omega, ?_⟩
  · have hs : ((5#256 - pending) <<< 5).toNat = 32 * xs.reverse.length := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, List.length_reverse]
      change ((2 ^ 256 - pending.toNat + 5) % 2 ^ 256 * 2 ^ 5) % 2 ^ 256 = _
      omega
    have hlt := packN_lt (ys.reverse ++ xs.reverse)
    rw [packN_append, List.length_append, List.length_reverse, List.length_reverse] at hlt
    have hle : 2 ^ (32 * (ys.length + xs.length)) ≤ (2 : ℕ) ^ 256 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : packN ys.reverse * 2 ^ (32 * xs.reverse.length) < 2 ^ 256 := by
      rw [List.length_reverse]; omega
    rw [addCandidates, BitVec.toNat_or, ha, BitVec.toNat_shiftLeft, hs, hc, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hmul, Nat.or_comm, Nat.mul_comm, or_disj _ _ _ (packN_lt xs.reverse),
      List.reverse_append, packN_append, Nat.mul_comm]
  · intro zs v hz
    have hw := Remaining.prepend hp.limit pos hd hz
    rw [hn', Nat.add_sub_of_le hn] at hw
    rw [List.append_assoc]
    exact h _ _ hw

/-- A repeated 32-bit lane constant, starting at the low end. -/
def repeatLane (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => x + 2 ^ 32 * repeatLane x n

def candidates (v n : Nat) : Nat := v &&& repeatLane 2147483647 n

theorem candidates_succ (v n : Nat) :
    candidates v (n + 1) = v % 2 ^ 31 + 2 ^ 32 * candidates (v / 2 ^ 32) n := by
  have he := low_step (v / 2 ^ 32) (repeatLane 2147483647 n)
    (Nat.mod_lt v (by decide : 0 < 2 ^ 32))
  rw [Nat.mod_add_div, show v % 2 ^ 32 % 2 ^ 31 = v % 2 ^ 31 from by omega] at he
  exact he

/-- The top bits detect candidate overflow after adding `2^31 - P` in each
lane. The bias plus a 31-bit value cannot carry into an adjacent lane. -/
theorem candidates_good {v n j : Nat}
    (h : (candidates v (n + 1) + repeatLane 16777215 (j + 1)) &&&
        repeatLane 2147483648 (j + 1) = 0) :
    v % 2 ^ 31 < P ∧
      (candidates (v / 2 ^ 32) n + repeatLane 16777215 j) &&& repeatLane 2147483648 j = 0 := by
  rw [candidates_succ, repeatLane, repeatLane] at h
  let a := v % 2 ^ 31 + 16777215
  let b := candidates (v / 2 ^ 32) n + repeatLane 16777215 j
  have ha : a < 2 ^ 32 := by unfold a; omega
  have he : v % 2 ^ 31 + 2 ^ 32 * candidates (v / 2 ^ 32) n +
      (16777215 + 2 ^ 32 * repeatLane 16777215 j) = a + 2 ^ 32 * b := by
    unfold a b; omega
  rw [he, and_split 32, show (a + 2 ^ 32 * b) % 2 ^ 32 = a from by omega,
    show (a + 2 ^ 32 * b) / 2 ^ 32 = b from by omega,
    show (2147483648 + 2 ^ 32 * repeatLane 2147483648 j) % 2 ^ 32 = 2 ^ 31 from by omega,
    show (2147483648 + 2 ^ 32 * repeatLane 2147483648 j) / 2 ^ 32 = repeatLane 2147483648 j
      from by omega] at h
  refine ⟨?_, show b &&& repeatLane 2147483648 j = 0 from by omega⟩
  have hz : a &&& 2 ^ 31 = 0 := by omega
  rw [and_split 31, Nat.mod_self, Nat.and_zero, Nat.div_self (by decide), Nat.and_one_is_mod] at hz
  have hlt : a < 2 ^ 31 := by omega
  change v % 2 ^ 31 < 2130706433
  unfold a at hlt
  omega

def digestTail (s : KState) : Nat :=
  (wordOfBytes s.output).toNat / 2 ^ ((32 - s.remaining) * 8)

def consume (s : KState) (n : Nat) : KState := { s with remaining := s.remaining - 4 * n }

theorem digestTail_consume (hu : s.remaining ≤ 32) (hl : 4 ≤ s.remaining) :
    digestTail (consume s 1) = digestTail s / 2 ^ 32 := by
  rw [digestTail, digestTail, Nat.div_div_eq_div_mul, ← pow_add]
  simp only [consume]
  rw [show (32 - (s.remaining - 4 * 1)) * 8 = (32 - s.remaining) * 8 + 32 from by omega]

theorem digestTail_low (hout : s.output.length = 32) (hr : s.remaining % 4 = 0)
    (hu : s.remaining ≤ 32) (hl : 4 ≤ s.remaining) :
    u32At s.output s.remaining = digestTail s % 2 ^ 32 := by
  have hi := toNat_ofNat_small (show s.remaining ≤ 2 ^ 32 from by omega)
  have hn : BitVec.ofNat 256 s.remaining ≠ 0 := fun h => by rw [h] at hi; simp at hi; omega
  have hs := shift_left hn (by rw [hi]; exact hr) (by rw [hi]; exact hu)
  rw [hi] at hs
  rw [← drawW_bytes hout hl hr hu, drawW, toNat_and32, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hs, digestTail]

theorem runK_candidates {n j : Nat} (hout : s.output.length = 32)
    (hr : s.remaining % 4 = 0) (hu : s.remaining ≤ 32) (hl : 4 * n ≤ s.remaining)
    (hj : n ≤ j)
    (h : (candidates (digestTail s) n + repeatLane 16777215 j) &&& repeatLane 2147483648 j = 0) :
    ∃ xs : List F, xs.length = n ∧ candidates (digestTail s) n = packN xs.reverse ∧
      runK (drawBases 1 n) s = some (xs, consume s n) := by
  induction n generalizing j s with
  | zero =>
    refine ⟨[], rfl, ?_, ?_⟩
    · simp [candidates, repeatLane, packN]
    · simp [consume, drawBases, runK_pure]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      have hl4 : 4 ≤ s.remaining := by omega
      obtain ⟨hlt, htail⟩ := candidates_good h
      rw [← digestTail_consume hu hl4] at htail
      obtain ⟨xs, hx, hc, hd⟩ := ih (s := consume s 1) hout (by simp only [consume]; omega)
        (by simp only [consume]; omega) (by simp only [consume]; omega) (by omega) htail
      let x := natToF (digestTail s % 2 ^ 31)
      have hval : x.val = digestTail s % 2 ^ 31 := Nat.mod_eq_of_lt hlt
      have hbase : runK (drawBaseFuel khash 1) s = some (x, consume s 1) := by
        rw [runK_drawBaseFuel_succ, runK_drawU32_keep hl4, digestTail_low hout hr hu hl4,
          Option.bind_some, show digestTail s % 2 ^ 32 % 2 ^ 31 = digestTail s % 2 ^ 31 by omega]
        exact ite_eq_left hlt
      refine ⟨x :: xs, by simp [hx], ?_, ?_⟩
      · rw [List.reverse_cons, packN_snoc, candidates_succ, ← digestTail_consume hu hl4, hc, hval]
        omega
      · have he := drawBases_add (drawBases_one hbase) n hd
        rw [Nat.add_comm 1, show consume (consume s 1) n = consume s (n + 1) by
          simp only [consume, Nat.sub_sub]
          congr 1
          omega] at he
        exact he

/-- The batch selector used by the Yul loop. -/
def chunkWord (digest idx n : Word) : Word :=
  digest >>> ((32#256 - idx) <<< 3).toNat &&&
    (730750818495310275601759103360098665276307931135#256 >>> ((5#256 - n) <<< 5).toNat)

def chunkGood (chunk : Word) : Prop :=
  (chunk + 5708990431870700520160918764509501165274136575#256) &&&
    730750818835592642601925729356184354379624611840#256 = 0

def singleWord (digest idx : Word) : Word :=
  digest >>> ((32#256 - idx) <<< 3 &&& 2040#256).toNat &&& 2147483647#256

theorem chunkWord_toNat (hu : s.remaining ≤ 32) {n : Word} (hn : n.toNat ≤ 5) :
    (chunkWord (wordOfBytes s.output) (BitVec.ofNat 256 s.remaining) n).toNat =
      candidates (digestTail s) n.toNat := by
  have hs : ((32#256 - BitVec.ofNat 256 s.remaining) <<< 3).toNat = (32 - s.remaining) * 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, toNat_ofNat_small (by omega)]
    change ((2 ^ 256 - s.remaining + 32) % 2 ^ 256 * 2 ^ 3) % 2 ^ 256 = _
    omega
  have hm : (730750818495310275601759103360098665276307931135#256 >>>
      ((5#256 - n) <<< 5).toNat).toNat = repeatLane 2147483647 n.toNat := by
    have h := word_eq_ofNat (show n.toNat = n.toNat from rfl)
    generalize n.toNat = k at h hn ⊢
    subst n
    interval_cases k <;> rfl
  rw [chunkWord, BitVec.toNat_and, hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs]
  rfl

theorem chunkGood_check {n : Word} (hn : n.toNat ≤ 5) {v : Nat} {chunk : Word}
    (hc : chunk.toNat = candidates v n.toNat) (hg : chunkGood chunk) :
    (candidates v n.toNat + repeatLane 16777215 5) &&& repeatLane 2147483648 5 = 0 := by
  have hm : repeatLane 2147483647 n.toNat < 2 ^ 160 := by
    generalize n.toNat = k at hn ⊢
    interval_cases k <;> decide
  have hlt : candidates v n.toNat < 2 ^ 160 := lt_of_le_of_lt Nat.and_le_right hm
  unfold chunkGood at hg
  have he := congrArg BitVec.toNat hg
  rw [BitVec.toNat_and, BitVec.toNat_add, hc,
    show (5708990431870700520160918764509501165274136575#256).toNat = repeatLane 16777215 5 from rfl,
    Nat.mod_eq_of_lt (by
      have : repeatLane 16777215 5 < 2 ^ 160 := by decide
      omega)] at he
  exact he

theorem singleWord_toNat (hout : s.output.length = 32) (hr : s.remaining % 4 = 0)
    (hu : s.remaining ≤ 32) (hl : 4 ≤ s.remaining) :
    (singleWord (wordOfBytes s.output) (BitVec.ofNat 256 s.remaining)).toNat =
      u32At s.output s.remaining % 2 ^ 31 := by
  have h := word_eq_ofNat (drawW_bytes hout hl hr hu)
  have e := and31 (u32At_lt s.output s.remaining)
  rw [← h, drawW, BitVec.and_assoc, show 4294967295#256 &&& 2147483647#256 = 2147483647#256
    from rfl] at e
  rw [singleWord, e, toNat_ofNat_small (by omega)]

/-- Bounds available once the loop's conditional Keccak refresh has run. -/
structure Ready (s : KState) : Prop where
  output : s.output.length = 32
  div4 : s.remaining % 4 = 0
  high : s.remaining ≤ 32
  low : 4 ≤ s.remaining

theorem SampleProgress.batch (hp : SampleProgress result t acc pending rejected)
    (hr : Ready t)
    {n chunk : Word} (pos : 0 < n.toNat) (hn : n.toNat ≤ pending.toNat) (hl : 4 * n.toNat ≤ t.remaining)
    (hc : chunk = chunkWord (wordOfBytes t.output) (BitVec.ofNat 256 t.remaining) n)
    (hg : chunkGood chunk) :
    SampleProgress result (consume t n.toNat) (addCandidates acc pending chunk) (pending - n) 0 := by
  have h5 := hn.trans hp.small
  have he := congrArg BitVec.toNat hc
  rw [chunkWord_toNat hr.high h5] at he
  obtain ⟨ys, hy, hv, hd⟩ :=
    runK_candidates hr.output hr.div4 hr.high hl h5 (chunkGood_check h5 he hg)
  exact hp.advance pos hn hy (he.trans hv) hd

theorem SampleProgress.accept (hp : SampleProgress result t acc pending rejected)
    (hr : Ready t)
    (hn : pending ≠ 0) {x : Word}
    (hx : x = singleWord (wordOfBytes t.output) (BitVec.ofNat 256 t.remaining))
    (hl : x < 2130706433#256) :
    SampleProgress result (consume t 1) (addCandidates acc pending x) (pending - 1) 0 := by
  have he := congrArg BitVec.toNat hx
  rw [singleWord_toNat hr.output hr.div4 hr.high hr.low] at he
  rw [BitVec.lt_def, he] at hl
  have hlt : u32At t.output t.remaining % 2 ^ 31 < P := hl
  have hn' : 0 < pending.toNat := Nat.pos_of_ne_zero fun e => hn (BitVec.eq_of_toNat_eq e)
  have hd : runK (drawBaseFuel khash 1) t =
      some (natToF (u32At t.output t.remaining % 2 ^ 31), consume t 1) := by
    rw [runK_drawBaseFuel_succ, runK_drawU32_keep hr.low]
    exact ite_eq_left hlt
  refine hp.advance (n := 1) (by decide) hn' rfl ?_ (drawBases_one hd)
  simp only [packN, List.reverse_singleton, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
  exact he.trans (Nat.mod_eq_of_lt hlt).symm

theorem SampleProgress.reject (hp : SampleProgress result t acc pending rejected)
    (hr : Ready t)
    (hn : pending ≠ 0) {x : Word}
    (hx : x = singleWord (wordOfBytes t.output) (BitVec.ofNat 256 t.remaining))
    (hl : ¬ x < 2130706433#256) (limit : rejected + 1 ≠ 1048576#256) :
    SampleProgress result (consume t 1) acc pending (rejected + 1) := by
  have he := congrArg BitVec.toNat hx
  rw [singleWord_toNat hr.output hr.div4 hr.high hr.low] at he
  rw [BitVec.lt_def, he] at hl
  have hge : ¬ u32At t.output t.remaining % 2 ^ 31 < P := hl
  have count := hp.limit
  have step : (rejected + 1).toNat = rejected.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : Word).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
  have hlimit : (rejected + 1).toNat < 2^20 := by
    by_contra h
    apply limit
    apply BitVec.eq_of_toNat_eq
    change _ = 1048576
    omega
  refine hp.next hn hlimit fun y v h => ?_
  rw [show 2^20 - rejected.toNat = 2^20 - (rejected + 1).toNat + 1 by omega]
  rw [runK_drawBaseFuel_succ, runK_drawU32_keep hr.low, Option.bind_some, ite_eq_right hge]
  exact h

/-- The accumulator is reversed in groups of one, two, then four 32-bit lanes. -/
def reverseLanes (a : Word) : Word :=
  let r := a >>> 32
  let l := a <<< 32
  let h :=
    ((r &&& 1461501636990620551282746369252908412228459298815#256 |||
      (l &&& 6277101733925179126504886505003981583404519168877516554240#256)) <<< 64) |||
    ((l &&& 115792089210356248762697446947946071893095522863849111501270640965525260206080#256 |||
      (r &&& 26959946660873538060741835960174461801791452538186943042387869433855#256)) >>> 64 &&&
      6277101735386680763495507056286727952657427581105975853055#256)
  h <<< 128 ||| h >>> 128

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem reverseLanes_eq (a : Word) : reverseLanes a =
    ((a &&& 4294967295#256) <<< 224 ||| (a >>> 32 &&& 4294967295#256) <<< 192 |||
      ((a >>> 64 &&& 4294967295#256) <<< 160 ||| (a >>> 96 &&& 4294967295#256) <<< 128) |||
      (a >>> 128 &&& 4294967295#256) <<< 96) ||| ((a >>> 160 &&& 4294967295#256) <<< 64 |||
      (a >>> 192 &&& 4294967295#256) <<< 32 ||| a >>> 224) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [reverseLanes, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem reverseLanes_packed {x0 x1 x2 x3 x4 : F}
    (h : acc.toNat = packN [x4, x3, x2, x1, x0]) :
    reverseLanes acc = packed ⟨x0, x1, x2, x3, x4⟩ := by
  have hlt : acc.toNat < 2 ^ 160 := h.symm ▸ packN_lt [x4, x3, x2, x1, x0]
  have hzero : ∀ k : Nat, 160 ≤ k → acc >>> k = 0#256 := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by decide) hk))
  rw [reverseLanes_eq, hzero 160 (by decide), hzero 192 (by decide), hzero 224 (by decide)]
  rw [show ((0#256 &&& 4294967295#256) <<< 64 |||
      (0#256 &&& 4294967295#256) <<< 32 ||| 0#256) = 0#256 from rfl, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  rw [packed_lanes]
  have h0 := lt32 x0
  have h1 := lt32 x1
  have h2 := lt32 x2
  have h3 := lt32 x3
  have h4 := lt32 x4
  change acc.toNat = ((((0 * 2 ^ 32 + x4.val) * 2 ^ 32 + x3.val) * 2 ^ 32 + x2.val) *
    2 ^ 32 + x1.val) * 2 ^ 32 + x0.val at h
  refine assemble ?_ ?_ ?_ ?_ ?_ h0 h1 h2 h3 h4
  all_goals simp only [toNat_and32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  all_goals omega

theorem SampleProgress.done (hp : SampleProgress result t acc 0 rejected) :
    ∃ x0 x1 x2 x3 x4, result [x0, x1, x2, x3, x4] t ∧
      reverseLanes acc = packed ⟨x0, x1, x2, x3, x4⟩ := by
  obtain ⟨xs, ha, hl, h⟩ := hp.draws
  have hd := h [] t ⟨[], [], t, rfl, rfl, rfl⟩
  rw [List.append_nil] at hd
  change xs.length = 5 at hl
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, t⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hl <;> try omega
  exact ⟨x0, x1, x2, x3, x4, hd, reverseLanes_packed ha⟩

end ZkEvm
