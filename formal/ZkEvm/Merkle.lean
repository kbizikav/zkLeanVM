module

public import ZkEvm.Reader

@[expose] public section

/-!
# The contracts' Merkle openings

The contracts open a tree at several leaves at once: the leaves' digests in the order of their
indices, then level by level a node takes as its sibling its neighbour, if that is the next
node, or else the next digest of the proof, until one node is left, which has to be the root.

Here first the walk itself, on lists (`level`, `levels`), and what it gives: if it ends at the
root alone, each node it started from has a path of digests to the root (`levels_opens`), which
is what the Lean verifier asks of an opening. The Yul proofs in `Walk`, `Walk3` and `MerkleRows` use
these definitions for the frontier, the hashes and the field-element checks.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-! ## Digests -/

/-- A word whose last two bytes are zero: a digest as the contracts hold it. -/
def Low0 (w : Word) : Prop := w &&& 65535#256 = 0#256

/-- A digest's 30 bytes: the word with its last two bytes cleared. -/
def dmask (w : Word) : Word :=
  w &&& 115792089237316195423570985008687907853269984665640564039457584007913129574400#256

theorem low0_dmask (w : Word) : Low0 (dmask w) := by
  unfold Low0 dmask
  rw [BitVec.and_assoc]
  exact BitVec.and_zero

/-- Two digests to one: of `0x01` and the 32 bytes of each. -/
def nodeW (l r : Word) : Word :=
  dmask (wordOfBytes (keccak256 (1 :: (bytesOfWord l ++ bytesOfWord r))))

/-- A leaf's digest: of `0x00` and the row's bytes. -/
def leafW (row : List UInt8) : Word := dmask (wordOfBytes (keccak256 (0 :: row)))

/-- A node with a sibling, by the node's side. -/
def parentW (n d s : Word) : Word := if n &&& 1#256 = 0#256 then nodeW d s else nodeW s d

theorem low0_parentW (n d s : Word) : Low0 (parentW n d s) := by
  unfold parentW; split <;> exact low0_dmask _

theorem and_one_toNat (n : Word) : (n &&& 1#256).toNat = n.toNat % 2 := by
  rw [BitVec.toNat_and]
  exact Nat.and_one_is_mod _

theorem even_toNat {n : Word} (h : n &&& 1#256 = 0#256) : n.toNat % 2 = 0 := by
  rw [← and_one_toNat, h]; rfl

theorem succ_odd {n : Word} (h : n &&& 1#256 = 0#256) : (n + 1#256) &&& 1#256 ≠ 0#256 := by
  intro h'
  have h1 := even_toNat h
  have h2 := even_toNat h'
  rw [BitVec.toNat_add] at h2
  have : (1#256 : Word).toNat = 1 := rfl
  have := n.isLt
  omega

theorem succ_half {n : Word} (h : n &&& 1#256 = 0#256) : (n + 1#256) >>> 1 = n >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  have h1 := even_toNat h
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have : (1#256 : Word).toNat = 1 := rfl
  have := n.isLt
  omega

/-- A digest carried up a path of siblings. -/
def climb : Word → Word → List Word → Word
  | d, _, [] => d
  | d, n, s :: p => climb (parentW n d s) (n >>> 1) p

/-! ## The walk of a frontier

A level's nodes, by their indices in order with their digests: a node on the left whose
neighbour is next takes it as its sibling, any other takes the next sibling of the proof. -/

/-- One level: the parents, and where the proof is read next. -/
def level (sib : Word → Word) : List (Word × Word) → Word → List (Word × Word) × Word
  | [], c => ([], c)
  | [(n, d)], c => ([(n >>> 1, parentW n d (sib c))], c + 30#256)
  | (n, d) :: (n', d') :: rest, c =>
    if n &&& 1#256 = 0#256 ∧ n' = n + 1#256 then
      ((n >>> 1, nodeW d d') :: (level sib rest c).1, (level sib rest c).2)
    else
      ((n >>> 1, parentW n d (sib c)) :: (level sib ((n', d') :: rest) (c + 30#256)).1,
        (level sib ((n', d') :: rest) (c + 30#256)).2)
termination_by fr => fr.length

theorem level_pair (sib : Word → Word) {n d n' d' : Word} (rest : List (Word × Word)) (c : Word)
    (h : n &&& 1#256 = 0#256 ∧ n' = n + 1#256) :
    level sib ((n, d) :: (n', d') :: rest) c =
      ((n >>> 1, nodeW d d') :: (level sib rest c).1, (level sib rest c).2) := by
  rw [level, ite_eq_left h]

theorem level_lone (sib : Word → Word) {n d : Word} {rest : List (Word × Word)} (c : Word)
    (h : ∀ n' d' r, rest = (n', d') :: r → ¬(n &&& 1#256 = 0#256 ∧ n' = n + 1#256)) :
    level sib ((n, d) :: rest) c =
      ((n >>> 1, parentW n d (sib c)) :: (level sib rest (c + 30#256)).1,
        (level sib rest (c + 30#256)).2) := by
  cases rest with
  | nil => simp [level]
  | cons x r =>
    obtain ⟨n', d'⟩ := x
    rw [level, ite_eq_right (h n' d' r rfl)]

/-- Each node has its parent on the next level, by a sibling that is a digest. -/
theorem level_mem (sib : Word → Word) (hsib : ∀ c, Low0 (sib c)) :
    ∀ (k : ℕ) (fr : List (Word × Word)) (c : Word), fr.length ≤ k → (∀ x ∈ fr, Low0 x.2) →
      ∀ x ∈ fr, ∃ s, Low0 s ∧ (x.1 >>> 1, parentW x.1 x.2 s) ∈ (level sib fr c).1 := by
  intro k
  induction k with
  | zero =>
    intro fr c hk _ x hx
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hk)] at hx
    exact absurd hx (List.not_mem_nil)
  | succ k ih =>
    intro fr c hk hlow x hx
    match fr, hk, hlow, hx with
    | [], _, _, hx => exact absurd hx (List.not_mem_nil)
    | (n, d) :: rest, hk, hlow, hx =>
      by_cases hp : ∃ n' d' r, rest = (n', d') :: r ∧ (n &&& 1#256 = 0#256 ∧ n' = n + 1#256)
      · obtain ⟨n', d', r, rfl, hpair⟩ := hp
        rw [level_pair sib r c hpair]
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨d', hlow (n', d') (by simp), ?_⟩
          simp only [parentW, ite_eq_left hpair.1]
          exact List.mem_cons_self
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨d, hlow (n, d) (by simp), ?_⟩
          have hodd : (n + 1#256) &&& 1#256 ≠ 0#256 := succ_odd hpair.1
          have hsh : (n + 1#256) >>> 1 = n >>> 1 := succ_half hpair.1
          rw [hpair.2]
          simp only [parentW, ite_eq_right hodd, hsh]
          exact List.mem_cons_self
        · obtain ⟨s, hs, hm⟩ := ih r c (by simp at hk; omega)
            (fun y hy => hlow y (by simp [hy])) x hx
          exact ⟨s, hs, List.mem_cons_of_mem _ hm⟩
      · rw [level_lone sib c (fun n' d' r hr hc => hp ⟨n', d', r, hr, hc⟩)]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨sib c, hsib c, List.mem_cons_self⟩
        · obtain ⟨s, hs, hm⟩ := ih rest (c + 30#256) (by simp at hk; omega)
            (fun y hy => hlow y (by simp [hy])) x hx
          exact ⟨s, hs, List.mem_cons_of_mem _ hm⟩

/-- A level's parents are digests. -/
theorem level_low (sib : Word → Word) :
    ∀ (k : ℕ) (fr : List (Word × Word)) (c : Word), fr.length ≤ k →
      ∀ x ∈ (level sib fr c).1, Low0 x.2 := by
  intro k
  induction k with
  | zero =>
    intro fr c hk x hx
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hk), level] at hx
    exact absurd hx (List.not_mem_nil)
  | succ k ih =>
    intro fr c hk x hx
    match fr, hk, hx with
    | [], _, hx => rw [level] at hx; exact absurd hx (List.not_mem_nil)
    | (n, d) :: rest, hk, hx =>
      by_cases hp : ∃ n' d' r, rest = (n', d') :: r ∧ (n &&& 1#256 = 0#256 ∧ n' = n + 1#256)
      · obtain ⟨n', d', r, rfl, hpair⟩ := hp
        rw [level_pair sib r c hpair] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact low0_dmask _
        · exact ih r c (by simp at hk; omega) x hx
      · rw [level_lone sib c (fun n' d' r hr hc => hp ⟨n', d', r, hr, hc⟩)] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact low0_parentW _ _ _
        · exact ih rest (c + 30#256) (by simp at hk; omega) x hx

/-- Levels, one after another. -/
def levels (sib : Word → Word) : ℕ → List (Word × Word) × Word → List (Word × Word) × Word
  | 0, x => x
  | k + 1, x => level sib (levels sib k x).1 (levels sib k x).2

theorem levels_front (sib : Word → Word) :
    ∀ (k : ℕ) (x : List (Word × Word) × Word),
      levels sib (k + 1) x = levels sib k (level sib x.1 x.2)
  | 0, _ => rfl
  | k + 1, x => by rw [levels, levels_front sib k x]; rfl

/-- A level has no more nodes than the one below. -/
theorem level_length (sib : Word → Word) :
    ∀ (k : ℕ) (fr : List (Word × Word)) (c : Word), fr.length ≤ k →
      (level sib fr c).1.length ≤ fr.length := by
  intro k
  induction k with
  | zero =>
    intro fr c hk
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hk), level]
  | succ k ih =>
    intro fr c hk
    match fr, hk with
    | [], _ => rw [level]
    | (n, d) :: rest, hk =>
      by_cases hp : ∃ n' d' r, rest = (n', d') :: r ∧ (n &&& 1#256 = 0#256 ∧ n' = n + 1#256)
      · obtain ⟨n', d', r, rfl, hpair⟩ := hp
        rw [level_pair sib r c hpair]
        have := ih r c (by simp at hk; omega)
        simp only [List.length_cons]
        omega
      · rw [level_lone sib c (fun n' d' r hr hc => hp ⟨n', d', r, hr, hc⟩)]
        have := ih rest (c + 30#256) (by simp at hk; omega)
        simp only [List.length_cons]
        omega

theorem levels_length (sib : Word → Word) (fr : List (Word × Word)) (c : Word) :
    ∀ k : ℕ, (levels sib k (fr, c)).1.length ≤ fr.length
  | 0 => Nat.le_refl _
  | k + 1 => (level_length sib _ _ _ (Nat.le_refl _)).trans (levels_length sib fr c k)

/-- **A walk that ends at the root alone opens each of its nodes**: a path of digests carries
each to the root, and its index is in the tree. -/
theorem levels_opens (sib : Word → Word) (hsib : ∀ c, Low0 (sib c)) (root : Word) :
    ∀ (h : ℕ) (fr : List (Word × Word)) (c : Word), (∀ x ∈ fr, Low0 x.2) →
      (levels sib h (fr, c)).1 = [(0#256, root)] →
      ∀ x ∈ fr, x.1.toNat < 2 ^ h ∧
        ∃ path : List Word, path.length = h ∧ (∀ s ∈ path, Low0 s) ∧ climb x.2 x.1 path = root := by
  intro h
  induction h with
  | zero =>
    intro fr c _ hr x hx
    rw [show fr = [(0#256, root)] from hr] at hx
    rw [List.mem_singleton.mp hx]
    exact ⟨by simp, [], rfl, by simp, rfl⟩
  | succ h ih =>
    intro fr c hlow hr x hx
    rw [levels_front] at hr
    obtain ⟨s, hs, hm⟩ := level_mem sib hsib fr.length fr c (Nat.le_refl _) hlow x hx
    obtain ⟨hlt, path, hlen, hp, hc⟩ := ih (level sib fr c).1 (level sib fr c).2
      (level_low sib fr.length fr c (Nat.le_refl _)) hr _ hm
    refine ⟨?_, s :: path, by simp [hlen], ?_, hc⟩
    · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hlt
      omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hs
      · exact hp t ht

/-! ## The walk in the memory -/

/-- The sibling the proof holds at a place: 30 bytes. -/
def sibAt (cd : Array UInt8) (c : Word) : Word := dmask (wordOfBytes (readBytes cd c.toNat 32))

/-- The 65 bytes a node's digest is of. -/
theorem buf65 {m : Machine} {b x y : Word} (hb : b.toNat + 65 ≤ 2 ^ 32)
    (h0 : m.byte b.toNat = 1) (hx : m.load (b + 1#256) = x) (hy : m.load (b + 33#256) = y) :
    readBytes m.memory b.toNat 65 = 1 :: (bytesOfWord x ++ bytesOfWord y) := by
  have e1 : (b + 1#256).toNat = b.toNat + 1 := toNat_addLit (by omega)
  have e33 : (b + 33#256).toNat = b.toNat + 33 := toNat_addLit (by omega)
  rw [show 65 = 1 + (32 + 32) from rfl, readBytes_add, readBytes_add, ← hx, ← hy, Machine.load,
    Machine.load, bytesOfWord_wordOfBytes (readBytes_length _ _ _),
    bytesOfWord_wordOfBytes (readBytes_length _ _ _), e1, e33,
    show b.toNat + 1 + 32 = b.toNat + 33 from by omega, ← h0]
  rfl

/-! ## The leaves -/

/-- Four bytes of the call's data as a number, the first the most significant: how a leaf holds
an element. -/
def u32be (cd : Array UInt8) (p : Nat) : Nat :=
  2 ^ 24 * (byteAt cd p).toNat + 2 ^ 16 * (byteAt cd (p + 1)).toNat +
    2 ^ 8 * (byteAt cd (p + 2)).toNat + (byteAt cd (p + 3)).toNat

/-- A word of the call's data, by fours of bytes. -/
theorem lane_be (cd : Array UInt8) (p : Nat) {t : Nat} (ht : t < 8) :
    (wordOfBytes (readBytes cd p 32)).toNat / 2 ^ (32 * (7 - t)) % 2 ^ 32 = u32be cd (p + 4 * t) := by
  have hv := (wordOfBytes (readBytes cd p 32)).isLt
  show _ = 2 ^ 24 * (byteAt cd (p + 4 * t)).toNat + 2 ^ 16 * (byteAt cd (p + 4 * t + 1)).toNat +
    2 ^ 8 * (byteAt cd (p + 4 * t + 2)).toNat + (byteAt cd (p + 4 * t + 3)).toNat
  rw [Nat.add_assoc p, Nat.add_assoc p, Nat.add_assoc p, calldata_byte cd p (4 * t) (by omega),
    calldata_byte cd p (4 * t + 1) (by omega), calldata_byte cd p (4 * t + 2) (by omega),
    calldata_byte cd p (4 * t + 3) (by omega)]
  generalize (wordOfBytes (readBytes cd p 32)).toNat = v at hv ⊢
  interval_cases t <;> omega

/-- Lanes of 32 bits, the first the least significant. -/
def lanesL : List ℕ → ℕ
  | [] => 0
  | a :: r => a + 2 ^ 32 * lanesL r

/-- A mask of the same 32 bits in every lane, lane by lane. -/
theorem and_lanesL (c : ℕ) (hc : c < 2 ^ 32) : ∀ l : List ℕ, (∀ a ∈ l, a < 2 ^ 32) →
    lanesL l &&& lanesL (l.map fun _ => c) = lanesL (l.map (· &&& c))
  | [], _ => by simp [lanesL]
  | a :: r, h => by
    have ha : a < 2 ^ 32 := h a (by simp)
    have ih := and_lanesL c hc r (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, lanesL]
    rw [and_split 32, ← ih]
    generalize lanesL r = A
    generalize lanesL (List.map (fun _ => c) r) = B
    rw [show (a + 2 ^ 32 * A) % 2 ^ 32 = a from by omega,
      show (c + 2 ^ 32 * B) % 2 ^ 32 = c from by omega,
      show (a + 2 ^ 32 * A) / 2 ^ 32 = A from by omega,
      show (c + 2 ^ 32 * B) / 2 ^ 32 = B from by omega]

/-- The top bit of a lane. -/
theorem and_bit31 (a : ℕ) : a &&& 2 ^ 31 = 2 ^ 31 * (a / 2 ^ 31 % 2) := by
  rw [and_split 31, Nat.mod_self, Nat.and_zero, Nat.div_self (by norm_num), Nat.and_one_is_mod]
  omega

/-- Lanes that sum to zero are zero. -/
theorem lanesL_zero : ∀ {l : List ℕ}, lanesL l = 0 → ∀ a ∈ l, a = 0
  | [], _, a, ha => absurd ha (List.not_mem_nil)
  | b :: r, h, a, ha => by
    rw [lanesL] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact lanesL_zero (l := r) (by omega) a ha

/-- Lanes below `2^32` make a number of as many times 32 bits. -/
theorem lanesL_lt : ∀ l : List ℕ, (∀ a ∈ l, a < 2 ^ 32) → lanesL l < 2 ^ (32 * l.length)
  | [], _ => by simp [lanesL]
  | b :: r, h => by
    have hb : b < 2 ^ 32 := h b (by simp)
    have ih := lanesL_lt r (fun x hx => h x (by simp [hx]))
    rw [lanesL, List.length_cons, Nat.mul_succ, Nat.pow_add]
    generalize 2 ^ (32 * r.length) = T at ih ⊢
    nlinarith

/-- An element of 32 bits with no top bit, and none after the bias is added to the rest, is
below the prime. -/
theorem lane_ok {a : ℕ} (h1 : a &&& 2 ^ 31 = 0)
    (h2 : ((a &&& (2 ^ 31 - 1)) + 16777215) &&& 2 ^ 31 = 0) (ha : a < 2 ^ 32) :
    a < 2130706433 := by
  rw [and_bit31] at h1 h2
  rw [Nat.and_two_pow_sub_one_eq_mod] at h2
  omega

/-- The check of eight elements at once: nothing is flagged only if each is below the prime. -/
theorem chk8 {w : Word}
    (h : w &&& 57896044632138071048499363270101552670898295023844613168406440321120011812864#256 |||
      (w &&& 57896044605178124375071621738586355182371689641795950871051143686793117827071#256) +
        452312821728632006638659744032470891714787547825123743022878680681856106495#256 &&&
        57896044632138071048499363270101552670898295023844613168406440321120011812864#256 = 0#256) :
    ∀ t, t < 8 → w.toNat / 2 ^ (32 * (7 - t)) % 2 ^ 32 < 2130706433 := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.mp h
  have g1 := congrArg BitVec.toNat h1
  have g2 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_and] at g1
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_and] at g2
  have hw := w.isLt
  generalize hl0 : w.toNat % 2 ^ 32 = l0 at *
  generalize hl1 : w.toNat / 2 ^ 32 % 2 ^ 32 = l1 at *
  generalize hl2 : w.toNat / 2 ^ 64 % 2 ^ 32 = l2 at *
  generalize hl3 : w.toNat / 2 ^ 96 % 2 ^ 32 = l3 at *
  generalize hl4 : w.toNat / 2 ^ 128 % 2 ^ 32 = l4 at *
  generalize hl5 : w.toNat / 2 ^ 160 % 2 ^ 32 = l5 at *
  generalize hl6 : w.toNat / 2 ^ 192 % 2 ^ 32 = l6 at *
  generalize hl7 : w.toNat / 2 ^ 224 % 2 ^ 32 = l7 at *
  have hx : w.toNat = lanesL [l0, l1, l2, l3, l4, l5, l6, l7] := by
    simp only [lanesL]; omega
  have b0 : l0 < 2 ^ 32 := by omega
  have b1 : l1 < 2 ^ 32 := by omega
  have b2 : l2 < 2 ^ 32 := by omega
  have b3 : l3 < 2 ^ 32 := by omega
  have b4 : l4 < 2 ^ 32 := by omega
  have b5 : l5 < 2 ^ 32 := by omega
  have b6 : l6 < 2 ^ 32 := by omega
  have b7 : l7 < 2 ^ 32 := by omega
  have hL : ∀ a ∈ [l0, l1, l2, l3, l4, l5, l6, l7], a < 2 ^ 32 :=
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption)
  have hSL : ∀ a ∈ [(l0 &&& (2 ^ 31 - 1)) + 16777215, (l1 &&& (2 ^ 31 - 1)) + 16777215, (l2 &&& (2 ^ 31 - 1)) + 16777215, (l3 &&& (2 ^ 31 - 1)) + 16777215, (l4 &&& (2 ^ 31 - 1)) + 16777215, (l5 &&& (2 ^ 31 - 1)) + 16777215, (l6 &&& (2 ^ 31 - 1)) + 16777215, (l7 &&& (2 ^ 31 - 1)) + 16777215], a < 2 ^ 32 :=
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact lt_of_le_of_lt (Nat.add_le_add_right Nat.and_le_right _) (by norm_num))
  have hH : ∀ X : List ℕ, X.length = 8 → (57896044632138071048499363270101552670898295023844613168406440321120011812864#256 :
      Word).toNat = lanesL (X.map fun _ => 2 ^ 31) := by
    intro X hX
    match X, hX with
    | [_, _, _, _, _, _, _, _], _ => simp only [List.map, lanesL]; rfl
  have hN : (57896044605178124375071621738586355182371689641795950871051143686793117827071#256 :
      Word).toNat = lanesL ([l0, l1, l2, l3, l4, l5, l6, l7].map fun _ => 2 ^ 31 - 1) := by
    simp only [List.map, lanesL]; rfl
  have hB : (452312821728632006638659744032470891714787547825123743022878680681856106495#256 :
      Word).toNat = lanesL [16777215, 16777215, 16777215, 16777215, 16777215, 16777215, 16777215, 16777215] := by
    simp only [lanesL]; rfl
  rw [hx, hH [l0, l1, l2, l3, l4, l5, l6, l7] rfl, and_lanesL (2 ^ 31) (by norm_num) _ hL] at g1
  rw [hx, hN, and_lanesL (2 ^ 31 - 1) (by norm_num) _ hL, hB,
    show lanesL ([l0, l1, l2, l3, l4, l5, l6, l7].map (· &&& (2 ^ 31 - 1))) + lanesL [16777215, 16777215, 16777215, 16777215, 16777215, 16777215, 16777215, 16777215] = lanesL [(l0 &&& (2 ^ 31 - 1)) + 16777215, (l1 &&& (2 ^ 31 - 1)) + 16777215, (l2 &&& (2 ^ 31 - 1)) + 16777215, (l3 &&& (2 ^ 31 - 1)) + 16777215, (l4 &&& (2 ^ 31 - 1)) + 16777215, (l5 &&& (2 ^ 31 - 1)) + 16777215, (l6 &&& (2 ^ 31 - 1)) + 16777215, (l7 &&& (2 ^ 31 - 1)) + 16777215] from by
      simp only [List.map, lanesL]; omega,
    Nat.mod_eq_of_lt (show _ < 2 ^ 256 from lanesL_lt _ hSL), hH [(l0 &&& (2 ^ 31 - 1)) + 16777215, (l1 &&& (2 ^ 31 - 1)) + 16777215, (l2 &&& (2 ^ 31 - 1)) + 16777215, (l3 &&& (2 ^ 31 - 1)) + 16777215, (l4 &&& (2 ^ 31 - 1)) + 16777215, (l5 &&& (2 ^ 31 - 1)) + 16777215, (l6 &&& (2 ^ 31 - 1)) + 16777215, (l7 &&& (2 ^ 31 - 1)) + 16777215] rfl, and_lanesL (2 ^ 31) (by norm_num) _ hSL] at g2
  have z1 := lanesL_zero g1
  have z2 := lanesL_zero g2
  have hall : l0 < 2130706433 ∧ l1 < 2130706433 ∧ l2 < 2130706433 ∧ l3 < 2130706433 ∧
      l4 < 2130706433 ∧ l5 < 2130706433 ∧ l6 < 2130706433 ∧ l7 < 2130706433 :=
    ⟨lane_ok (z1 _ (by simp)) (z2 _ (by simp)) b0, lane_ok (z1 _ (by simp)) (z2 _ (by simp)) b1,
      lane_ok (z1 _ (by simp)) (z2 _ (by simp)) b2, lane_ok (z1 _ (by simp)) (z2 _ (by simp)) b3,
      lane_ok (z1 _ (by simp)) (z2 _ (by simp)) b4, lane_ok (z1 _ (by simp)) (z2 _ (by simp)) b5,
      lane_ok (z1 _ (by simp)) (z2 _ (by simp)) b6, lane_ok (z1 _ (by simp)) (z2 _ (by simp)) b7⟩
  clear z1 z2 g1 g2 hx hH hN hB hL hSL h h1 h2
  intro t ht
  interval_cases t <;> simp only [Nat.reduceSub, Nat.reduceMul] <;> omega

/-- A truth value negated twice. -/
theorem bool_bool_zero {b : Bool} : Evm.bool (decide (Evm.bool b = 0)) = 0 ↔ b = true := by
  cases b <;> decide

/-- A buffer with a zero and then bytes written, read. -/
theorem buf_row (m : Machine) (b : ℕ) (bs : List UInt8) (h0 : m.byte b = 0) :
    readBytes (m.write (b + 1) bs).memory b (bs.length + 1) = 0 :: bs := by
  have e : readBytes (m.write (b + 1) bs).memory b 1 = [0] := by
    rw [Machine.read_congr (m' := m) (q := b) fun i hi =>
      Machine.byte_write_ne _ _ (Or.inl (by omega)), ← h0]
    rfl
  rw [Nat.add_comm bs.length 1, readBytes_add, Machine.read_write, e]
  rfl

/-- A row of the call's data holds elements below the prime. -/
def rowOk (cd : Array UInt8) (p w : ℕ) : Prop := ∀ i, i < w → u32be cd (p + 4 * i) < 2130706433

/-- What hashing rows leaves alone: all but the buffer and the places of the digests. -/
def HFrame (m m' : Machine) (buf out : Word) (W S n : ℕ) : Prop :=
  ∀ i, (i < buf.toNat ∨ buf.toNat + 1 + 4 * W ≤ i) →
    (∀ k, k < n → i < out.toNat + S * k ∨ out.toNat + S * k + 32 ≤ i) → m'.byte i = m.byte i

end ZkEvm
