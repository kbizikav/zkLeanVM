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
is what the Lean verifier asks of an opening. Then the code: `walk` does the levels on a
frontier in the memory (`usr_walk_spec`), and `hashRows` puts the leaves' digests there, after
checking that the rows hold elements of the field (`usr_hashRows_spec`).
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

/-- A frontier in the memory: the nodes' indices from `first`, each one's digest `dg` further. -/
def Front (m : Machine) (first dg : Word) (fr : List (Word × Word)) : Prop :=
  ∀ k, k < fr.length → m.load (first + BitVec.ofNat 256 (32 * k)) = (fr.getD k (0, 0)).1 ∧
    m.load (first + BitVec.ofNat 256 (32 * k) + dg) = (fr.getD k (0, 0)).2

theorem ptr_succ (a : Word) (j : ℕ) :
    a + BitVec.ofNat 256 (32 * j) + 32#256 = a + BitVec.ofNat 256 (32 * (j + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem ptr_succ2 (a : Word) (j : ℕ) :
    a + BitVec.ofNat 256 (32 * j) + 64#256 = a + BitVec.ofNat 256 (32 * (j + 2)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem dg_succ (a dg : Word) (j : ℕ) :
    a + BitVec.ofNat 256 (32 * j) + dg + 32#256 = a + BitVec.ofNat 256 (32 * (j + 1)) + dg := by
  rw [← ptr_succ]; bv_omega

theorem dg_toNat {a dg : Word} {j : ℕ} (h : (a + dg).toNat + 32 * j < 2 ^ 256) :
    (a + BitVec.ofNat 256 (32 * j) + dg).toNat = (a + dg).toNat + 32 * j := by
  rw [show a + BitVec.ofNat 256 (32 * j) + dg = a + dg + BitVec.ofNat 256 (32 * j) from by
    bv_omega]
  exact toNat_addLit h

/-- The side of a node: 32 on the right. -/
theorem side_toNat (n : Word) : (n <<< 5 &&& 32#256).toNat = 32 * (n.toNat % 2) := by
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  show (n.toNat * 2 ^ 5 % 2 ^ 256) &&& 2 ^ 5 = _
  rw [and_split 5, show 2 ^ 5 % 2 ^ 5 = 0 from rfl, show 2 ^ 5 / 2 ^ 5 = 1 from rfl, Nat.and_zero,
    Nat.and_one_is_mod]
  have := n.isLt
  omega

theorem side_even {n : Word} (h : n &&& 1#256 = 0#256) : n <<< 5 &&& 32#256 = 0#256 := by
  apply BitVec.eq_of_toNat_eq
  rw [side_toNat, even_toNat h]; rfl

theorem side_odd {n : Word} (h : n &&& 1#256 ≠ 0#256) : n <<< 5 &&& 32#256 = 32#256 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : n.toNat % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [and_one_toNat, h0]; rfl)) h
    · exact h0
  rw [side_toNat, h1]; rfl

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

/-- What a walk leaves of the memory: all but the nodes, their digests and the buffer. -/
def WFrame (m m' : Machine) (first dg buf : Word) (L : ℕ) : Prop :=
  ∀ i, (i < first.toNat ∨ first.toNat + 32 * L ≤ i) →
    (i < (first + dg).toNat ∨ (first + dg).toNat + 32 * L ≤ i) →
    (i < buf.toNat ∨ buf.toNat + 65 ≤ i) → m'.byte i = m.byte i

theorem pred_toNat {r : Word} (h : r ≠ 0) : (r + ~~~0#256).toNat = r.toNat - 1 := by
  have h0 : r.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have e : (~~~0#256 : Word).toNat = 2 ^ 256 - 1 := by decide
  have := r.isLt
  rw [BitVec.toNat_add, e]
  omega

theorem and3_true {a b c : Bool} : Evm.bool a &&& Evm.bool b &&& Evm.bool c ≠ 0 →
    a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem and3_ne {a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true) :
    Evm.bool a &&& Evm.bool b &&& Evm.bool c ≠ 0 := by
  subst ha hb hc; decide

/-- Where a node and its sibling go in the buffer, by the node's side, and the parent as the
digest of the buffer. -/
theorem side_buf (n d s buf sd : Word) (hsd : sd = n <<< 5 &&& 32#256) :
    ∃ y1 y2, ((buf + sd + 1#256 = buf + 1#256 ∧ buf - sd + 33#256 = buf + 33#256 ∧ y1 = d ∧
        y2 = s) ∨
      (buf + sd + 1#256 = buf + 33#256 ∧ buf - sd + 33#256 = buf + 1#256 ∧ y1 = s ∧ y2 = d)) ∧
      parentW n d s = dmask (wordOfBytes (keccak256 (1 :: (bytesOfWord y1 ++ bytesOfWord y2)))) := by
  by_cases hev : n &&& 1#256 = 0#256
  · refine ⟨d, s, Or.inl ⟨?_, ?_, rfl, rfl⟩, ?_⟩
    · rw [hsd, side_even hev, BitVec.add_zero]
    · rw [hsd, side_even hev, BitVec.sub_zero]
    · rw [parentW, ite_eq_left hev]; rfl
  · refine ⟨s, d, Or.inr ⟨?_, ?_, rfl, rfl⟩, ?_⟩
    · rw [hsd, side_odd hev]; bv_omega
    · rw [hsd, side_odd hev]; bv_omega
    · rw [parentW, ite_eq_right hev]; rfl

/-- A turn of the walk on the memory: a node's digest and its sibling to the buffer, the
parent's index and digest to the next place of the level above. -/
theorem turn_mem {m m2 : Machine} {first dg buf b1 b2 x1 x2 y1 y2 vn : Word} {L : ℕ}
    {frk out : List (Word × Word)} {j j' : ℕ}
    (hF : first.toNat + 32 * L ≤ 2 ^ 32) (hD : (first + dg).toNat + 32 * L ≤ 2 ^ 32)
    (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (hFD : first.toNat + 32 * L ≤ (first + dg).toNat ∨ (first + dg).toNat + 32 * L ≤ first.toNat)
    (hBF : buf.toNat + 65 ≤ first.toNat ∨ first.toNat + 32 * L ≤ buf.toNat)
    (hBD : buf.toNat + 65 ≤ (first + dg).toNat ∨ (first + dg).toNat + 32 * L ≤ buf.toNat)
    (hlen : frk.length ≤ L) (hoj : out.length < j') (hjj : j ≤ j') (hjl : j' ≤ frk.length)
    (h12 : (b1 = buf + 1#256 ∧ b2 = buf + 33#256 ∧ y1 = x1 ∧ y2 = x2) ∨
      (b1 = buf + 33#256 ∧ b2 = buf + 1#256 ∧ y1 = x2 ∧ y2 = x1))
    (hfo : Front m2 first dg out)
    (hrem : ∀ t, j ≤ t → t < frk.length →
      m2.load (first + BitVec.ofNat 256 (32 * t)) = (frk.getD t (0, 0)).1 ∧
      m2.load (first + BitVec.ofNat 256 (32 * t) + dg) = (frk.getD t (0, 0)).2)
    (hwf : WFrame m m2 first dg buf L) (hbyte : m2.byte buf.toNat = 1) :
    readBytes (((m2.store b1 x1).store b2 x2).store (first + BitVec.ofNat 256 (32 * out.length)) vn).memory buf.toNat 65 = 1 :: (bytesOfWord y1 ++ bytesOfWord y2) ∧
    ∀ dv : Word,
      Front ((((m2.store b1 x1).store b2 x2).store (first + BitVec.ofNat 256 (32 * out.length)) vn).store (first + BitVec.ofNat 256 (32 * out.length) + dg) dv) first dg (out ++ [(vn, dv)]) ∧
      (∀ t, j' ≤ t → t < frk.length →
        ((((m2.store b1 x1).store b2 x2).store (first + BitVec.ofNat 256 (32 * out.length)) vn).store (first + BitVec.ofNat 256 (32 * out.length) + dg) dv).load (first + BitVec.ofNat 256 (32 * t)) = (frk.getD t (0, 0)).1 ∧
        ((((m2.store b1 x1).store b2 x2).store (first + BitVec.ofNat 256 (32 * out.length)) vn).store (first + BitVec.ofNat 256 (32 * out.length) + dg) dv).load (first + BitVec.ofNat 256 (32 * t) + dg) = (frk.getD t (0, 0)).2) ∧
      WFrame m ((((m2.store b1 x1).store b2 x2).store (first + BitVec.ofNat 256 (32 * out.length)) vn).store (first + BitVec.ofNat 256 (32 * out.length) + dg) dv) first dg buf L ∧ ((((m2.store b1 x1).store b2 x2).store (first + BitVec.ofNat 256 (32 * out.length)) vn).store (first + BitVec.ofNat 256 (32 * out.length) + dg) dv).byte buf.toNat = 1 := by
  have e1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  have e33 : (buf + 33#256).toNat = buf.toNat + 33 := toNat_addLit (by omega)
  have hb1 : b1.toNat = buf.toNat + 1 ∨ b1.toNat = buf.toNat + 33 := by
    rcases h12 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  have hb2 : b2.toNat = buf.toNat + 1 ∨ b2.toNat = buf.toNat + 33 := by
    rcases h12 with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> omega
  have nA : ∀ t, t ≤ L → (first + BitVec.ofNat 256 (32 * t)).toNat = first.toNat + 32 * t :=
    fun t ht => toNat_addLit (by omega)
  have dA : ∀ t, t ≤ L →
      (first + BitVec.ofNat 256 (32 * t) + dg).toNat = (first + dg).toNat + 32 * t :=
    fun t ht => dg_toNat (by omega)
  have pn := nA out.length (by omega)
  have pd := dA out.length (by omega)
  have ld : ∀ dv q : Word, (q.toNat + 32 ≤ buf.toNat ∨ buf.toNat + 65 ≤ q.toNat) →
      (q.toNat + 32 ≤ first.toNat + 32 * out.length ∨
        first.toNat + 32 * out.length + 32 ≤ q.toNat) →
      (q.toNat + 32 ≤ (first + dg).toNat + 32 * out.length ∨
        (first + dg).toNat + 32 * out.length + 32 ≤ q.toNat) → ((((m2.store b1 x1).store b2 x2).store (first + BitVec.ofNat 256 (32 * out.length)) vn).store (first + BitVec.ofNat 256 (32 * out.length) + dg) dv).load q = m2.load q := by
    intro dv q h1 h2 h3
    rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
      Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
  have bt : ∀ (dv : Word) (i : ℕ), (i < buf.toNat + 1 ∨ buf.toNat + 65 ≤ i) →
      (i < first.toNat + 32 * out.length ∨ first.toNat + 32 * out.length + 32 ≤ i) →
      (i < (first + dg).toNat + 32 * out.length ∨ (first + dg).toNat + 32 * out.length + 32 ≤ i) →
      ((((m2.store b1 x1).store b2 x2).store (first + BitVec.ofNat 256 (32 * out.length)) vn).store (first + BitVec.ofNat 256 (32 * out.length) + dg) dv).byte i = m2.byte i := by
    intro dv i h1 h2 h3
    rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
  refine ⟨buf65 hB ?_ ?_ ?_, fun dv => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]
    exact hbyte
  · rcases h12 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
        Machine.load_store]
    · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  · rcases h12 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
    · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega),
        Machine.load_store]
  · intro k hk
    rw [List.length_append, List.length_singleton] at hk
    by_cases hko : k < out.length
    · have a := nA k (by omega)
      have b := dA k (by omega)
      rw [List.getD_append _ _ _ _ hko, ld dv _ (by omega) (by omega) (by omega),
        ld dv _ (by omega) (by omega) (by omega)]
      exact hfo k hko
    · have hk' : k = out.length := by omega
      subst hk'
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      exact ⟨by rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]; rfl,
        Machine.load_store _ _ _⟩
  · intro t h1 h2
    have a := nA t (by omega)
    have b := dA t (by omega)
    rw [ld dv _ (by omega) (by omega) (by omega), ld dv _ (by omega) (by omega) (by omega)]
    exact hrem t (by omega) h2
  · intro i h1 h2 h3
    rw [bt dv i (by omega) (by omega) (by omega)]
    exact hwf i h1 h2 h3
  · rw [bt dv _ (by omega) (by omega) (by omega)]
    exact hbyte

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

/-- `walk`: the levels of a frontier in the memory, one after another, each written over the
one below; where the last ends and where the proof is read next. -/
theorem usr_walk_spec {first end_ dg buf cur lv : Word} {fr : List (Word × Word)}
    {Q : List Word → Machine → Prop}
    (hend : end_ = first + BitVec.ofNat 256 (32 * fr.length))
    (hF : first.toNat + 32 * fr.length ≤ 2 ^ 32)
    (hD : (first + dg).toNat + 32 * fr.length ≤ 2 ^ 32) (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (hFD : first.toNat + 32 * fr.length ≤ (first + dg).toNat ∨
      (first + dg).toNat + 32 * fr.length ≤ first.toNat)
    (hBF : buf.toNat + 65 ≤ first.toNat ∨ first.toNat + 32 * fr.length ≤ buf.toNat)
    (hBD : buf.toNat + 65 ≤ (first + dg).toNat ∨ (first + dg).toNat + 32 * fr.length ≤ buf.toNat)
    (hfr : Front m first dg fr)
    (h : ∀ m', Front m' first dg (levels (sibAt env.calldata) lv.toNat (fr, cur)).1 →
      WFrame m m' first dg buf fr.length →
      Q [first + BitVec.ofNat 256 (32 * (levels (sibAt env.calldata) lv.toNat (fr, cur)).1.length),
        (levels (sibAt env.calldata) lv.toNat (fr, cur)).2] m') :
    SCall R env usr_walk [first, end_, dg, buf, cur, lv] m Q := by
  subst hend
  refine SCall.intro ?_
  simp only [usr_walk, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  · yul_vars
    rename_i w6 w7 h6 h7 hz
    subst w6 w7
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    have e0 : lv.toNat = 0 := by rw [hz]; rfl
    have h0 := h m
    rw [e0] at h0
    exact h0 hfr fun _ _ _ _ => rfl
  yul_vars
  rename_i w6 w7 h6 h7 hz tb
  subst w6 w7
  rw [bool_eq_zero, decide_eq_false_iff_not] at hz
  have hm0 : (m.write buf.toNat [UInt8.ofNat (1#256 : Word).toNat]).byte buf.toNat = 1 := by
    rw [Machine.byte_write, ite_eq_left (by simp)]
    simp
  have hf0 : WFrame m (m.write buf.toNat [UInt8.ofNat (1#256 : Word).toNat]) first dg buf
      fr.length := fun i _ _ hi => Machine.byte_write_ne _ _ (by simpa using by omega)
  have hfr0 : Front (m.write buf.toNat [UInt8.ofNat (1#256 : Word).toNat]) first dg fr := by
    intro k hk
    have a1 : (first + BitVec.ofNat 256 (32 * k)).toNat = first.toNat + 32 * k :=
      toNat_addLit (by omega)
    have a2 := dg_toNat (a := first) (dg := dg) (j := k) (by omega)
    rw [Machine.load_write_ne _ _ (by simp only [List.length_singleton]; omega),
      Machine.load_write_ne _ _ (by simp only [List.length_singleton]; omega)]
    exact hfr k hk
  generalize m.write buf.toNat [UInt8.ofNat (1#256 : Word).toNat] = m0 at hm0 hf0 hfr0 ⊢
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (k : ℕ) (r : Word) (frk : List (Word × Word))
      (ck w8 w9 w10 w11 w12 w13 : Word),
      l = [first, first + BitVec.ofNat 256 (32 * fr.length), dg, buf, cur, r, first + BitVec.ofNat 256 (32 * frk.length), ck, w8, w9,
        w10, w11, w12, w13] ∧ r.toNat + k = lv.toNat ∧
      levels (sibAt env.calldata) k (fr, cur) = (frk, ck) ∧ Front m1 first dg frk ∧
      WFrame m m1 first dg buf fr.length ∧ m1.byte buf.toNat = 1)
    ⟨0, lv, fr, cur, _, _, _, _, _, _, rfl, by omega, rfl, hfr0, hf0, hm0⟩ ?_
  rintro l m1 ⟨k, r, frk, ck, w8, w9, w10, w11, w12, w13, rfl, hrk, hlev, hfk, hwf, hb1⟩
  have hlen : frk.length ≤ fr.length := by
    have := levels_length (sibAt env.calldata) fr cur k
    rwa [hlev] at this
  yul_run
  · yul_vars
    rename_i hr0
    have hr1 : r.toNat = 0 := by rw [hr0]; rfl
    have hk : k = lv.toNat := by omega
    have h0 := h m1
    rw [← hk, hlev] at h0
    exact h0 hfk hwf
  yul_vars
  rename_i v8 v9 hr0 h8 h9
  subst v8 v9
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (j : ℕ) (out : List (Word × Word)) (cc w10 w11 w12 w13 : Word),
      l = [first, first + BitVec.ofNat 256 (32 * fr.length), dg, buf, cur, r, first + BitVec.ofNat 256 (32 * frk.length), cc,
        first + BitVec.ofNat 256 (32 * out.length), first + BitVec.ofNat 256 (32 * j),
        w10, w11, w12, w13] ∧ out.length ≤ j ∧ j ≤ frk.length ∧
      level (sibAt env.calldata) frk ck = (out ++ (level (sibAt env.calldata) (frk.drop j) cc).1,
        (level (sibAt env.calldata) (frk.drop j) cc).2) ∧
      Front m2 first dg out ∧
      (∀ t, j ≤ t → t < frk.length →
        m2.load (first + BitVec.ofNat 256 (32 * t)) = (frk.getD t (0, 0)).1 ∧
        m2.load (first + BitVec.ofNat 256 (32 * t) + dg) = (frk.getD t (0, 0)).2) ∧
      WFrame m m2 first dg buf fr.length ∧ m2.byte buf.toNat = 1)
    ⟨0, [], ck, w10, w11, w12, w13, by simp, Nat.le_refl _, Nat.zero_le _, by simp,
      fun t ht => absurd ht (Nat.not_lt_zero _), fun t _ ht => hfk t ht, hwf, hb1⟩ ?_
  rintro l m2 ⟨j, out, cc, w10, w11, w12, w13, rfl, hoj, hjl, hlv, hfo, hrem, hwf2, hb2⟩
  have nA : ∀ t, t ≤ fr.length →
      (first + BitVec.ofNat 256 (32 * t)).toNat = first.toNat + 32 * t := fun t ht => toNat_addLit (by omega)
  have dA : ∀ t, t ≤ fr.length →
      (first + BitVec.ofNat 256 (32 * t) + dg).toNat = (first + dg).toNat + 32 * t := fun t ht => dg_toNat (by omega)
  yul_run
  · yul_vars
    rename_i hone _ _ _ _
    exact absurd hone (by decide)
  · -- the level is read: the next
    yul_vars
    rename_i hone v10 wr r' h10 hbk hwr hr'
    subst v10 wr r'
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      nA j (by omega), nA frk.length hlen] at hbk
    have hj : j = frk.length := by omega
    rw [hj, List.drop_length, level] at hlv
    refine fun _ => ⟨k + 1, r + ~~~0#256, out, cc, _, _, _, _, _, _, rfl, ?_, ?_, hfo, hwf2, hb2⟩
    · rw [pred_toNat hr0]
      have : r.toNat ≠ 0 := fun e => hr0 (BitVec.eq_of_toNat_eq e)
      omega
    · rw [levels, hlev, hlv, List.append_nil]
  · -- a sibling of the proof
    yul_vars
    rename_i hone v10 n sd rd v13 cc' wr h10 hnb t1 hn hsd t2 t3 hrd t4 h13 hc t5 hcc t6 t7 t8 hwr
    subst v10 rd cc' wr
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, nA j (by omega), nA frk.length hlen] at hnb
    have hj : j < frk.length := by omega
    obtain ⟨e1, e2⟩ := hrem j (Nat.le_refl _) hj
    have hdrop : frk.drop j = (n, m2.load (first + BitVec.ofNat 256 (32 * j) + dg)) :: frk.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj, hn, e1, e2, List.getD_eq_getElem _ _ hj]
    obtain ⟨y1, y2, h12, hpar⟩ := side_buf n (m2.load (first + BitVec.ofNat 256 (32 * j) + dg)) (sibAt env.calldata cc) buf sd hsd
    have hb1 : (buf + sd + 1#256).toNat = buf.toNat + 1 ∨
        (buf + sd + 1#256).toNat = buf.toNat + 33 := by
      have e1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
      have e33 : (buf + 33#256).toNat = buf.toNat + 33 := toNat_addLit (by omega)
      rcases h12 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
    have hn1 : ∀ t, j + 1 ≤ t → t < frk.length →
        (m2.store (buf + sd + 1#256) (m2.load (first + BitVec.ofNat 256 (32 * j) + dg))).load (first + BitVec.ofNat 256 (32 * t)) =
          (frk.getD t (0, 0)).1 ∧
        (m2.store (buf + sd + 1#256) (m2.load (first + BitVec.ofNat 256 (32 * j) + dg))).load (first + BitVec.ofNat 256 (32 * t) + dg) =
          (frk.getD t (0, 0)).2 := by
      intro t h1 h2
      have a := nA t (by omega)
      have b := dA t (by omega)
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact hrem t (by omega) h2
    rw [bool_ne_zero, decide_eq_true_iff] at hc
    have hnp : ∀ n' d' r', frk.drop (j + 1) = (n', d') :: r' →
        ¬(n &&& 1#256 = 0#256 ∧ n' = n + 1#256) := by
      rintro n' d' r' hd ⟨hev, hn'⟩
      have hj1 : j + 1 < frk.length := by
        by_contra hge
        rw [List.drop_eq_nil_of_le (by omega)] at hd
        exact absurd hd (List.cons_ne_nil _ _).symm
      have hg : frk.getD (j + 1) (0, 0) = (n', d') := by
        rw [List.getD_eq_getElem _ _ hj1]
        have := List.drop_eq_getElem_cons hj1
        rw [hd] at this
        exact (List.cons.inj this).1.symm
      refine absurd hc ?_
      rw [h13]
      refine fun hz => absurd hz ?_
      have a := nA (j + 1) (by omega)
      have b := nA frk.length hlen
      rw [ptr_succ, (hn1 (j + 1) (Nat.le_refl _) hj1).1, hg, hsd, side_even hev]
      exact and3_ne (decide_eq_true rfl) (decide_eq_true (by rw [BitVec.lt_def]; omega))
        (decide_eq_true hn')
    rw [show wordOfBytes (readBytes env.calldata (BitVec.toNat cc) 32) &&& 115792089237316195423570985008687907853269984665640564039457584007913129574400#256 =
      sibAt env.calldata cc from rfl, show (65#256 : Word).toNat = 65 from rfl]
    obtain ⟨K, T⟩ := turn_mem (m := m) (j := j) (j' := j + 1) (vn := n >>> 1) hF hD hB hFD hBF hBD
      hlen (by omega) (by omega) (by omega) h12 hfo hrem hwf2 hb2
    rw [K, show wordOfBytes (keccak256 (1 :: (bytesOfWord y1 ++ bytesOfWord y2))) &&& 115792089237316195423570985008687907853269984665640564039457584007913129574400#256 =
      dmask (wordOfBytes (keccak256 (1 :: (bytesOfWord y1 ++ bytesOfWord y2)))) from rfl, ← hpar,
      ptr_succ, ptr_succ, show out.length + 1 = (out ++ [(n >>> 1, parentW n
        (m2.load (first + BitVec.ofNat 256 (32 * j) + dg)) (sibAt env.calldata cc))]).length from by simp]
    refine fun _ => ⟨j + 1, _, cc + 30#256, _, _, _, _, rfl, by simp; omega, hj, ?_, (T _).1,
      (T _).2.1, (T _).2.2.1, (T _).2.2.2⟩
    rw [hlv, hdrop, level_lone _ _ hnp, List.append_assoc]
    rfl
  · -- the neighbour
    yul_vars
    rename_i hone v10 n sd rd v13 rd2 wr h10 hnb t1 hn hsd t2 t3 hrd t4 h13 hc t5 t6 hrd2 t7 t8 t9 hwr
    subst v10 rd rd2 wr
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, nA j (by omega), nA frk.length hlen] at hnb
    have hj : j < frk.length := by omega
    obtain ⟨e1, e2⟩ := hrem j (Nat.le_refl _) hj
    have hdrop : frk.drop j = (n, m2.load (first + BitVec.ofNat 256 (32 * j) + dg)) :: frk.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj, hn, e1, e2, List.getD_eq_getElem _ _ hj]
    obtain ⟨y1, y2, h12, hpar⟩ := side_buf n (m2.load (first + BitVec.ofNat 256 (32 * j) + dg)) (frk.getD (j + 1) (0, 0)).2 buf sd hsd
    have hb1 : (buf + sd + 1#256).toNat = buf.toNat + 1 ∨
        (buf + sd + 1#256).toNat = buf.toNat + 33 := by
      have e1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
      have e33 : (buf + 33#256).toNat = buf.toNat + 33 := toNat_addLit (by omega)
      rcases h12 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
    have hn1 : ∀ t, j + 1 ≤ t → t < frk.length →
        (m2.store (buf + sd + 1#256) (m2.load (first + BitVec.ofNat 256 (32 * j) + dg))).load (first + BitVec.ofNat 256 (32 * t)) =
          (frk.getD t (0, 0)).1 ∧
        (m2.store (buf + sd + 1#256) (m2.load (first + BitVec.ofNat 256 (32 * j) + dg))).load (first + BitVec.ofNat 256 (32 * t) + dg) =
          (frk.getD t (0, 0)).2 := by
      intro t h1 h2
      have a := nA t (by omega)
      have b := dA t (by omega)
      rw [Machine.load_store_ne _ _ (by omega), Machine.load_store_ne _ _ (by omega)]
      exact hrem t (by omega) h2
    rw [bool_eq_zero, decide_eq_false_iff_not] at hc
    rw [h13] at hc
    obtain ⟨c1, c2, c3⟩ := and3_true hc
    rw [decide_eq_true_iff] at c1 c2 c3
    have hev : n &&& 1#256 = 0#256 := by
      by_contra hod
      rw [hsd, side_odd hod] at c1
      exact absurd c1 (by decide)
    rw [ptr_succ, BitVec.lt_def, nA (j + 1) (by omega), nA frk.length hlen] at c2
    have hj1 : j + 1 < frk.length := by omega
    obtain ⟨f1, f2⟩ := hn1 (j + 1) (Nat.le_refl _) hj1
    rw [ptr_succ, f1] at c3
    have hdrop1 : frk.drop (j + 1) = (n + 1#256, (frk.getD (j + 1) (0, 0)).2) :: frk.drop (j + 2) := by
      rw [List.drop_eq_getElem_cons hj1, ← c3, List.getD_eq_getElem _ _ hj1]
    have h12' : (buf + sd + 1#256 = buf + 1#256 ∧ buf + 33#256 = buf + 33#256 ∧
          y1 = m2.load (first + BitVec.ofNat 256 (32 * j) + dg) ∧ y2 = (frk.getD (j + 1) (0, 0)).2) ∨
        (buf + sd + 1#256 = buf + 33#256 ∧ buf + 33#256 = buf + 1#256 ∧
          y1 = (frk.getD (j + 1) (0, 0)).2 ∧ y2 = m2.load (first + BitVec.ofNat 256 (32 * j) + dg)) := by
      rcases h12 with ⟨a, -, b, c⟩ | ⟨a, -, b, c⟩
      · exact Or.inl ⟨a, rfl, b, c⟩
      · rw [hsd, side_even hev, BitVec.add_zero] at a
        have e1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
        have e33 : (buf + 33#256).toNat = buf.toNat + 33 := toNat_addLit (by omega)
        have := congrArg BitVec.toNat a
        omega
    rw [dg_succ, f2, show (65#256 : Word).toNat = 65 from rfl]
    obtain ⟨K, T⟩ := turn_mem (m := m) (j := j) (j' := j + 2) (vn := n >>> 1) hF hD hB hFD hBF hBD
      hlen (by omega) (by omega) (by omega) h12' hfo hrem hwf2 hb2
    rw [K, show wordOfBytes (keccak256 (1 :: (bytesOfWord y1 ++ bytesOfWord y2))) &&& 115792089237316195423570985008687907853269984665640564039457584007913129574400#256 =
      dmask (wordOfBytes (keccak256 (1 :: (bytesOfWord y1 ++ bytesOfWord y2)))) from rfl, ← hpar,
      ptr_succ, ptr_succ2, show out.length + 1 = (out ++ [(n >>> 1, parentW n
        (m2.load (first + BitVec.ofNat 256 (32 * j) + dg)) (frk.getD (j + 1) (0, 0)).2)]).length from by simp]
    refine fun _ => ⟨j + 2, _, cc, _, _, _, _, rfl, by simp; omega, hj1, ?_, (T _).1,
      (T _).2.1, (T _).2.2.1, (T _).2.2.2⟩
    rw [hlv, hdrop, hdrop1, level_pair _ _ _ ⟨hev, rfl⟩, List.append_assoc, parentW,
      ite_eq_left hev]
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

/-- The first four bytes of a word of the call's data. -/
theorem top_be (cd : Array UInt8) (p : Nat) :
    (wordOfBytes (readBytes cd p 32) >>> 224).toNat = u32be cd p := by
  have h := lane_be cd p (t := 0) (by decide)
  have hv := (wordOfBytes (readBytes cd p 32)).isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_zero, Nat.add_zero] at h
  rw [← h]
  omega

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

set_option maxHeartbeats 1600000 in
/-- `hashRows`: every row of the call's data is checked, element by element, to be below the
prime, and its digest as a leaf is put at its place; what comes back is zero only if all were. -/
theorem usr_hashRows_spec {row width buf out end_ stride : Word} {n : ℕ} {Q}
    (hend : end_ = out + BitVec.ofNat 256 (stride.toNat * n))
    (hS : 32 ≤ stride.toNat)
    (hO : out.toNat + stride.toNat * n < 2 ^ 256)
    (hC : row.toNat + 4 * width.toNat * n < 2 ^ 256)
    (hW : buf.toNat + 1 + 4 * width.toNat ≤ 2 ^ 32)
    (hBO : ∀ k, k < n → buf.toNat + 1 + 4 * width.toNat ≤ out.toNat + stride.toNat * k ∨
      out.toNat + stride.toNat * k + 32 ≤ buf.toNat)
    (h : ∀ m' bad, (bad = 0#256 → ∀ k, k < n →
        rowOk env.calldata (row.toNat + 4 * width.toNat * k) width.toNat) →
      (∀ k, k < n → m'.load (out + BitVec.ofNat 256 (stride.toNat * k)) =
        leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat))) →
      HFrame m m' buf out width.toNat stride.toNat n → Q [bad] m') :
    SCall R env usr_hashRows [row, width, buf, out, end_, stride] m Q := by
  subst hend
  refine SCall.intro ?_
  simp only [usr_hashRows, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  have oA : ∀ k, k ≤ n → (out + BitVec.ofNat 256 (stride.toNat * k)).toNat =
      out.toNat + stride.toNat * k := fun k hk =>
    toNat_addLit (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _) hO)
  have rA : ∀ k, k ≤ n → (row + BitVec.ofNat 256 (4 * width.toNat * k)).toNat =
      row.toNat + 4 * width.toNat * k := fun k hk =>
    toNat_addLit (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _) hC)
  have hrb : (width <<< 2).toNat = 4 * width.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  yul_run
  · yul_vars
    rename_i hz
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      oA n (Nat.le_refl _)] at hz
    have hn : n = 0 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact h0
      · have := Nat.mul_le_mul_left stride.toNat h0
        omega
    subst hn
    exact h m 0 (fun _ k hk => absurd hk (Nat.not_lt_zero _))
      (fun k hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ _ => rfl)
  yul_vars
  rename_i v7 v8 hz h7 tb h8
  subst v7 v8
  have hm0 : (m.write buf.toNat [UInt8.ofNat (0#256 : Word).toNat]).byte buf.toNat = 0 := by
    rw [Machine.byte_write, ite_eq_left (by simp)]
    simp
  have hf0 : HFrame m (m.write buf.toNat [UInt8.ofNat (0#256 : Word).toNat]) buf out width.toNat
      stride.toNat n := fun i hi _ => Machine.byte_write_ne _ _ (by simpa using by omega)
  generalize m.write buf.toNat [UInt8.ofNat (0#256 : Word).toNat] = m0 at hm0 hf0 ⊢
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (k : ℕ) (bad w9 w10 : Word),
      l = [row + BitVec.ofNat 256 (4 * width.toNat * k), width, buf,
        out + BitVec.ofNat 256 (stride.toNat * k), out + BitVec.ofNat 256 (stride.toNat * n),
        stride, bad, width <<< 2, width <<< 2 + 1#256, w9, w10] ∧ k ≤ n ∧
      (bad = 0#256 → ∀ k', k' < k →
        rowOk env.calldata (row.toNat + 4 * width.toNat * k') width.toNat) ∧
      (∀ k', k' < k → m1.load (out + BitVec.ofNat 256 (stride.toNat * k')) =
        leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * k') (4 * width.toNat))) ∧
      HFrame m m1 buf out width.toNat stride.toNat n ∧ m1.byte buf.toNat = 0)
    ⟨0, 0#256, 0#256, 0#256, by simp, Nat.zero_le _, fun _ k' hk => absurd hk (Nat.not_lt_zero _),
      fun k' hk => absurd hk (Nat.not_lt_zero _), hf0, hm0⟩ ?_
  rintro l m1 ⟨k, bad, w9, w10, rfl, hkn, hok, hdg, hwf, hb1⟩
  yul_run
  · yul_vars
    rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, oA k hkn, oA n (Nat.le_refl _)] at hz
    have hk : k = n := by
      rcases Nat.lt_or_ge k n with hlt | hge
      · have := Nat.mul_le_mul_left stride.toNat (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at this
        omega
      · omega
    subst hk
    exact h m1 bad hok hdg hwf
  yul_vars
  rename_i v9 h9 hz
  subst v9
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, oA k hkn, oA n (Nat.le_refl _)] at hz
  have hk : k < n := by
    by_contra hge
    have := Nat.mul_le_mul_left stride.toNat (Nat.le_of_not_lt hge)
    omega
  have hCk : row.toNat + 4 * width.toNat * k + 4 * width.toNat < 2 ^ 256 := by
    have := Nat.mul_le_mul_left (4 * width.toNat) (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at this
    omega
  have hOk : out.toNat + stride.toNat * k + stride.toNat < 2 ^ 256 := by
    have := Nat.mul_le_mul_left stride.toNat (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at this
    omega
  have iA : ∀ i, i ≤ width.toNat → (BitVec.ofNat 256 i : Word).toNat = i := fun i hi => by
    rw [BitVec.toNat_ofNat]
    omega
  have pA : ∀ i, i ≤ width.toNat → (row + BitVec.ofNat 256 (4 * width.toNat * k) + (BitVec.ofNat 256 i : Word) <<< 2).toNat =
      row.toNat + 4 * width.toNat * k + 4 * i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, iA i hi,
      rA k (Nat.le_of_lt hk)]
    omega
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (i : ℕ) (bad' w10 : Word),
      l = [row + BitVec.ofNat 256 (4 * width.toNat * k), width, buf,
        out + BitVec.ofNat 256 (stride.toNat * k), out + BitVec.ofNat 256 (stride.toNat * n),
        stride, bad', width <<< 2, width <<< 2 + 1#256, BitVec.ofNat 256 i, w10] ∧ i ≤ width.toNat ∧ m2 = m1 ∧
      (bad' = 0#256 → bad = 0#256 ∧
        ∀ t, t < i → u32be env.calldata (row.toNat + 4 * width.toNat * k + 4 * t) < 2130706433))
    ⟨0, bad, w10, rfl, Nat.zero_le _, rfl, fun hb => ⟨hb, fun t ht => absurd ht (Nat.not_lt_zero _)⟩⟩ ?_
  rintro l m2 ⟨i, bad', w10', rfl, hiw, hm2, hbad⟩
  subst m2
  yul_run
  swap
  · -- eight elements at once
    yul_vars
    rename_i v10 vb vi hc h10 hb hi
    subst v10 vb vi
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      ← BitVec.ofNat_add] at hc
    have hi8 : i + 8 ≤ width.toNat := by
      rw [BitVec.toNat_ofNat] at hc
      have := Nat.mod_le (i + 8) (2 ^ 256)
      have := width.isLt
      by_contra hgt
      rw [Nat.mod_eq_of_lt (by omega)] at hc
      omega
    refine fun _ => ⟨i + 8, _, _, by rw [BitVec.ofNat_add], hi8, trivial, ?_⟩
    intro hb0
    obtain ⟨hb1, hb2⟩ := BitVec.or_eq_zero_iff.mp hb0
    obtain ⟨hbd, hprev⟩ := hbad hb1
    refine ⟨hbd, fun t ht => ?_⟩
    by_cases hti : t < i
    · exact hprev t hti
    · have := chk8 hb2 (t - i) (by omega)
      rw [pA i hiw, lane_be _ _ (by omega)] at this
      rwa [show row.toNat + 4 * width.toNat * k + 4 * i + 4 * (t - i) =
        row.toNat + 4 * width.toNat * k + 4 * t from by omega] at this
  yul_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (i : ℕ) (bad' w10 : Word),
      l = [row + BitVec.ofNat 256 (4 * width.toNat * k), width, buf,
        out + BitVec.ofNat 256 (stride.toNat * k), out + BitVec.ofNat 256 (stride.toNat * n),
        stride, bad', width <<< 2, width <<< 2 + 1#256, BitVec.ofNat 256 i, w10] ∧ i ≤ width.toNat ∧ m2 = m1 ∧
      (bad' = 0#256 → bad = 0#256 ∧
        ∀ t, t < i → u32be env.calldata (row.toNat + 4 * width.toNat * k + 4 * t) < 2130706433))
    ⟨i, bad', w10', rfl, hiw, rfl, hbad⟩ ?_
  rintro l m2 ⟨j, bad2, w10'', rfl, hjw, hm2, hbad2⟩
  subst m2
  yul_run
  swap
  · -- one element
    yul_vars
    rename_i vb vj hc hb hj
    subst vb vj
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, iA j hjw] at hc
    refine fun _ => ⟨j + 1, _, _, by rw [BitVec.ofNat_add], hc, trivial, ?_⟩
    intro hb0
    obtain ⟨hb1, hb2⟩ := BitVec.or_eq_zero_iff.mp hb0
    obtain ⟨hbd, hprev⟩ := hbad2 hb1
    replace hb2 := bool_bool_zero.mp hb2
    rw [decide_eq_true_iff, BitVec.lt_def, top_be, pA j hjw] at hb2
    refine ⟨hbd, fun t ht => ?_⟩
    by_cases htj : t < j
    · exact hprev t htj
    · have e : t = j := by omega
      rw [e]
      exact hb2
  -- the row is copied after the buffer's first byte and hashed
  yul_vars
  rename_i vr vo hc t1 t2 t3 hr ho
  subst vr vo
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, iA j hjw] at hc
  have hj : j = width.toNat := by omega
  subst j
  have e1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  have elen : (width <<< 2 + 1#256).toNat = 4 * width.toNat + 1 := by
    rw [toNat_addLit (by omega), hrb]
  have hread := buf_row m1 buf.toNat (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat)) hb1
  rw [readBytes_length] at hread
  have er : row + BitVec.ofNat 256 (4 * width.toNat * k) + width <<< 2 =
      row + BitVec.ofNat 256 (4 * width.toNat * (k + 1)) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, rA k (Nat.le_of_lt hk), hrb, rA (k + 1) hk, Nat.mul_succ]
    omega)
  have eo : out + BitVec.ofNat 256 (stride.toNat * k) + stride =
      out + BitVec.ofNat 256 (stride.toNat * (k + 1)) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, oA k (Nat.le_of_lt hk), oA (k + 1) hk, Nat.mul_succ]
    omega)
  have ok := oA k (Nat.le_of_lt hk)
  have hbo := hBO k hk
  rw [rA k (Nat.le_of_lt hk), hrb, e1, elen, hread, er, eo,
    show wordOfBytes (keccak256 (0 :: readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat))) &&& 115792089237316195423570985008687907853269984665640564039457584007913129574400#256 = leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat)) from rfl]
  refine fun _ => ⟨k + 1, bad2, _, _, rfl, hk, ?_, ?_, ?_, ?_⟩
  · intro hb0 k' hk'
    obtain ⟨hbd, hall⟩ := hbad2 hb0
    by_cases hlt : k' < k
    · exact hok hbd k' hlt
    · have e : k' = k := by omega
      rw [e]
      exact hall
  · intro k' hk'
    by_cases hlt : k' < k
    · have ok' := oA k' (by omega)
      have hbo' := hBO k' (by omega)
      have := Nat.mul_le_mul_left stride.toNat (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      rw [Machine.load_store_ne _ _ (by omega),
        Machine.load_write_ne _ _ (by rw [readBytes_length]; omega)]
      exact hdg k' hlt
    · have e : k' = k := by omega
      rw [e, Machine.load_store]
  · intro i h1 h2
    have := h2 k hk
    rw [Machine.byte_store_ne _ _ (by omega),
      Machine.byte_write_ne _ _ (by rw [readBytes_length]; omega)]
    exact hwf i h1 h2
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_write_ne _ _ (Or.inl (by omega))]
    exact hb1

set_option maxHeartbeats 1600000 in
/-- `hashRows` with the digests next to one another. -/
theorem usr_hashRows_41053_spec {row width buf out end_ : Word} {n : ℕ} {Q}
    (hend : end_ = out + BitVec.ofNat 256 (32 * n))
    (hO : out.toNat + 32 * n < 2 ^ 256)
    (hC : row.toNat + 4 * width.toNat * n < 2 ^ 256)
    (hW : buf.toNat + 1 + 4 * width.toNat ≤ 2 ^ 32)
    (hBO : ∀ k, k < n → buf.toNat + 1 + 4 * width.toNat ≤ out.toNat + 32 * k ∨
      out.toNat + 32 * k + 32 ≤ buf.toNat)
    (h : ∀ m' bad, (bad = 0#256 → ∀ k, k < n →
        rowOk env.calldata (row.toNat + 4 * width.toNat * k) width.toNat) →
      (∀ k, k < n → m'.load (out + BitVec.ofNat 256 (32 * k)) =
        leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat))) →
      HFrame m m' buf out width.toNat 32 n → Q [bad] m') :
    SCall R env usr_hashRows_41053 [row, width, buf, out, end_] m Q := by
  subst hend
  refine SCall.intro ?_
  simp only [usr_hashRows_41053, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  have oA : ∀ k, k ≤ n → (out + BitVec.ofNat 256 (32 * k)).toNat =
      out.toNat + 32 * k := fun k hk =>
    toNat_addLit (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _) hO)
  have rA : ∀ k, k ≤ n → (row + BitVec.ofNat 256 (4 * width.toNat * k)).toNat =
      row.toNat + 4 * width.toNat * k := fun k hk =>
    toNat_addLit (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _) hC)
  have hrb : (width <<< 2).toNat = 4 * width.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  yul_run
  · yul_vars
    rename_i hz
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      oA n (Nat.le_refl _)] at hz
    have hn : n = 0 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact h0
      · have := Nat.mul_le_mul_left 32 h0
        omega
    subst hn
    exact h m 0 (fun _ k hk => absurd hk (Nat.not_lt_zero _))
      (fun k hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ _ => rfl)
  yul_vars
  rename_i v7 v8 hz h7 tb h8
  subst v7 v8
  have hm0 : (m.write buf.toNat [UInt8.ofNat (0#256 : Word).toNat]).byte buf.toNat = 0 := by
    rw [Machine.byte_write, ite_eq_left (by simp)]
    simp
  have hf0 : HFrame m (m.write buf.toNat [UInt8.ofNat (0#256 : Word).toNat]) buf out width.toNat
      32 n := fun i hi _ => Machine.byte_write_ne _ _ (by simpa using by omega)
  generalize m.write buf.toNat [UInt8.ofNat (0#256 : Word).toNat] = m0 at hm0 hf0 ⊢
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (k : ℕ) (bad w9 w10 : Word),
      l = [row + BitVec.ofNat 256 (4 * width.toNat * k), width, buf,
        out + BitVec.ofNat 256 (32 * k), out + BitVec.ofNat 256 (32 * n), bad, width <<< 2, width <<< 2 + 1#256, w9, w10] ∧ k ≤ n ∧
      (bad = 0#256 → ∀ k', k' < k →
        rowOk env.calldata (row.toNat + 4 * width.toNat * k') width.toNat) ∧
      (∀ k', k' < k → m1.load (out + BitVec.ofNat 256 (32 * k')) =
        leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * k') (4 * width.toNat))) ∧
      HFrame m m1 buf out width.toNat 32 n ∧ m1.byte buf.toNat = 0)
    ⟨0, 0#256, 0#256, 0#256, by simp, Nat.zero_le _, fun _ k' hk => absurd hk (Nat.not_lt_zero _),
      fun k' hk => absurd hk (Nat.not_lt_zero _), hf0, hm0⟩ ?_
  rintro l m1 ⟨k, bad, w9, w10, rfl, hkn, hok, hdg, hwf, hb1⟩
  yul_run
  · yul_vars
    rename_i hz
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, oA k hkn, oA n (Nat.le_refl _)] at hz
    have hk : k = n := by
      rcases Nat.lt_or_ge k n with hlt | hge
      · have := Nat.mul_le_mul_left 32 (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at this
        omega
      · omega
    subst hk
    exact h m1 bad hok hdg hwf
  yul_vars
  rename_i v9 h9 hz
  subst v9
  rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, oA k hkn, oA n (Nat.le_refl _)] at hz
  have hk : k < n := by
    by_contra hge
    have := Nat.mul_le_mul_left 32 (Nat.le_of_not_lt hge)
    omega
  have hCk : row.toNat + 4 * width.toNat * k + 4 * width.toNat < 2 ^ 256 := by
    have := Nat.mul_le_mul_left (4 * width.toNat) (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at this
    omega
  have hOk : out.toNat + 32 * k + 32 < 2 ^ 256 := by
    have := Nat.mul_le_mul_left 32 (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at this
    omega
  have iA : ∀ i, i ≤ width.toNat → (BitVec.ofNat 256 i : Word).toNat = i := fun i hi => by
    rw [BitVec.toNat_ofNat]
    omega
  have pA : ∀ i, i ≤ width.toNat → (row + BitVec.ofNat 256 (4 * width.toNat * k) + (BitVec.ofNat 256 i : Word) <<< 2).toNat =
      row.toNat + 4 * width.toNat * k + 4 * i := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, iA i hi,
      rA k (Nat.le_of_lt hk)]
    omega
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (i : ℕ) (bad' w10 : Word),
      l = [row + BitVec.ofNat 256 (4 * width.toNat * k), width, buf,
        out + BitVec.ofNat 256 (32 * k), out + BitVec.ofNat 256 (32 * n), bad', width <<< 2, width <<< 2 + 1#256, BitVec.ofNat 256 i, w10] ∧ i ≤ width.toNat ∧ m2 = m1 ∧
      (bad' = 0#256 → bad = 0#256 ∧
        ∀ t, t < i → u32be env.calldata (row.toNat + 4 * width.toNat * k + 4 * t) < 2130706433))
    ⟨0, bad, w10, rfl, Nat.zero_le _, rfl, fun hb => ⟨hb, fun t ht => absurd ht (Nat.not_lt_zero _)⟩⟩ ?_
  rintro l m2 ⟨i, bad', w10', rfl, hiw, hm2, hbad⟩
  subst m2
  yul_run
  swap
  · -- eight elements at once
    yul_vars
    rename_i v10 vb vi hc h10 hb hi
    subst v10 vb vi
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      ← BitVec.ofNat_add] at hc
    have hi8 : i + 8 ≤ width.toNat := by
      rw [BitVec.toNat_ofNat] at hc
      have := Nat.mod_le (i + 8) (2 ^ 256)
      have := width.isLt
      by_contra hgt
      rw [Nat.mod_eq_of_lt (by omega)] at hc
      omega
    refine fun _ => ⟨i + 8, _, _, by rw [BitVec.ofNat_add], hi8, trivial, ?_⟩
    intro hb0
    obtain ⟨hb1, hb2⟩ := BitVec.or_eq_zero_iff.mp hb0
    obtain ⟨hbd, hprev⟩ := hbad hb1
    refine ⟨hbd, fun t ht => ?_⟩
    by_cases hti : t < i
    · exact hprev t hti
    · have := chk8 hb2 (t - i) (by omega)
      rw [pA i hiw, lane_be _ _ (by omega)] at this
      rwa [show row.toNat + 4 * width.toNat * k + 4 * i + 4 * (t - i) =
        row.toNat + 4 * width.toNat * k + 4 * t from by omega] at this
  yul_vars
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (i : ℕ) (bad' w10 : Word),
      l = [row + BitVec.ofNat 256 (4 * width.toNat * k), width, buf,
        out + BitVec.ofNat 256 (32 * k), out + BitVec.ofNat 256 (32 * n), bad', width <<< 2, width <<< 2 + 1#256, BitVec.ofNat 256 i, w10] ∧ i ≤ width.toNat ∧ m2 = m1 ∧
      (bad' = 0#256 → bad = 0#256 ∧
        ∀ t, t < i → u32be env.calldata (row.toNat + 4 * width.toNat * k + 4 * t) < 2130706433))
    ⟨i, bad', w10', rfl, hiw, rfl, hbad⟩ ?_
  rintro l m2 ⟨j, bad2, w10'', rfl, hjw, hm2, hbad2⟩
  subst m2
  yul_run
  swap
  · -- one element
    yul_vars
    rename_i vb vj hc hb hj
    subst vb vj
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, iA j hjw] at hc
    refine fun _ => ⟨j + 1, _, _, by rw [BitVec.ofNat_add], hc, trivial, ?_⟩
    intro hb0
    obtain ⟨hb1, hb2⟩ := BitVec.or_eq_zero_iff.mp hb0
    obtain ⟨hbd, hprev⟩ := hbad2 hb1
    replace hb2 := bool_bool_zero.mp hb2
    rw [decide_eq_true_iff, BitVec.lt_def, top_be, pA j hjw] at hb2
    refine ⟨hbd, fun t ht => ?_⟩
    by_cases htj : t < j
    · exact hprev t htj
    · have e : t = j := by omega
      rw [e]
      exact hb2
  -- the row is copied after the buffer's first byte and hashed
  yul_vars
  rename_i vr vo hc t1 t2 t3 hr ho
  subst vr vo
  rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, iA j hjw] at hc
  have hj : j = width.toNat := by omega
  subst j
  have e1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  have elen : (width <<< 2 + 1#256).toNat = 4 * width.toNat + 1 := by
    rw [toNat_addLit (by omega), hrb]
  have hread := buf_row m1 buf.toNat (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat)) hb1
  rw [readBytes_length] at hread
  have er : row + BitVec.ofNat 256 (4 * width.toNat * k) + width <<< 2 =
      row + BitVec.ofNat 256 (4 * width.toNat * (k + 1)) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, rA k (Nat.le_of_lt hk), hrb, rA (k + 1) hk, Nat.mul_succ]
    omega)
  have eo : out + BitVec.ofNat 256 (32 * k) + 32#256 =
      out + BitVec.ofNat 256 (32 * (k + 1)) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, oA k (Nat.le_of_lt hk), oA (k + 1) hk, Nat.mul_succ,
      show (32#256 : Word).toNat = 32 from rfl]
    omega)
  have ok := oA k (Nat.le_of_lt hk)
  have hbo := hBO k hk
  rw [rA k (Nat.le_of_lt hk), hrb, e1, elen, hread, er, eo,
    show wordOfBytes (keccak256 (0 :: readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat))) &&& 115792089237316195423570985008687907853269984665640564039457584007913129574400#256 = leafW (readBytes env.calldata (row.toNat + 4 * width.toNat * k) (4 * width.toNat)) from rfl]
  refine fun _ => ⟨k + 1, bad2, _, _, rfl, hk, ?_, ?_, ?_, ?_⟩
  · intro hb0 k' hk'
    obtain ⟨hbd, hall⟩ := hbad2 hb0
    by_cases hlt : k' < k
    · exact hok hbd k' hlt
    · have e : k' = k := by omega
      rw [e]
      exact hall
  · intro k' hk'
    by_cases hlt : k' < k
    · have ok' := oA k' (by omega)
      have hbo' := hBO k' (by omega)
      have := Nat.mul_le_mul_left 32 (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      rw [Machine.load_store_ne _ _ (by omega),
        Machine.load_write_ne _ _ (by rw [readBytes_length]; omega)]
      exact hdg k' hlt
    · have e : k' = k := by omega
      rw [e, Machine.load_store]
  · intro i h1 h2
    have := h2 k hk
    rw [Machine.byte_store_ne _ _ (by omega),
      Machine.byte_write_ne _ _ (by rw [readBytes_length]; omega)]
    exact hwf i h1 h2
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_write_ne _ _ (Or.inl (by omega))]
    exact hb1


end ZkEvm
