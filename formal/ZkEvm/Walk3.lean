module

public import ZkEvm.Merkle

@[expose] public section

/-!
# The contracts' walk of three trees at once

`walk3` climbs three trees of one shape with one list of indices: a node carries three digests,
and the proof gives three siblings, each tree's `T` bytes after the one before. `levels3` is that
walk as a function, each tree's part of it is the walk of one tree (`levels3_proj`), and the
assembly computes it (`usr_walk3_spec`).
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

/-! ## Three trees at once -/

/-- The digests of a node in three trees. -/
abbrev D3 : Type := Word × Word × Word

/-- A node with a sibling, in each of the three. -/
def par3 (n : Word) (d s : D3) : D3 :=
  (parentW n d.1 s.1, parentW n d.2.1 s.2.1, parentW n d.2.2 s.2.2)

/-- One level of three trees that share their nodes. -/
def level3 (sib : Word → D3) : List (Word × D3) → Word → List (Word × D3) × Word
  | [], c => ([], c)
  | [(n, d)], c => ([(n >>> 1, par3 n d (sib c))], c + 30#256)
  | (n, d) :: (n', d') :: rest, c =>
    if n &&& 1#256 = 0#256 ∧ n' = n + 1#256 then
      ((n >>> 1, par3 n d d') :: (level3 sib rest c).1, (level3 sib rest c).2)
    else
      ((n >>> 1, par3 n d (sib c)) :: (level3 sib ((n', d') :: rest) (c + 30#256)).1,
        (level3 sib ((n', d') :: rest) (c + 30#256)).2)
termination_by fr => fr.length

theorem level3_pair (sib : Word → D3) {n n' : Word} {d d' : D3} (rest : List (Word × D3))
    (c : Word) (h : n &&& 1#256 = 0#256 ∧ n' = n + 1#256) :
    level3 sib ((n, d) :: (n', d') :: rest) c =
      ((n >>> 1, par3 n d d') :: (level3 sib rest c).1, (level3 sib rest c).2) := by
  rw [level3, ite_eq_left h]

theorem level3_lone (sib : Word → D3) {n : Word} {d : D3} {rest : List (Word × D3)} (c : Word)
    (h : ∀ n' d' r, rest = (n', d') :: r → ¬(n &&& 1#256 = 0#256 ∧ n' = n + 1#256)) :
    level3 sib ((n, d) :: rest) c =
      ((n >>> 1, par3 n d (sib c)) :: (level3 sib rest (c + 30#256)).1,
        (level3 sib rest (c + 30#256)).2) := by
  cases rest with
  | nil => simp [level3]
  | cons x r =>
    obtain ⟨n', d'⟩ := x
    rw [level3, ite_eq_right (h n' d' r rfl)]

/-- Each of the three is a level of its own tree. -/
theorem level3_proj (sib : Word → D3) (π : D3 → Word)
    (hπ : ∀ n d s, π (par3 n d s) = parentW n (π d) (π s)) :
    ∀ (k : ℕ) (fr : List (Word × D3)) (c : Word), fr.length ≤ k →
      level (fun c => π (sib c)) (fr.map fun x => (x.1, π x.2)) c =
        ((level3 sib fr c).1.map fun x => (x.1, π x.2), (level3 sib fr c).2) := by
  intro k
  induction k with
  | zero =>
    intro fr c hk
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hk), level3, List.map_nil, level]
  | succ k ih =>
    intro fr c hk
    match fr, hk with
    | [], _ => rw [level3, List.map_nil, level]
    | (n, d) :: rest, hk =>
      by_cases hp : ∃ n' d' r, rest = (n', d') :: r ∧ (n &&& 1#256 = 0#256 ∧ n' = n + 1#256)
      · obtain ⟨n', d', r, rfl, hpair⟩ := hp
        rw [level3_pair sib r c hpair, List.map_cons, List.map_cons, level_pair _ _ c hpair,
          ih r c (by simp at hk; omega), List.map_cons, hπ, parentW, ite_eq_left hpair.1]
      · rw [level3_lone sib c (fun n' d' r hr hc => hp ⟨n', d', r, hr, hc⟩), List.map_cons,
          level_lone _ c (by
            intro n' d' r hr hc
            cases rest with
            | nil => exact absurd hr (by simp)
            | cons x r' =>
              rw [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hr
              exact hp ⟨x.1, x.2, r', rfl, hc.1, hr.1.1 ▸ hc.2⟩),
          ih rest (c + 30#256) (by simp at hk; omega), List.map_cons, hπ]

/-- Levels of three trees, one after another. -/
def levels3 (sib : Word → D3) : ℕ → List (Word × D3) × Word → List (Word × D3) × Word
  | 0, x => x
  | k + 1, x => level3 sib (levels3 sib k x).1 (levels3 sib k x).2

theorem levels3_proj (sib : Word → D3) (π : D3 → Word)
    (hπ : ∀ n d s, π (par3 n d s) = parentW n (π d) (π s)) (fr : List (Word × D3)) (c : Word) :
    ∀ k : ℕ, levels (fun c => π (sib c)) k (fr.map fun x => (x.1, π x.2), c) =
      ((levels3 sib k (fr, c)).1.map fun x => (x.1, π x.2), (levels3 sib k (fr, c)).2)
  | 0 => rfl
  | k + 1 => by
    rw [levels, levels3, levels3_proj sib π hπ fr c k]
    exact level3_proj sib π hπ _ _ _ (Nat.le_refl _)

theorem levels3_length (sib : Word → D3) (fr : List (Word × D3)) (c : Word) (k : ℕ) :
    (levels3 sib k (fr, c)).1.length ≤ fr.length := by
  have h := levels_length (fun c => (sib c).1) (fr.map fun x => (x.1, x.2.1)) c k
  rw [levels3_proj sib (fun d => d.1) (fun _ _ _ => rfl) fr c k] at h
  simpa using h

/-! ## The walk of three trees in the memory -/

/-- Three trees' siblings at a place of the proof, each tree's `T` further on. -/
def sib3At (cd : Array UInt8) (T c : Word) : D3 :=
  (sibAt cd c, sibAt cd (c + T), sibAt cd (c + T + T))

/-- A node of the frontier in the memory: its index, and its three digests together. -/
def At3 (m : Machine) (first dgs : Word) (k : ℕ) (x : Word × D3) : Prop :=
  m.load (first + BitVec.ofNat 256 (32 * k)) = x.1 ∧ m.load (dgs + BitVec.ofNat 256 (96 * k)) = x.2.1 ∧
    m.load (dgs + BitVec.ofNat 256 (96 * k) + 32#256) = x.2.2.1 ∧ m.load (dgs + BitVec.ofNat 256 (96 * k) + 64#256) = x.2.2.2

/-- A frontier of three trees in the memory. -/
def Front3 (m : Machine) (first dgs : Word) (fr : List (Word × D3)) : Prop :=
  ∀ k, k < fr.length → At3 m first dgs k (fr.getD k (0, 0, 0, 0))

/-- What a walk of three leaves of the memory. -/
def WFrame3 (m m' : Machine) (first dgs buf : Word) (L : ℕ) : Prop :=
  ∀ i, (i < first.toNat ∨ first.toNat + 32 * L ≤ i) → (i < dgs.toNat ∨ dgs.toNat + 96 * L ≤ i) →
    (i < buf.toNat ∨ buf.toNat + 65 ≤ i) → m'.byte i = m.byte i

theorem g_succ (a : Word) (j : ℕ) :
    a + BitVec.ofNat 256 (96 * j) + 96#256 = a + BitVec.ofNat 256 (96 * (j + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem g_succ2 (a : Word) (j : ℕ) :
    a + BitVec.ofNat 256 (96 * j) + 192#256 = a + BitVec.ofNat 256 (96 * (j + 2)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem g_succ32 (a : Word) (j : ℕ) :
    a + BitVec.ofNat 256 (96 * j) + 128#256 = a + BitVec.ofNat 256 (96 * (j + 1)) + 32#256 := by
  rw [← g_succ]; bv_omega

theorem g_succ64 (a : Word) (j : ℕ) :
    a + BitVec.ofNat 256 (96 * j) + 160#256 = a + BitVec.ofNat 256 (96 * (j + 1)) + 64#256 := by
  rw [← g_succ]; bv_omega

/-- A node is the same where its four words are. -/
theorem At3.frame {M M' : Machine} {first dgs : Word} {k L : ℕ} {x : Word × D3}
    (hF : first.toNat + 32 * L ≤ 2 ^ 32) (hD : dgs.toNat + 96 * L ≤ 2 ^ 32) (hk : k < L)
    (h : At3 M first dgs k x)
    (hf : ∀ i, (first.toNat + 32 * k ≤ i ∧ i < first.toNat + 32 * k + 32) ∨
      (dgs.toNat + 96 * k ≤ i ∧ i < dgs.toNat + 96 * k + 96) → M'.byte i = M.byte i) :
    At3 M' first dgs k x := by
  have a0 : (first + BitVec.ofNat 256 (32 * k)).toNat = first.toNat + 32 * k := toNat_addLit (by omega)
  have a1 : (dgs + BitVec.ofNat 256 (96 * k)).toNat = dgs.toNat + 96 * k := toNat_addLit (by omega)
  have a2 : (dgs + BitVec.ofNat 256 (96 * k) + 32#256).toNat = dgs.toNat + 96 * k + 32 := by
    rw [toNat_addLit (by omega), a1]
  have a3 : (dgs + BitVec.ofNat 256 (96 * k) + 64#256).toNat = dgs.toNat + 96 * k + 64 := by
    rw [toNat_addLit (by omega), a1]
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨by rw [load_kept fun i _ _ => hf i (by omega)]; exact h0,
    by rw [load_kept fun i _ _ => hf i (by omega)]; exact h1,
    by rw [load_kept fun i _ _ => hf i (by omega)]; exact h2,
    by rw [load_kept fun i _ _ => hf i (by omega)]; exact h3⟩

/-- One tree's parent: two words to the buffer, the digest of the buffer to its place. -/
theorem tree_step {M : Machine} {buf b1 b2 x1 x2 y1 y2 o : Word} (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (h12 : (b1 = buf + 1#256 ∧ b2 = buf + 33#256 ∧ y1 = x1 ∧ y2 = x2) ∨
      (b1 = buf + 33#256 ∧ b2 = buf + 1#256 ∧ y1 = x2 ∧ y2 = x1))
    (hbyte : M.byte buf.toNat = 1)
    (hO : o.toNat + 32 ≤ buf.toNat ∨ buf.toNat + 65 ≤ o.toNat) :
    ∃ M' : Machine, ((M.store b1 x1).store b2 x2).store o
        (wordOfBytes (keccak256 (readBytes ((M.store b1 x1).store b2 x2).memory buf.toNat 65)) &&&
          115792089237316195423570985008687907853269984665640564039457584007913129574400#256) = M' ∧
      M'.load o = dmask (wordOfBytes (keccak256 (1 :: (bytesOfWord y1 ++ bytesOfWord y2)))) ∧
      M'.byte buf.toNat = 1 ∧
      ∀ i, (i < buf.toNat + 1 ∨ buf.toNat + 65 ≤ i) → (i < o.toNat ∨ o.toNat + 32 ≤ i) →
        M'.byte i = M.byte i := by
  have e1 : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
  have e33 : (buf + 33#256).toNat = buf.toNat + 33 := toNat_addLit (by omega)
  have hb1 : b1.toNat = buf.toNat + 1 ∨ b1.toNat = buf.toNat + 33 := by
    rcases h12 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  have hb2 : b2.toNat = buf.toNat + 1 ∨ b2.toNat = buf.toNat + 33 := by
    rcases h12 with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> omega
  have hr : readBytes ((M.store b1 x1).store b2 x2).memory buf.toNat 65 =
      1 :: (bytesOfWord y1 ++ bytesOfWord y2) := by
    refine buf65 hB ?_ ?_ ?_
    · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega)]
      exact hbyte
    · rcases h12 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
      · rw [Machine.load_store]
    · rcases h12 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [Machine.load_store]
      · rw [Machine.load_store_ne _ _ (by omega), Machine.load_store]
  refine ⟨_, rfl, ?_, ?_, fun i h1 h2 => ?_⟩
  · rw [Machine.load_store, hr]
    rfl
  · rw [Machine.byte_store_ne _ _ (by omega), Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]
    exact hbyte
  · rw [Machine.byte_store_ne _ _ h2, Machine.byte_store_ne _ _ (by omega),
      Machine.byte_store_ne _ _ (by omega)]

/-- A turn of the walk of three on the memory, by what the memory after it holds. -/
theorem turn3_mem {m m2 M4 : Machine} {first dgs buf vn p0 p1 p2 : Word} {L : ℕ}
    {frk out : List (Word × D3)} {j j' : ℕ}
    (hF : first.toNat + 32 * L ≤ 2 ^ 32) (hD : dgs.toNat + 96 * L ≤ 2 ^ 32)
    (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (hFD : first.toNat + 32 * L ≤ dgs.toNat ∨ dgs.toNat + 96 * L ≤ first.toNat)
    (hBF : buf.toNat + 65 ≤ first.toNat ∨ first.toNat + 32 * L ≤ buf.toNat)
    (hBD : buf.toNat + 65 ≤ dgs.toNat ∨ dgs.toNat + 96 * L ≤ buf.toNat)
    (hlen : frk.length ≤ L) (hoj : out.length < j') (hjj : j ≤ j') (hjl : j' ≤ frk.length)
    (hfo : Front3 m2 first dgs out)
    (hrem : ∀ t, j ≤ t → t < frk.length → At3 m2 first dgs t (frk.getD t (0, 0, 0, 0)))
    (hwf : WFrame3 m m2 first dgs buf L)
    (hnew : At3 M4 first dgs out.length (vn, p0, p1, p2))
    (fC : ∀ i, (i < buf.toNat + 1 ∨ buf.toNat + 65 ≤ i) →
      (i < dgs.toNat + 96 * out.length ∨ dgs.toNat + 96 * out.length + 96 ≤ i) →
      (i < first.toNat + 32 * out.length ∨ first.toNat + 32 * out.length + 32 ≤ i) →
      M4.byte i = m2.byte i) :
    Front3 M4 first dgs (out ++ [(vn, p0, p1, p2)]) ∧
    (∀ t, j' ≤ t → t < frk.length → At3 M4 first dgs t (frk.getD t (0, 0, 0, 0))) ∧
    WFrame3 m M4 first dgs buf L := by
  refine ⟨fun k hk => ?_, fun t h1 h2 => ?_, fun i h1 h2 h3 => ?_⟩
  · rw [List.length_append, List.length_singleton] at hk
    by_cases hko : k < out.length
    · rw [List.getD_append _ _ _ _ hko]
      exact At3.frame hF hD (by omega) (hfo k hko) fun i hi =>
        fC i (by omega) (by omega) (by omega)
    · have hk' : k = out.length := by omega
      rw [hk', List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      exact hnew
  · exact At3.frame hF hD (by omega) (hrem t (by omega) h2) fun i hi =>
      fC i (by omega) (by omega) (by omega)
  · rw [fC i (by omega) (by omega) (by omega)]
    exact hwf i h1 h2 h3

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

set_option maxHeartbeats 8000000 in
/-- `walk3` climbs three trees together: after it the memory holds the frontier `levels3` gives,
and the cursor stands where `levels3` leaves it. -/
theorem usr_walk3_spec {first end_ dgs buf cur T lv : Word} {fr : List (Word × D3)} {Q}
    (hend : end_ = first + BitVec.ofNat 256 (32 * fr.length))
    (hF : first.toNat + 32 * fr.length ≤ 2 ^ 32) (hD : dgs.toNat + 96 * fr.length ≤ 2 ^ 32)
    (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (hFD : first.toNat + 32 * fr.length ≤ dgs.toNat ∨ dgs.toNat + 96 * fr.length ≤ first.toNat)
    (hBF : buf.toNat + 65 ≤ first.toNat ∨ first.toNat + 32 * fr.length ≤ buf.toNat)
    (hBD : buf.toNat + 65 ≤ dgs.toNat ∨ dgs.toNat + 96 * fr.length ≤ buf.toNat)
    (hfr : Front3 m first dgs fr)
    (h : ∀ m', Front3 m' first dgs (levels3 (sib3At env.calldata T) lv.toNat (fr, cur)).1 →
      WFrame3 m m' first dgs buf fr.length →
      Q [first + BitVec.ofNat 256 (32 * (levels3 (sib3At env.calldata T) lv.toNat (fr, cur)).1.length),
        (levels3 (sib3At env.calldata T) lv.toNat (fr, cur)).2] m') :
    SCall R env usr_walk3 [first, end_, dgs, buf, cur, T, lv] m Q := by
  subst hend
  refine SCall.intro ?_
  simp only [usr_walk3, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  · yul_vars
    rename_i w7 w8 h7 h8 hz
    subst w7 w8
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    have e0 : lv.toNat = 0 := by rw [hz]; rfl
    have h0 := h m
    rw [e0] at h0
    exact h0 hfr fun _ _ _ _ => rfl
  yul_vars
  rename_i w7 w8 h7 h8 hz tb
  subst w7 w8
  rw [bool_eq_zero, decide_eq_false_iff_not] at hz
  have hm0 : (m.write buf.toNat [UInt8.ofNat (1#256 : Word).toNat]).byte buf.toNat = 1 := by
    rw [Machine.byte_write, ite_eq_left (by simp)]
    simp
  have hf0 : WFrame3 m (m.write buf.toNat [UInt8.ofNat (1#256 : Word).toNat]) first dgs buf
      fr.length := fun i _ _ hi => Machine.byte_write_ne _ _ (by simpa using by omega)
  have hfr0 : Front3 (m.write buf.toNat [UInt8.ofNat (1#256 : Word).toNat]) first dgs fr :=
    fun k hk => At3.frame hF hD hk (hfr k hk) fun i hi =>
      Machine.byte_write_ne _ _ (by simpa using by omega)
  generalize m.write buf.toNat [UInt8.ofNat (1#256 : Word).toNat] = m0 at hm0 hf0 hfr0 ⊢
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (k : ℕ) (r : Word) (frk : List (Word × D3))
      (ck w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 : Word),
      l = [first, first + BitVec.ofNat 256 (32 * fr.length), dgs, buf, cur, T, r, first + BitVec.ofNat 256 (32 * frk.length), ck, w9, w10, w11, w12,
        w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23] ∧ r.toNat + k = lv.toNat ∧
      levels3 (sib3At env.calldata T) k (fr, cur) = (frk, ck) ∧ Front3 m1 first dgs frk ∧
      WFrame3 m m1 first dgs buf fr.length ∧ m1.byte buf.toNat = 1)
    ⟨0, lv, fr, cur, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, by omega, rfl, hfr0, hf0,
      hm0⟩ ?_
  rintro l m1 ⟨k, r, frk, ck, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22,
    w23, rfl, hrk, hlev, hfk, hwf, hb1⟩
  have hlen : frk.length ≤ fr.length := by
    have := levels3_length (sib3At env.calldata T) fr cur k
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
  rename_i v9 v10 v11 v12 hr0 h9 h10 h11 h12
  subst v9 v10 v11 v12
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (j : ℕ) (out : List (Word × D3))
      (cc w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 : Word),
      l = [first, first + BitVec.ofNat 256 (32 * fr.length), dgs, buf, cur, T, r, first + BitVec.ofNat 256 (32 * frk.length), cc,
        first + BitVec.ofNat 256 (32 * out.length), dgs + BitVec.ofNat 256 (96 * j), dgs + BitVec.ofNat 256 (96 * out.length), first + BitVec.ofNat 256 (32 * j), w13, w14, w15, w16, w17, w18,
        w19, w20, w21, w22, w23] ∧ out.length ≤ j ∧ j ≤ frk.length ∧
      level3 (sib3At env.calldata T) frk ck = (out ++ (level3 (sib3At env.calldata T) (frk.drop j) cc).1,
        (level3 (sib3At env.calldata T) (frk.drop j) cc).2) ∧
      Front3 m2 first dgs out ∧
      (∀ t, j ≤ t → t < frk.length → At3 m2 first dgs t (frk.getD t (0, 0, 0, 0))) ∧
      WFrame3 m m2 first dgs buf fr.length ∧ m2.byte buf.toNat = 1)
    ⟨0, [], ck, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, by simp, Nat.le_refl _,
      Nat.zero_le _, by simp, fun t ht => absurd ht (Nat.not_lt_zero _), fun t _ ht => hfk t ht,
      hwf, hb1⟩ ?_
  rintro l m2 ⟨j, out, cc, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, rfl, hoj, hjl,
    hlv, hfo, hrem, hwf2, hb2⟩
  have nA : ∀ t, t ≤ fr.length → (first + BitVec.ofNat 256 (32 * t)).toNat = first.toNat + 32 * t :=
    fun t ht => toNat_addLit (by omega)
  have gA : ∀ t, t ≤ fr.length → (dgs + BitVec.ofNat 256 (96 * t)).toNat = dgs.toNat + 96 * t :=
    fun t ht => toNat_addLit (by omega)
  yul_run
  · yul_vars
    rename_i hone _ _ _ _
    exact absurd hone (by decide)
  · -- the level is read: the next
    yul_vars
    rename_i hone v13 wr r' h13 hbk hwr hr'
    subst v13 wr r'
    rw [bool_ne_zero, decide_eq_true_iff, bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def,
      nA j (by omega), nA frk.length hlen] at hbk
    have hj : j = frk.length := by omega
    rw [hj, List.drop_length, level3] at hlv
    refine fun _ => ⟨k + 1, r + ~~~0#256, out, cc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl,
      ?_, ?_, hfo, hwf2, hb2⟩
    · rw [pred_toNat hr0]
      have : r.toNat ≠ 0 := fun e => hr0 (BitVec.eq_of_toNat_eq e)
      omega
    · rw [levels3, hlev, hlv, List.append_nil]
  · -- siblings of the proof
    yul_vars
    rename_i hone v13 n sd rd pf cs ss sb cc' inp wr outp h13 hnb t1 hn hsd hrd t2 hpf hc hcs hss t3 t4 t5 t6 t7 hsb t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 hcc hinp t18 hwr houtp
    subst v13 rd pf cs ss sb cc' inp wr outp
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, nA j (by omega), nA frk.length hlen] at hnb
    have hj : j < frk.length := by omega
    obtain ⟨e0, e1, e2, e3⟩ := hrem j (Nat.le_refl _) hj
    have hdrop : frk.drop j = (n, m2.load (dgs + BitVec.ofNat 256 (96 * j)), m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256), m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256)) :: frk.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj, hn, e0, e1, e2, e3, List.getD_eq_getElem _ _ hj]
    have gj := gA j (by omega)
    have gj1 : (dgs + BitVec.ofNat 256 (96 * j) + 32#256).toNat = dgs.toNat + 96 * j + 32 := by
      rw [toNat_addLit (by omega), gj]
    have gj2 : (dgs + BitVec.ofNat 256 (96 * j) + 64#256).toNat = dgs.toNat + 96 * j + 64 := by
      rw [toNat_addLit (by omega), gj]
    have go := gA out.length (by omega)
    have go1 : (dgs + BitVec.ofNat 256 (96 * out.length) + 32#256).toNat = dgs.toNat + 96 * out.length + 32 := by
      rw [toNat_addLit (by omega), go]
    have go2 : (dgs + BitVec.ofNat 256 (96 * out.length) + 64#256).toNat = dgs.toNat + 96 * out.length + 64 := by
      rw [toNat_addLit (by omega), go]
    have no := nA out.length (by omega)
    rw [show (65#256 : Word).toNat = 65 from rfl]
    rw [bool_ne_zero, decide_eq_true_iff] at hc
    have hnp : ∀ n' d' r', frk.drop (j + 1) = (n', d') :: r' →
        ¬(n &&& 1#256 = 0#256 ∧ n' = n + 1#256) := by
      rintro n' d' r' hd ⟨hev, hn'⟩
      have hj1 : j + 1 < frk.length := by
        by_contra hge
        rw [List.drop_eq_nil_of_le (by omega)] at hd
        exact absurd hd (List.cons_ne_nil _ _).symm
      have hg : frk.getD (j + 1) (0, 0, 0, 0) = (n', d') := by
        rw [List.getD_eq_getElem _ _ hj1]
        have := List.drop_eq_getElem_cons hj1
        rw [hd] at this
        exact (List.cons.inj this).1.symm
      refine absurd hc ?_
      refine fun hz => absurd hz ?_
      have a := nA (j + 1) (by omega)
      have b := nA frk.length hlen
      rw [ptr_succ, (hrem (j + 1) (by omega) hj1).1, hg, hsd, side_even hev]
      exact and3_ne (decide_eq_true rfl) (decide_eq_true (by rw [BitVec.lt_def]; omega))
        (decide_eq_true hn')
    rw [show wordOfBytes (readBytes env.calldata (BitVec.toNat (cc)) 32) &&& 115792089237316195423570985008687907853269984665640564039457584007913129574400#256 = sibAt env.calldata cc from rfl,
      show wordOfBytes (readBytes env.calldata (BitVec.toNat (cc + T)) 32) &&& 115792089237316195423570985008687907853269984665640564039457584007913129574400#256 = sibAt env.calldata (cc + T) from rfl,
      show wordOfBytes (readBytes env.calldata (BitVec.toNat (cc + T + T)) 32) &&& 115792089237316195423570985008687907853269984665640564039457584007913129574400#256 = sibAt env.calldata (cc + T + T) from rfl]
    obtain ⟨y1, y2, h12, hpar⟩ := side_buf n (m2.load (dgs + BitVec.ofNat 256 (96 * j))) (sibAt env.calldata cc) buf sd hsd
    obtain ⟨M1, E1, l1, by1, f1⟩ := tree_step hB h12 hb2 (o := dgs + BitVec.ofNat 256 (96 * out.length)) (by omega)
    rw [E1]
    have v1 : M1.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256) = m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256) :=
      load_kept fun i _ _ => f1 i (by omega) (by omega)
    rw [v1]
    obtain ⟨y1', y2', h12', hpar'⟩ := side_buf n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256)) (sibAt env.calldata (cc + T)) buf sd hsd
    obtain ⟨M2, E2, l2, by2, f2⟩ := tree_step hB h12' by1 (o := dgs + BitVec.ofNat 256 (96 * out.length) + 32#256) (by omega)
    rw [E2]
    have v2 : M2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256) = m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256) := by
      rw [load_kept fun i _ _ => f2 i (by omega) (by omega),
        load_kept fun i _ _ => f1 i (by omega) (by omega)]
    rw [v2]
    obtain ⟨y1'', y2'', h12'', hpar''⟩ := side_buf n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256)) (sibAt env.calldata (cc + T + T)) buf sd hsd
    obtain ⟨M3, E3, l3, by3, f3⟩ := tree_step hB h12'' by2 (o := dgs + BitVec.ofNat 256 (96 * out.length) + 64#256) (by omega)
    rw [E3]
    obtain ⟨c1, c2, c3⟩ := turn3_mem (m := m) (M4 := M3.store (first + BitVec.ofNat 256 (32 * out.length)) (n >>> 1)) (j := j)
      (j' := j + 1) (vn := n >>> 1) (p0 := parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j))) (sibAt env.calldata cc)) (p1 := parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256)) (sibAt env.calldata (cc + T))) (p2 := parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256)) (sibAt env.calldata (cc + T + T)))
      hF hD hB hFD hBF hBD hlen (by omega) (by omega) (by omega) hfo hrem hwf2
      ⟨Machine.load_store _ _ _,
        by rw [Machine.load_store_ne _ _ (by omega),
          load_kept fun i _ _ => f3 i (by omega) (by omega),
          load_kept fun i _ _ => f2 i (by omega) (by omega), l1, ← hpar],
        by rw [Machine.load_store_ne _ _ (by omega),
          load_kept fun i _ _ => f3 i (by omega) (by omega), l2, ← hpar'],
        by rw [Machine.load_store_ne _ _ (by omega), l3, ← hpar'']⟩
      (fun i h1 h2 h3 => by
        rw [Machine.byte_store_ne _ _ (by omega), f3 i h1 (by omega), f2 i h1 (by omega),
          f1 i h1 (by omega)])
    have by4 : (M3.store (first + BitVec.ofNat 256 (32 * out.length)) (n >>> 1)).byte buf.toNat = 1 := by
      rw [Machine.byte_store_ne _ _ (by omega)]
      exact by3
    rw [ptr_succ, ptr_succ, g_succ, g_succ, show out.length + 1 = (out ++ [(n >>> 1,
      parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j))) (sibAt env.calldata cc), parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256)) (sibAt env.calldata (cc + T)), parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256)) (sibAt env.calldata (cc + T + T)))]).length from by simp]
    refine fun _ => ⟨j + 1, _, cc + 30#256, _, _, _, _, _, _, _, _, _, _, _, rfl, by simp; omega,
      hj, ?_, c1, c2, c3, by4⟩
    rw [hlv, hdrop, level3_lone _ _ hnp, List.append_assoc]
    rfl
  · -- the neighbours
    yul_vars
    rename_i hone v13 n sd rd pf v20 v21 v22 v23 rd2 inp wr outp h13 hnb t1 hn hsd hrd t2 hpf hc t3 h20 h21 t4 t5 h22 h23 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 hrd2 hinp t6 hwr houtp
    subst v13 rd pf v20 v21 v22 v23 rd2 inp wr outp
    rw [bool_eq_zero, decide_eq_false_iff_not, bool_eq_zero, decide_eq_false_iff_not, not_not,
      BitVec.lt_def, nA j (by omega), nA frk.length hlen] at hnb
    have hj : j < frk.length := by omega
    obtain ⟨e0, e1, e2, e3⟩ := hrem j (Nat.le_refl _) hj
    have hdrop : frk.drop j = (n, m2.load (dgs + BitVec.ofNat 256 (96 * j)), m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256), m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256)) :: frk.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj, hn, e0, e1, e2, e3, List.getD_eq_getElem _ _ hj]
    have gj := gA j (by omega)
    have gj1 : (dgs + BitVec.ofNat 256 (96 * j) + 32#256).toNat = dgs.toNat + 96 * j + 32 := by
      rw [toNat_addLit (by omega), gj]
    have gj2 : (dgs + BitVec.ofNat 256 (96 * j) + 64#256).toNat = dgs.toNat + 96 * j + 64 := by
      rw [toNat_addLit (by omega), gj]
    have go := gA out.length (by omega)
    have go1 : (dgs + BitVec.ofNat 256 (96 * out.length) + 32#256).toNat = dgs.toNat + 96 * out.length + 32 := by
      rw [toNat_addLit (by omega), go]
    have go2 : (dgs + BitVec.ofNat 256 (96 * out.length) + 64#256).toNat = dgs.toNat + 96 * out.length + 64 := by
      rw [toNat_addLit (by omega), go]
    have no := nA out.length (by omega)
    rw [show (65#256 : Word).toNat = 65 from rfl]
    rw [bool_eq_zero, decide_eq_false_iff_not] at hc
    obtain ⟨c1, c2, c3⟩ := and3_true hc
    rw [decide_eq_true_iff] at c1 c2 c3
    have hev : n &&& 1#256 = 0#256 := by
      by_contra hod
      rw [hsd, side_odd hod] at c1
      exact absurd c1 (by decide)
    rw [ptr_succ, BitVec.lt_def, nA (j + 1) (by omega), nA frk.length hlen] at c2
    have hj1 : j + 1 < frk.length := by omega
    obtain ⟨q0, q1, q2, q3⟩ := hrem (j + 1) (by omega) hj1
    rw [ptr_succ, q0] at c3
    have hdrop1 : frk.drop (j + 1) = (n + 1#256, (frk.getD (j + 1) (0, 0, 0, 0)).2) :: frk.drop (j + 2) := by
      rw [List.drop_eq_getElem_cons hj1, ← c3, List.getD_eq_getElem _ _ hj1]
    have e1b : (buf + 1#256).toNat = buf.toNat + 1 := toNat_addLit (by omega)
    have gk := gA (j + 1) (by omega)
    have gk1 : (dgs + BitVec.ofNat 256 (96 * (j + 1)) + 32#256).toNat = dgs.toNat + 96 * (j + 1) + 32 := by
      rw [toNat_addLit (by omega), gk]
    have gk2 : (dgs + BitVec.ofNat 256 (96 * (j + 1)) + 64#256).toNat = dgs.toNat + 96 * (j + 1) + 64 := by
      rw [toNat_addLit (by omega), gk]
    rw [g_succ dgs j, g_succ32 dgs j, g_succ64 dgs j]
    have r0 : (m2.store (buf + 1#256) (m2.load (dgs + BitVec.ofNat 256 (96 * j)))).load (dgs + BitVec.ofNat 256 (96 * (j + 1))) = (frk.getD (j + 1) (0, 0, 0, 0)).2.1 := by
      rw [Machine.load_store_ne _ _ (by omega)]
      exact q1
    rw [r0]
    obtain ⟨M1, E1, l1, by1, f1⟩ := tree_step (y1 := m2.load (dgs + BitVec.ofNat 256 (96 * j))) (y2 := (frk.getD (j + 1) (0, 0, 0, 0)).2.1) hB
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hb2 (o := dgs + BitVec.ofNat 256 (96 * out.length)) (by omega)
    rw [E1]
    have v1 : M1.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256) = m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256) :=
      load_kept fun i _ _ => f1 i (by omega) (by omega)
    rw [v1]
    have r1 : (M1.store (buf + 1#256) (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256))).load (dgs + BitVec.ofNat 256 (96 * (j + 1)) + 32#256) = (frk.getD (j + 1) (0, 0, 0, 0)).2.2.1 := by
      rw [Machine.load_store_ne _ _ (by omega),
        load_kept fun i _ _ => f1 i (by omega) (by omega)]
      exact q2
    rw [r1]
    obtain ⟨M2, E2, l2, by2, f2⟩ := tree_step (y1 := m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256)) (y2 := (frk.getD (j + 1) (0, 0, 0, 0)).2.2.1) hB
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) by1 (o := dgs + BitVec.ofNat 256 (96 * out.length) + 32#256) (by omega)
    rw [E2]
    have v2 : M2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256) = m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256) := by
      rw [load_kept fun i _ _ => f2 i (by omega) (by omega),
        load_kept fun i _ _ => f1 i (by omega) (by omega)]
    rw [v2]
    have r2 : (M2.store (buf + 1#256) (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256))).load (dgs + BitVec.ofNat 256 (96 * (j + 1)) + 64#256) = (frk.getD (j + 1) (0, 0, 0, 0)).2.2.2 := by
      rw [Machine.load_store_ne _ _ (by omega),
        load_kept fun i _ _ => f2 i (by omega) (by omega),
        load_kept fun i _ _ => f1 i (by omega) (by omega)]
      exact q3
    rw [r2]
    obtain ⟨M3, E3, l3, by3, f3⟩ := tree_step (y1 := m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256)) (y2 := (frk.getD (j + 1) (0, 0, 0, 0)).2.2.2) hB
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) by2 (o := dgs + BitVec.ofNat 256 (96 * out.length) + 64#256) (by omega)
    rw [E3]
    have key : ∀ d e : Word,
        dmask (wordOfBytes (keccak256 (1 :: (bytesOfWord d ++ bytesOfWord e)))) = parentW n d e :=
      fun d e => by rw [parentW, ite_eq_left hev]; rfl
    obtain ⟨d1, d2, d3⟩ := turn3_mem (m := m) (M4 := M3.store (first + BitVec.ofNat 256 (32 * out.length)) (n >>> 1)) (j := j)
      (j' := j + 2) (vn := n >>> 1) (p0 := parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j))) (frk.getD (j + 1) (0, 0, 0, 0)).2.1) (p1 := parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256)) (frk.getD (j + 1) (0, 0, 0, 0)).2.2.1) (p2 := parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256)) (frk.getD (j + 1) (0, 0, 0, 0)).2.2.2)
      hF hD hB hFD hBF hBD hlen (by omega) (by omega) (by omega) hfo hrem hwf2
      ⟨Machine.load_store _ _ _,
        by rw [Machine.load_store_ne _ _ (by omega),
          load_kept fun i _ _ => f3 i (by omega) (by omega),
          load_kept fun i _ _ => f2 i (by omega) (by omega), l1]; exact key _ _,
        by rw [Machine.load_store_ne _ _ (by omega),
          load_kept fun i _ _ => f3 i (by omega) (by omega), l2]; exact key _ _,
        by rw [Machine.load_store_ne _ _ (by omega), l3]; exact key _ _⟩
      (fun i h1 h2 h3 => by
        rw [Machine.byte_store_ne _ _ (by omega), f3 i h1 (by omega), f2 i h1 (by omega),
          f1 i h1 (by omega)])
    have by4 : (M3.store (first + BitVec.ofNat 256 (32 * out.length)) (n >>> 1)).byte buf.toNat = 1 := by
      rw [Machine.byte_store_ne _ _ (by omega)]
      exact by3
    rw [ptr_succ first out.length, ptr_succ2 first j, g_succ2 dgs j, g_succ dgs out.length,
      show out.length + 1 = (out ++ [(n >>> 1,
      parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j))) (frk.getD (j + 1) (0, 0, 0, 0)).2.1, parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 32#256)) (frk.getD (j + 1) (0, 0, 0, 0)).2.2.1, parentW n (m2.load (dgs + BitVec.ofNat 256 (96 * j) + 64#256)) (frk.getD (j + 1) (0, 0, 0, 0)).2.2.2)]).length from by simp]
    refine fun _ => ⟨j + 2, _, cc, _, _, _, _, _, _, _, _, _, _, _, rfl, by simp; omega,
      hj1, ?_, d1, d2, d3, by4⟩
    rw [hlv, hdrop, hdrop1, level3_pair _ _ _ ⟨hev, rfl⟩, List.append_assoc]
    rfl

end ZkEvm
