module

public import ZkEvm.Walk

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

/-- The packed frontier stores one index followed by three padded digests. -/
structure At3 (m : Machine) (p : Word) (x : Word × D3) : Prop where
  index : m.load p = x.1
  d0 : m.load (p + 32#256) = x.2.1
  d1 : m.load (p + 64#256) = x.2.2.1
  d2 : m.load (p + 96#256) = x.2.2.2
  range : x.1.toNat < 2 ^ 240
  low0 : Low0 x.2.1
  low1 : Low0 x.2.2.1
  low2 : Low0 x.2.2.2

abbrev Front3 := Frontier At3 128

theorem At3.locality : EntryLocal At3 128 := by
  intro m m' p x h e
  have e0 := e 0 (by decide)
  rw [BitVec.add_zero] at e0
  exact ⟨e0.trans h.index, (e 32 (by decide)).trans h.d0, (e 64 (by decide)).trans h.d1,
    (e 96 (by decide)).trans h.d2, h.range, h.low0, h.low1, h.low2⟩

/-- A digest is computed after the preceding fields of this output entry may have been
written. In particular the write position may coincide with the read position. -/
private def WritesDigest (m : Machine) (buf out : Word) (k : ℕ)
    (f : Machine → Machine) (d : Word) : Prop :=
  Low0 d ∧ ∀ M, Changes m M buf out.toNat (out.toNat + k) →
    Changes M (f M) buf (out + BitVec.ofNat 256 k).toNat ((out + BitVec.ofNat 256 k).toNat + 32) ∧
      (f M).load (out + BitVec.ofNat 256 k) = d

/-- The input either has just this entry, or also its adjacent sibling. -/
private structure TurnSpace (buf out rd : Word) (size : ℕ) : Prop where
  scratch : buf.toNat + 65 ≤ 2 ^ 32
  order : out.toNat ≤ rd.toNat
  endOfRead : rd.toNat + size ≤ 2 ^ 32
  apart : buf.toNat + 65 ≤ out.toNat ∨ rd.toNat + size ≤ buf.toNat

variable {m M : Machine} {buf out rd d s : Word} {size k : ℕ}

private theorem TurnSpace.outside (hs : TurnSpace buf out rd size) (hk : k + 32 ≤ size) :
    OutsideBuffer buf (out + BitVec.ofNat 256 k) := by
  obtain ⟨_, _, _, _⟩ := hs
  unfold OutsideBuffer
  rw [toNat_addLit (by omega)]
  omega

private theorem TurnSpace.read (hs : TurnSpace buf out rd size)
    (h : Changes m M buf out.toNat (out.toNat + k)) {i : ℕ}
    (hi : k ≤ i) (he : i + 32 ≤ size) :
    M.load (rd + BitVec.ofNat 256 i) = m.load (rd + BitVec.ofNat 256 i) := by
  obtain ⟨_, _, _, _⟩ := hs
  have e : (rd + BitVec.ofNat 256 i).toNat = rd.toNat + i := toNat_addLit (by omega)
  exact h.load (by unfold OutsideBuffer; omega) (by omega)

private theorem TurnSpace.copyLeft (hs : TurnSpace buf out rd size) (hk : k + 32 ≤ size)
    (hd : m.load (rd + BitVec.ofNat 256 k) = d) (ld : Low0 d) (cd : Array UInt8) (c : Word) :
    WritesDigest m buf out k
      (fun M => ZkEvm.copyLeft M buf (out + BitVec.ofNat 256 k) (rd + BitVec.ofNat 256 k) cd c)
      (nodeW (sibAt cd c) d) :=
  ⟨low0_dmask _, fun _ h => copyLeft_spec h.ready hs.scratch (hs.outside hk)
    ((hs.read h (Nat.le_refl _) hk).trans hd) ld cd c⟩

private theorem TurnSpace.copyRight (hs : TurnSpace buf out rd size) (hk : k + 32 ≤ size)
    (hd : m.load (rd + BitVec.ofNat 256 k) = d) (ld : Low0 d) (cd : Array UInt8) (c : Word) :
    WritesDigest m buf out k
      (fun M => ZkEvm.copyRight M buf (out + BitVec.ofNat 256 k) (rd + BitVec.ofNat 256 k) cd c)
      (nodeW d (sibAt cd c)) :=
  ⟨low0_dmask _, fun _ h => copyRight_spec h.ready hs.scratch (hs.outside hk)
    ((hs.read h (Nat.le_refl _) hk).trans hd) ld cd c⟩

private theorem TurnSpace.pair (hs : TurnSpace buf out rd size) (hk : 128 + k + 32 ≤ size)
    (hd : m.load (rd + BitVec.ofNat 256 k) = d)
    (he : m.load (rd + 128#256 + BitVec.ofNat 256 k) = s)
    (ld : Low0 d) (ls : Low0 s) :
    WritesDigest m buf out k
      (fun M => pairDigest M buf (out + BitVec.ofNat 256 k) (rd + BitVec.ofNat 256 k)
        (rd + BitVec.ofNat 256 (128 + k)))
      (nodeW d s) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at he
  have hread : OutsideBuffer buf (rd + BitVec.ofNat 256 (128 + k)) := by
    obtain ⟨_, _, _, _⟩ := hs
    unfold OutsideBuffer
    rw [toNat_addLit (by omega)]
    omega
  refine ⟨low0_dmask _, fun _ h => pairDigest_spec h.ready hs.scratch
    (hs.outside (by omega)) hread ?_ ?_ ld ls⟩
  · exact (hs.read h (Nat.le_refl _) (by omega)).trans hd
  · exact (hs.read h (by omega) hk).trans he

private theorem advance3 {f g h : Machine → Machine} {n x y z : Word}
    (hs : TurnSpace buf out rd size) (hk : 128 ≤ size) (hb : HashBuffer m buf)
    (hn : n.toNat < 2 ^ 240)
    (h1 : WritesDigest m buf out 32 f x) (h2 : WritesDigest m buf out 64 g y)
    (h3 : WritesDigest m buf out 96 h z) :
    Changes m (h (g (f (m.store out (n >>> 1))))) buf out.toNat (out.toNat + 128) ∧
    At3 (h (g (f (m.store out (n >>> 1))))) out (n >>> 1, x, y, z) := by
  have := hs.order
  have := hs.endOfRead
  have := hs.apart
  have n32 : (out + 32#256).toNat = out.toNat + 32 := toNat_addLit (by omega)
  have n64 : (out + 64#256).toNat = out.toNat + 64 := toNat_addLit (by omega)
  have n96 : (out + 96#256).toNat = out.toNat + 96 := toNat_addLit (by omega)
  have ho : OutsideBuffer buf out := by unfold OutsideBuffer; omega
  have ho32 := hs.outside (k := 32) (by omega)
  have ho64 := hs.outside (k := 64) (by omega)
  have t0 := hb.store hs.scratch ho (n >>> 1)
  obtain ⟨h32, d32⟩ := h1.2 _ t0
  have t1 := t0.join h32 (by omega) (by omega)
  rw [n32, Nat.add_assoc] at t1
  obtain ⟨h64, d64⟩ := h2.2 _ t1
  have t2 := t1.join h64 (by omega) (by omega)
  rw [n64, Nat.add_assoc] at t2
  obtain ⟨h96, d96⟩ := h3.2 _ t2
  have t3 := t2.join h96 (by omega) (by omega)
  rw [n96, Nat.add_assoc] at t3
  refine ⟨t3, ?_, ?_, ?_, d96, shr_index hn, h1.1, h2.1, h3.1⟩
  · rw [h96.load ho (by omega), h64.load ho (by omega), h32.load ho (by omega), Machine.load_store]
  · rw [h96.load ho32 (by omega), h64.load ho32 (by omega), d32]
  · rw [h96.load ho64 (by omega), d64]

variable {R : Array UInt8 → Prop} {env : Env}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- `walk3` simultaneously compacts three trees and returns their common frontier end and the
first tree's proof cursor. -/
theorem usr_walk3_spec {first end_ buf cur T lv : Word} {fr : List (Word × D3)}
    {Q : List Word → Machine → Prop}
    (hend : end_ = slotAt first 128 fr.length)
    (hs : WalkSpace first buf (128 * fr.length))
    (hb : HashBuffer m buf) (hfr : Front3 m first fr)
    (h : ∀ m', Front3 m' first (levels3 (sib3At env.calldata T) lv.toNat (fr, cur)).1 →
      WFrame m m' first buf (128 * fr.length) →
      Q [slotAt first 128 (levels3 (sib3At env.calldata T) lv.toNat (fr, cur)).1.length,
        (levels3 (sib3At env.calldata T) lv.toNat (fr, cur)).2] m') :
    SCall R env usr_walk3 [first, end_, cur, T, lv, buf] m Q := by
  subst end_
  refine SCall.intro ?_
  simp only [usr_walk3, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  · yul_vars
    rename_i v8 v9 v6 v7 _ _ _ _ hz
    subst v8 v9 v6 v7
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    subst lv
    exact h m hfr ⟨hb, fun _ _ _ => rfl⟩
  yul_vars
  rename_i v8 v9 v6 v7 v10 _ _ _ _ _ _
  subst v8 v9 v6 v7 v10
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (k : ℕ) (r : Word) (frk : List (Word × D3))
      (ck w11 w12 w13 w14 w15 : Word),
      l = [first, slotAt first 128 fr.length, cur, T, r, buf, slotAt first 128 frk.length, ck,
        buf + 1#256, buf + 33#256, T + T, w11, w12, w13, w14, w15] ∧ r.toNat + k = lv.toNat ∧
      levels3 (sib3At env.calldata T) k (fr, cur) = (frk, ck) ∧ Front3 m1 first frk ∧
      WFrame m m1 first buf (128 * fr.length))
    ⟨0, lv, fr, cur, _, _, _, _, _, rfl, by omega, rfl, hfr, hb, fun _ _ _ => rfl⟩ ?_
  rintro l m1 ⟨k, r, frk, ck, w11, w12, w13, w14, w15, rfl, hrk, hlev, hfk, hwf⟩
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
  rename_i v11 v12 hr _ _ _
  subst v11 v12
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (j : ℕ) (acc : List (Word × D3)) (cc w13 w14 w15 : Word),
      l = [first, slotAt first 128 fr.length, cur, T, r, buf, slotAt first 128 frk.length, cc,
        buf + 1#256, buf + 33#256, T + T, slotAt first 128 acc.length, slotAt first 128 j,
        w13, w14, w15] ∧
      WalkPass At3 (level3 (sib3At env.calldata T)) 128 fr.length m m2 first buf frk acc j ck cc)
    ⟨0, [], ck, w13, w14, w15, by simp [slotAt],
      WalkPass.begin hs At3.locality hlen hfk hwf⟩ ?_
  rintro l m2 ⟨j, acc, cc, w13, w14, w15, rfl, hp⟩
  have ho := hp.compact
  have hjl := hp.read
  have nj := hs.slot (i := j) (by omega)
  have nf := hs.slot hlen
  yul_run
  · yul_vars
    rename_i wr r' hdone ewr er'
    subst wr r'
    rw [bool_eq_zero, decide_eq_false_iff_not, BitVec.lt_def, nj, nf] at hdone
    have hj : j = frk.length := by omega
    have he := hp.result
    rw [hj, List.drop_length, level3, List.append_nil] at he
    refine fun _ => ⟨k + 1, r + ~~~0#256, acc, cc, _, _, _, _, _, rfl, ?_, ?_, hp.written, hp.frame⟩
    · rw [pred_toNat hr]
      have : r.toNat ≠ 0 := fun e => hr (BitVec.eq_of_toNat_eq e)
      omega
    · rw [levels3, hlev, he]
  all_goals
    yul_vars
    with_reducible subst_vars
    have hlt : Evm.bool (decide (slotAt first 128 j < slotAt first 128 frk.length)) ≠ 0 :=
      by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, nj, nf] at hlt
    have hj : j < frk.length := by omega
    obtain ⟨n, d, hdrop, hnd⟩ := hp.current hj
    have eN : m2.load (slotAt first 128 j) = n := hnd.index
    simp only [eN] at *
    have hF := hs.frontier
    have hA := hs.apart
    have no := hs.slot (i := acc.length) (by omega)
    have peek := (hp.peek hs (by decide) hlen hj (n >>> 1)).1
    have space (size : ℕ) (hsz : 128 * j + size ≤ 128 * frk.length) :
        TurnSpace buf (slotAt first 128 acc.length) (slotAt first 128 j) size :=
      ⟨hs.scratch, by omega, by omega, by omega⟩
  · rename_i hodd
    change n &&& 1#256 ≠ 0#256 at hodd
    have ts := space 128 (by omega)
    have hw0 := ts.copyLeft (k := 32) (by decide) hnd.d0 hnd.low0 env.calldata cc
    have hw1 := ts.copyLeft (k := 64) (by decide) hnd.d1 hnd.low1 env.calldata (cc + T)
    have hw2 := ts.copyLeft (k := 96) (by decide) hnd.d2 hnd.low2 env.calldata (cc + (T + T))
    obtain ⟨hc, hx⟩ := advance3 (n := n) ts (by decide) hp.frame.ready hnd.range hw0 hw1 hw2
    let p := par3 n d (sib3At env.calldata T cc)
    have ep : p = (nodeW (sibAt env.calldata cc) d.1, nodeW (sibAt env.calldata (cc + T)) d.2.1,
        nodeW (sibAt env.calldata (cc + (T + T))) d.2.2) := by
      simp only [p, par3, sib3At, parentW, ite_eq_right hodd, BitVec.add_assoc]
    rw [← ep] at hx
    have next := hp.advance hs At3.locality hlen (Nat.lt_succ_self j) hj (next := cc + 30#256)
      hc hx (by rw [hdrop, level3_lone _ _ (fun _ _ _ _ h => hodd h.1)])
    rw [slotAt_append first 128 acc (n >>> 1, p), slotAt_succ]
    exact fun _ => ⟨j + 1, _, _, _, _, _, rfl, next⟩
  · rename_i heven hlone
    change n &&& 1#256 = 0#256 at heven
    rw [bool_ne_zero, decide_eq_true_iff, show (0#256 : Word) = 0 from rfl, bool_eq_zero,
      decide_eq_false_iff_not, peek] at hlone
    have ts := space 128 (by omega)
    have hw0 := ts.copyRight (k := 32) (by decide) hnd.d0 hnd.low0 env.calldata cc
    have hw1 := ts.copyRight (k := 64) (by decide) hnd.d1 hnd.low1 env.calldata (cc + T)
    have hw2 := ts.copyRight (k := 96) (by decide) hnd.d2 hnd.low2 env.calldata (cc + (T + T))
    obtain ⟨hc, hx⟩ := advance3 (n := n) ts (by decide) hp.frame.ready hnd.range hw0 hw1 hw2
    let p := par3 n d (sib3At env.calldata T cc)
    have ep : p = (nodeW d.1 (sibAt env.calldata cc), nodeW d.2.1 (sibAt env.calldata (cc + T)),
        nodeW d.2.2 (sibAt env.calldata (cc + (T + T)))) := by
      simp only [p, par3, sib3At, parentW, ite_eq_left heven, BitVec.add_assoc]
    rw [← ep] at hx
    have next := hp.advance hs At3.locality hlen (Nat.lt_succ_self j) hj (next := cc + 30#256)
      hc hx (by rw [hdrop, level3_lone _ _ (hp.lone At3.index hlone)])
    rw [slotAt_append first 128 acc (n >>> 1, p), slotAt_succ]
    exact fun _ => ⟨j + 1, _, _, _, _, _, rfl, next⟩
  · rename_i heven hpair
    change n &&& 1#256 = 0#256 at heven
    rw [show (0#256 : Word) = 0 from rfl, bool_bool_zero, decide_eq_true_iff, peek] at hpair
    obtain ⟨d', hj', hdrop', hd'⟩ := hp.pair At3.index hj hnd.range hpair
    have ts := space 256 (by omega)
    have h0 := hd'.d0
    have h1 := hd'.d1
    have h2 := hd'.d2
    rw [← slotAt_succ] at h0 h1 h2
    have hw0 := ts.pair (k := 32) (by decide) hnd.d0 h0 hnd.low0 hd'.low0
    have hw1 := ts.pair (k := 64) (by decide) hnd.d1 h1 hnd.low1 hd'.low1
    have hw2 := ts.pair (k := 96) (by decide) hnd.d2 h2 hnd.low2 hd'.low2
    obtain ⟨hc, hx⟩ := advance3 (n := n) ts (by decide) hp.frame.ready hnd.range hw0 hw1 hw2
    have ep : par3 n d d' = (nodeW d.1 d'.1, nodeW d.2.1 d'.2.1, nodeW d.2.2 d'.2.2) := by
      simp only [par3, parentW, ite_eq_left heven]
    rw [← ep] at hx
    have next := hp.advance hs At3.locality hlen (show j < j + 2 from by omega) hj' (next := cc)
      hc hx (by rw [hdrop, hdrop', level3_pair _ _ _ ⟨heven, rfl⟩])
    rw [slotAt_append first 128 acc (n >>> 1, par3 n d d'), show slotAt first 128 j + 256#256 =
      slotAt first 128 (j + 2) from slotAt_two first 128 j]
    exact fun _ => ⟨j + 2, _, _, _, _, _, rfl, next⟩

end ZkEvm
