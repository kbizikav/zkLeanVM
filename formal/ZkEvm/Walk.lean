module

public import ZkEvm.WalkMemory
public import ZkEvm.Util

@[expose] public section

/-!
# The one-tree walk

An entry is a node number and its digest. The key range ensures the sentinel is never a
sibling, and the zero padding ensures the next short calldata copy is a padded digest.
-/

namespace ZkEvm

open ZkLeanVM.Evm ZkStatement ZkLeanVM ZkLeanVM.Terminal

structure AtNode (m : Machine) (p : Word) (x : Word × Word) : Prop where
  index : m.load p = x.1
  digest : m.load (p + 32#256) = x.2
  range : x.1.toNat < 2 ^ 240
  padded : Low0 x.2

abbrev Front := Frontier AtNode 64

theorem AtNode.locality : EntryLocal AtNode 64 := by
  intro m m' p x h e
  have e0 := e 0 (by decide)
  rw [BitVec.add_zero] at e0
  exact ⟨e0.trans h.index, (e 32 (by decide)).trans h.digest, h.range, h.padded⟩

theorem shr_index {n : Word} (h : n.toNat < 2 ^ 240) : (n >>> 1).toNat < 2 ^ 240 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private theorem advanceNode {m m' : Machine} {buf out n d : Word}
    (hout : out.toNat + 64 ≤ 2 ^ 32) (hB : buf.toNat + 65 ≤ 2 ^ 32)
    (ho : OutsideBuffer buf out) (hb : HashBuffer m buf)
    (hn : n.toNat < 2 ^ 240) (hd : Low0 d)
    (step : Changes (m.store out (n >>> 1)) m' buf (out + 32#256).toNat
      ((out + 32#256).toNat + 32) ∧ m'.load (out + 32#256) = d) :
    Changes m m' buf out.toNat (out.toNat + 64) ∧ AtNode m' out (n >>> 1, d) := by
  have h0 := hb.store hB ho (n >>> 1)
  have n32 : (out + 32#256).toNat = out.toNat + 32 := toNat_addLit (by omega)
  have h := h0.join step.1 (by omega) (by omega)
  rw [n32, Nat.add_assoc] at h
  exact ⟨h, (step.1.load ho (by omega)).trans (Machine.load_store _ _ _), step.2, shr_index hn, hd⟩

private theorem test_pair {a n : Word} : a - n + ~~~0#256 = 0#256 ↔ a = n + 1#256 := by
  bv_omega

variable {R : Array UInt8 → Prop} {env : Env} {m : Machine}

theorem slotAt_append {α : Type} (p : Word) (s : ℕ) (l : List α) (x : α) :
    slotAt p s l.length + BitVec.ofNat 256 s = slotAt p s (l ++ [x]).length := by
  rw [slotAt_succ, List.length_append, List.length_singleton]

theorem slotAt_two (p : Word) (s j : ℕ) :
    slotAt p s j + BitVec.ofNat 256 (s + s) = slotAt p s (j + 2) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, slotAt_succ, slotAt_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
/-- `walk` compacts each successive level of the frontier in place and returns its end and the
cursor after the last proof sibling. -/
theorem usr_walk_spec {first end_ buf cur lv : Word} {fr : List (Word × Word)}
    {Q : List Word → Machine → Prop}
    (hend : end_ = slotAt first 64 fr.length)
    (hs : WalkSpace first buf (64 * fr.length))
    (hb : HashBuffer m buf) (hfr : Front m first fr)
    (h : ∀ m', Front m' first (levels (sibAt env.calldata) lv.toNat (fr, cur)).1 →
      WFrame m m' first buf (64 * fr.length) →
      Q [slotAt first 64 (levels (sibAt env.calldata) lv.toNat (fr, cur)).1.length,
        (levels (sibAt env.calldata) lv.toNat (fr, cur)).2] m') :
    SCall R env usr_walk [first, end_, cur, lv, buf] m Q := by
  subst end_
  refine SCall.intro ?_
  simp only [usr_walk, Nat.reduceSub, List.reduceReplicate, List.cons_append, List.nil_append]
  yul_run
  · yul_vars
    rename_i v7 v8 v5 v6 _ _ _ _ hz
    subst v7 v8 v5 v6
    rw [bool_ne_zero, decide_eq_true_iff] at hz
    subst lv
    exact h m hfr ⟨hb, fun _ _ _ => rfl⟩
  yul_vars
  rename_i v7 v8 v5 v6 _ _ _ _ _
  subst v7 v8 v5 v6
  refine SExecs.loop ?_
  refine STurns.inv (fun l m1 => ∃ (k : ℕ) (r : Word) (frk : List (Word × Word))
      (ck w9 w10 w11 w12 : Word),
      l = [first, slotAt first 64 fr.length, cur, r, buf, slotAt first 64 frk.length, ck,
        buf + 1#256, buf + 33#256, w9, w10, w11, w12] ∧ r.toNat + k = lv.toNat ∧
      levels (sibAt env.calldata) k (fr, cur) = (frk, ck) ∧ Front m1 first frk ∧
      WFrame m m1 first buf (64 * fr.length))
    ⟨0, lv, fr, cur, _, _, _, _, rfl, by omega, rfl, hfr, hb, fun _ _ _ => rfl⟩ ?_
  rintro l m1 ⟨k, r, frk, ck, w9, w10, w11, w12, rfl, hrk, hlev, hfk, hwf⟩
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
  rename_i v9 v10 hr _ _ _
  subst v9 v10
  refine SExecs.loop ?_
  refine STurns.inv (fun l m2 => ∃ (j : ℕ) (acc : List (Word × Word)) (cc w11 w12 : Word),
      l = [first, slotAt first 64 fr.length, cur, r, buf, slotAt first 64 frk.length, cc,
        buf + 1#256, buf + 33#256, slotAt first 64 acc.length, slotAt first 64 j, w11, w12] ∧
      WalkPass AtNode (level (sibAt env.calldata)) 64 fr.length m m2 first buf frk acc j ck cc)
    ⟨0, [], ck, w11, w12, by simp [slotAt],
      WalkPass.begin hs AtNode.locality hlen hfk hwf⟩ ?_
  rintro l m2 ⟨j, acc, cc, w11, w12, rfl, hp⟩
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
    rw [hj, List.drop_length, level, List.append_nil] at he
    refine fun _ => ⟨k + 1, r + ~~~0#256, acc, cc, _, _, _, _, rfl, ?_, ?_, hp.written, hp.frame⟩
    · rw [pred_toNat hr]
      have : r.toNat ≠ 0 := fun e => hr (BitVec.eq_of_toNat_eq e)
      omega
    · rw [levels, hlev, he]
  all_goals
    yul_vars
    with_reducible subst_vars
    have hlt : Evm.bool (decide (slotAt first 64 j < slotAt first 64 frk.length)) ≠ 0 :=
      by with_reducible assumption
    rw [bool_ne_zero, decide_eq_true_iff, BitVec.lt_def, nj, nf] at hlt
    have hj : j < frk.length := by omega
    obtain ⟨n, d, hdrop, hnd⟩ := hp.current hj
    have eN : m2.load (slotAt first 64 j) = n := hnd.index
    simp only [eN] at *
    have hF := hs.frontier
    have no := hs.slot (i := acc.length) (by omega)
    have no32 : (slotAt first 64 acc.length + 32#256).toNat =
        first.toNat + 64 * acc.length + 32 := by rw [toNat_addLit (by omega), no]
    have nr32 : (slotAt first 64 j + 32#256).toNat =
        first.toNat + 64 * j + 32 := by rw [toNat_addLit (by omega), nj]
    have hwo := hs.outside (p := slotAt first 64 acc.length) (by omega) (by omega)
    have hwd := hs.outside (p := slotAt first 64 acc.length + 32#256) (by omega) (by omega)
    have hi := hp.frame.ready.store hs.scratch hwo (n >>> 1)
    have ed : (m2.store (slotAt first 64 acc.length) (n >>> 1)).load
        (slotAt first 64 j + 32#256) = d :=
      (Machine.load_store_ne _ _ (by omega)).trans hnd.digest
    have hout : (slotAt first 64 acc.length).toNat + 64 ≤ 2 ^ 32 := by omega
    have peek := (hp.peek hs (by decide) hlen hj (n >>> 1)).2
  · rename_i hodd
    change n &&& 1#256 ≠ 0#256 at hodd
    have hw := copyLeft_spec hi.ready hs.scratch hwd ed hnd.padded env.calldata cc
    obtain ⟨hc, hx⟩ := advanceNode hout hs.scratch hwo hp.frame.ready hnd.range (low0_dmask _) hw
    have next := hp.advance hs AtNode.locality hlen (Nat.lt_succ_self j) hj (next := cc + 30#256)
      hc hx (by
        rw [hdrop, level_lone _ _ (fun _ _ _ _ h => hodd h.1), parentW, ite_eq_right hodd]
        rfl)
    rw [slotAt_append first 64 acc (n >>> 1, nodeW (sibAt env.calldata cc) d), slotAt_succ]
    exact fun _ => ⟨j + 1, _, _, _, _, rfl, next⟩
  · rename_i heven hpair
    rw [bool_ne_zero, decide_eq_true_iff, peek, test_pair] at hpair
    obtain ⟨d', hj', hdrop', hd'⟩ := hp.pair AtNode.index hj hnd.range hpair
    have nr96 : (slotAt first 64 j + 96#256).toNat =
        first.toNat + 64 * j + 96 := by rw [toNat_addLit (by omega), nj]
    have hrd := hs.outside (p := slotAt first 64 j + 96#256) (by omega) (by omega)
    have ed' : (m2.store (slotAt first 64 acc.length) (n >>> 1)).load
        (slotAt first 64 j + 96#256) = d' := by
      rw [Machine.load_store_ne _ _ (by omega),
        show slotAt first 64 j + 96#256 = slotAt first 64 (j + 1) + 32#256 from by
          rw [← slotAt_succ, BitVec.add_assoc]; rfl]
      exact hd'.digest
    have hw := pairDigest_spec hi.ready hs.scratch hwd hrd ed ed' hnd.padded hd'.padded
    obtain ⟨hc, hx⟩ := advanceNode hout hs.scratch hwo hp.frame.ready hnd.range (low0_dmask _) hw
    have next := hp.advance hs AtNode.locality hlen (show j < j + 2 from by omega) hj' (next := cc)
      hc hx (by rw [hdrop, hdrop', level_pair _ _ _ ⟨heven, rfl⟩]; rfl)
    rw [slotAt_append first 64 acc (n >>> 1, nodeW d d'), show slotAt first 64 j + 128#256 =
      slotAt first 64 (j + 2) from slotAt_two first 64 j]
    exact fun _ => ⟨j + 2, _, _, _, _, rfl, next⟩
  · rename_i heven hlone
    change n &&& 1#256 = 0#256 at heven
    rw [bool_eq_zero, decide_eq_false_iff_not, peek, test_pair] at hlone
    have hw := copyRight_spec hi.ready hs.scratch hwd ed hnd.padded env.calldata cc
    obtain ⟨hc, hx⟩ := advanceNode hout hs.scratch hwo hp.frame.ready hnd.range (low0_dmask _) hw
    have next := hp.advance hs AtNode.locality hlen (Nat.lt_succ_self j) hj (next := cc + 30#256)
      hc hx (by rw [hdrop, level_lone _ _ (hp.lone AtNode.index hlone), parentW, ite_eq_left heven]; rfl)
    rw [slotAt_append first 64 acc (n >>> 1, nodeW d (sibAt env.calldata cc)), slotAt_succ]
    exact fun _ => ⟨j + 1, _, _, _, _, rfl, next⟩

end ZkEvm
