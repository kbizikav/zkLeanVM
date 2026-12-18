module

public import ZkGuest.Sumloop
public import ZkLeanVM.Chain.Transcript

@[expose] public section

/-!
# Replaying the guest's sponge calls and quadratic sumcheck

The relation below checks only the permutation inputs and outputs in the
log. The equations for the polynomial, the challenges, their order, and
the padding come from the guest's instruction proofs.
-/

namespace ZkGuest

open ZkStatement ZkStatement.Verifier ZkStatement.Rpm ZkLeanVM ZkLeanVM.Guest
open ZkLeanVM.Chain ZkLeanVM.Fs

/-- The same calls as `absorb`, with the whole state at each output.
A guest which retains only the capacity can discard the other half. -/
def Logged (π : List F → List F) (E : Edges) : ℕ → List F → List F → Prop
  | 0, _, _ => True
  | k + 1, st, xs => ∃ e ∈ E, e.1.toList = st.take 8 ++ xs.take 8 ∧
      e.2.toList = (π e.1.toList).take 16 ∧ Logged π E k e.2.toList (xs.drop 8)

variable {π : List F → List F} {E : Edges} {iv c xs : List F} {k : ℕ}

private theorem chunks_succ (hl : xs.length = 8 * (k + 1)) :
    chunks8 xs = xs.take 8 :: chunks8 (xs.drop 8) := by
  rw [chunks8]
  split
  · next h =>
    have h8 : xs.length = 8 := by unfold rate at h; omega
    rw [List.take_of_length_le h8.le, List.drop_eq_nil_of_le h8.le,
      ite_eq_right (by simp [List.isEmpty_iff, ← List.length_eq_zero_iff, h8]), chunks8]
    rfl
  · rfl

private theorem Logged.more {e : Edge} {steps : List Step}
    (h : Logged π E k e.2.toList xs) (hl : xs.length = 8 * k)
    (hs : Fs.Chain E iv c steps e) :
    ∃ b, Fs.Chain E iv c ((chunks8 xs).reverse.map absStep ++ steps) b ∧
      b.2.toList = absorb π k e.2.toList xs := by
  induction k generalizing e xs steps with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp hl
    rw [chunks8]
    exact ⟨e, hs, rfl⟩
  | succ k ih =>
    obtain ⟨a, ha, hi, ho, ht⟩ := h
    have h' : Fs.Chain E iv c (absStep (xs.take 8) :: steps) a := .step hs ha hi
    obtain ⟨b, hb, hs'⟩ := ih ht (by simp only [List.length_drop, hl]; omega) h'
    rw [chunks_succ hl, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc]
    refine ⟨b, hb, ?_⟩
    rwa [absorb, ← hi, ← ho]

theorem Logged.seed (h : Logged π E (k + 1) iv (c ++ xs)) (hi : iv.length = 8)
    (hc : c.length = 8) (hx : xs.length = 8 * k) :
    ∃ b, Fs.Chain E iv c ((chunks8 xs).reverse.map absStep) b ∧
      b.2.toList = absorb π (k + 1) iv (c ++ xs) := by
  rw [Logged, List.take_of_length_le hi.le, List.take_left' hc, List.drop_left' hc] at h
  obtain ⟨a, ha, hin, ho, ht⟩ := h
  obtain ⟨b, hb, hs⟩ := ht.more hx (Fs.Chain.first ha hin)
  rw [List.append_nil] at hb
  rw [absorb, List.take_of_length_le hi.le, List.take_left' hc, List.drop_left' hc, ← hin, ← ho]
  exact ⟨b, hb, hs⟩

private theorem slice_absorb {st : List F} (hl : xs.length = 8 * (k + 1)) :
    (absorb π (k + 1) st xs).drop 8 = sliceHash π k (st.take 8) xs := by
  induction k generalizing st xs with
  | zero =>
    rw [absorb, absorb, sliceHash, List.take_of_length_le (by omega : xs.length ≤ 8)]
  | succ k ih =>
    rw [absorb, ih (by simp only [List.length_drop, hl]; omega), sliceHash, List.take_take]
    rfl

theorem Logged.info {tag : List F} {a : StepInfo BClaim} (ht : tag.length = 8)
    (ha : a.claim.1.length = 21) (hc : a.cap.length = 8) (hs : a.statement.length = 8)
    (h : Logged π E 17 [136, 0, 0, 0, 0, 0, 0, 0] (infoCells tag a)) :
    InfoHash E tag a (hashInfo π tag a) := by
  have hx : (flatClaim a.claim ++ a.cap ++ a.statement).length = 8 * 16 := by
    rw [List.length_append, List.length_append, flatClaim_length ha, hc, hs]
  rw [infoCells, List.append_assoc tag, List.append_assoc tag] at h
  obtain ⟨b, hb, ho⟩ := h.seed rfl ht hx
  refine ⟨ha, hc, hs, b, hb, ?_⟩
  rw [rateY, rateOf, ho, slice_absorb (by rw [List.length_append, ht, hx])]
  simp only [hashInfo, infoCells, List.append_assoc]
  rfl

variable {m : Memory} {e : Edge}

private theorem Logged.two {x y rest : List F}
    (h : Logged π E (k + 2) e.2.toList (x ++ y ++ rest)) (hx : x.length = 8) (hy : y.length = 8) :
    ∃ a b, Reduction.Absorbed E e x a ∧ Reduction.Absorbed E a y b ∧
      b.2.toList = absorb π 2 e.2.toList (x ++ y) ∧ Logged π E k b.2.toList rest := by
  rw [List.append_assoc, Logged, List.take_left' hx, List.drop_left' hx] at h
  obtain ⟨a, ha, hi, ho, ht⟩ := h
  rw [Logged, List.take_left' hy, List.drop_left' hy] at ht
  obtain ⟨b, hb, hi', ho', ht'⟩ := ht
  refine ⟨a, b, ⟨ha, hi⟩, ⟨hb, hi'⟩, ?_, ht'⟩
  rw [absorb, List.take_left' hx, List.drop_left' hx, ← hi, ← ho, absorb, absorb,
    List.take_of_length_le hy.le, ← hi', ho']

theorem challenge_of_state {fs : F} (hs : e.2.toList = cells m fs 16) :
    Reduction.challenge e = ef m (fs + 8) := by
  apply Terminal.toList_inj
  have h : (Reduction.challenge e).toList = (rateY e).take 5 := by
    rw [rateY, rateOf_eq]
    rfl
  rw [h, rateY, rateOf, hs, drop_cells, cells_add m _ 5 3, take_cells_append, cells_five]

private theorem round_block {tp : F} (hz : cell m (tp + natToF 15) = 0) :
    cells m tp 8 ++ cells m (tp + natToF 8) 8 = cells m tp 15 ++ [0] := by
  rw [← cells_add, show 8 + 8 = 15 + 1 from rfl, cells_add]
  simp [cells, hz, natToF_zero]

private theorem embed_block (m : Memory) (tp : F) :
    embedEF (cells m tp 15) = efs m tp 3 := by
  rw [← flat_efs m tp 3]
  rfl

/-- The two absorbed chunks, challenge, and next transcript pointer all
come from the same round. The tail starts immediately after its padding. -/
private theorem Round.cons {fs target new target' r : F} {point : List EF} {final : EF}
    (h : Round π m 2 fs target new target' r) (hs : e.2.toList = cells m fs 16)
    (hlog : Logged π E (2 * (k + 1)) e.2.toList (cells m (cell m (fs + 16)) (16 * (k + 1))))
    (tail : ∀ b : Edge, b.2.toList = cells m new 16 →
      Logged π E (2 * k) b.2.toList (cells m (cell m (new + 16)) (16 * k)) →
      Reduction.Rounds E b (ef m target') point final) :
    Reduction.Rounds E e (ef m target) (ef m r :: point) final := by
  obtain ⟨_, ⟨rfl, hn, ht⟩, hz, hv, hv', hr⟩ := h
  let tp := cell m (fs + 16)
  rw [Nat.mul_succ, Nat.mul_succ, Nat.add_comm (16 * k), cells_add m _ 16, cells_add m tp 8 8]
    at hlog
  obtain ⟨a, b, hx, hy, ho, hl⟩ := hlog.two (length_cells _ _ _) (length_cells _ _ _)
  have hb : b.2.toList = cells m new 16 := by
    rw [ho, hs, hn, ← cells_add m tp 8 8]
  rw [hr, ← challenge_of_state hb]
  refine .step hx hy (round_block (tp := tp) (hz 15 (by decide) (by decide))) ?_ ?_
  · rwa [embed_block]
  · rw [embed_block, challenge_of_state hb, ← hv']
    exact tail b hb (by rw [ht]; exact hl)

private theorem efs_cons (m : Memory) (ch : F) (k : ℕ) :
    efs m ch (k + 1) = ef m ch :: efs m (ch + 5) k := by
  simp only [efs, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, natToF_zero,
    add_zero]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.mul_succ, natToF_add, show natToF 5 = 5 from rfl]
  rw [add_comm (natToF (5 * i)) 5, add_assoc]

/-- The field count might have wrapped. Its canonical representative is
a prefix of the witnessed rounds and indexes the very same final cells. -/
theorem Summed.fold {R : F → F → F → F → F → Prop} {n fs target new target' ch : F}
    (run : Summed m R n fs target new target' ch)
    (C : ℕ → F → F → List EF → F → F → Prop) (done : ∀ f v, C 0 f v [] f v)
    (more : ∀ {k f v g w r ys last u}, R f v g w r →
      C k g w ys last u → C (k + 1) f v (ef m r :: ys) last u) :
    C n.val fs target (efs m ch n.val) new target' := by
  suffices walk : ∀ (k : ℕ) (carry ch : F),
      (∀ j < k, RoundAt m R carry ch (natToF j)) →
      C k (cell m carry) (cell m (carry + 1)) (efs m ch k)
        (cell m (carry + 2 * natToF k)) (cell m (carry + 2 * natToF k + 1)) by
    obtain ⟨carry, count, hn, rfl, rfl, rfl, rfl, hr⟩ := run
    have hle : n.val ≤ count := by rw [hn]; exact Nat.mod_le _ _
    have hr' := walk n.val carry ch fun j hj => hr j (lt_of_lt_of_le hj hle)
    rwa [natToF_val_self] at hr'
  intro k carry ch h
  induction k generalizing carry ch with
  | zero =>
    rw [natToF_zero, mul_zero, add_zero]
    exact done _ _
  | succ k ih =>
    have h0 := h 0 (Nat.succ_pos _)
    simp only [RoundAt, natToF_zero, mul_zero, add_zero] at h0
    rw [efs_cons, natToF_add, show natToF 1 = 1 from rfl,
      show carry + 2 * (natToF k + 1) = carry + 2 + 2 * natToF k by ring]
    refine more h0 ?_
    rw [show carry + 3 = carry + 2 + 1 by rw [add_assoc]; rfl]
    refine ih (carry + 2) (ch + 5) ?_
    intro i hi
    have hr := h (i + 1) (by omega)
    rw [RoundAt, natToF_add, show natToF 1 = 1 from rfl,
      show carry + 2 * (natToF i + 1) = carry + 2 + 2 * natToF i by ring,
      show ch + 5 * (natToF i + 1) = ch + 5 + 5 * natToF i by ring] at hr
    exact hr

theorem Summed.replay {n fs target new target' ch : F}
    (h : Summed m (Round π m 2) n fs target new target' ch)
    (hs : e.2.toList = cells m fs 16)
    (hl : Logged π E (2 * n.val) e.2.toList (cells m (cell m (fs + 16)) (16 * n.val))) :
    Reduction.Rounds E e (ef m target) (efs m ch n.val) (ef m target') := by
  refine h.fold (fun k f v ys _ u => ∀ a : Edge, a.2.toList = cells m f 16 →
    Logged π E (2 * k) a.2.toList (cells m (cell m (f + 16)) (16 * k)) →
    Reduction.Rounds E a (ef m v) ys (ef m u)) ?_ ?_ e hs hl
  · exact fun _ _ _ _ _ => .done
  · exact fun hr tail _ hstate hlog => hr.cons hstate hlog tail

/-- The guest reads three coefficients and skips one padding cell in
each round. The point is already in challenge order. -/
def roundPairs (m : Memory) : F → List EF → List (List EF × EF)
  | _, [] => []
  | tp, y :: ys => (efs m tp 3, y) :: roundPairs m (tp + 16) ys

theorem roundPairs_point (m : Memory) (tp : F) (ys : List EF) :
    (roundPairs m tp ys).map Prod.snd = ys := by
  induction ys generalizing tp with
  | nil => rfl
  | cons y ys ih => rw [roundPairs, List.map_cons, ih]

theorem Summed.claim {n fs target new target' ch : F}
    (h : Summed m (Round π m 2) n fs target new target' ch) :
    sumcheckClaim (ef m target) (roundPairs m (cell m (fs + 16)) (efs m ch n.val)) =
      some (ef m target') := by
  refine h.fold (fun _ f v ys _ u =>
    sumcheckClaim (ef m v) (roundPairs m (cell m (f + 16)) ys) = some (ef m u)) ?_ ?_
  · exact fun _ _ => rfl
  · rintro _ f v g w r ys _ u ⟨_, ⟨rfl, _, hnext⟩, _, hsum, heval, hcopy⟩ tail
    rw [roundPairs, sumcheckClaim, ite_eq_left hsum, hcopy, ← heval]
    rw [hnext] at tail
    exact tail

private theorem flat_aligned (cs : List BClaim) :
    (cs.flatMap flatClaim).length = 8 * ((cs.flatMap flatClaim).length / 8) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, flatClaim_length (c := c) rfl]
    omega

/-- The seed and the loop use consecutive sponge states. The caller is
responsible for the two dot products and copying the output point. -/
theorem Summed.checked {key : Reduction.Key} (s : Reduction.Batch key.n)
    {n fs target new target' ch : F} {out : BClaim}
    (h : Summed m (Round π m 2) n fs target new target' ch) (hn : n.val = key.n)
    (seed : Logged π E ((s.claims.flatMap flatClaim).length / 8 + 1) (List.ofFn key.iv)
      (s.countBlock ++ s.claims.flatMap flatClaim))
    (hs : cells m fs 16 = absorb π ((s.claims.flatMap flatClaim).length / 8 + 1)
      (List.ofFn key.iv) (s.countBlock ++ s.claims.flatMap flatClaim))
    (hl : Logged π E (2 * key.n) (cells m fs 16) (cells m (cell m (fs + 16)) (16 * key.n)))
    (hi : ef m target = evalUnivariate s.values (ef m (fs + 8)))
    (hp : out.1 = efs m ch key.n)
    (ho : ef m target' = out.2 * claimsWeight (ef m (fs + 8)) s.points out.1) :
    key.Checked E s.claims out := by
  obtain ⟨a, ha, hstate⟩ := seed.seed (by simp) rfl (flat_aligned _)
  have he := hstate.trans hs.symm
  refine ⟨s, a, rfl, by simp [hp, efs], ha, ?_⟩
  have hr := h.replay he (by rw [he, hn]; exact hl)
  rw [hn, ← hp, hi, ho, ← challenge_of_state he] at hr
  exact hr

end ZkGuest
