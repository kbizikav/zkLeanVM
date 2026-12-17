module

public import ZkLeanVM.Chain.Reduction

@[expose] public section

/-!
# The reduction's transcript in the permutation log

The witness gives the absorbed chunks and the two permutation calls of
each quadratic round. Its challenges are read off those very calls.
The initial capacity is fixed for the family of sessions under study.
-/

namespace ZkLeanVM.Chain.Reduction

open ZkStatement ZkStatement.Rpm ZkStatement.Verifier ZkLeanVM.Fs

def challenge (e : Edge) : EF := efOf (rateH e.2)

def Absorbed (E : Edges) (e : Edge) (chunk : List F) (a : Edge) : Prop :=
  a ∈ E ∧ a.1.toList = capY e ++ chunk

/-- Three extension coefficients occupy two chunks, the last cell zero.
The point is stored in the order in which the challenges are drawn. -/
inductive Rounds (E : Edges) : Edge → EF → List EF → EF → Prop
  | done {e v} : Rounds E e v [] v
  | step {e a b x y block v point final} :
      Absorbed E e x a → Absorbed E a y b → x ++ y = block ++ [0] →
      (embedEF block).headD 0 + sum (embedEF block) = v →
      Rounds E b (evalUnivariate (embedEF block) (challenge b)) point final →
      Rounds E e v (challenge b :: point) final

/-- A key fixes the polynomial and the post-increment capacity at the
count block. The same polynomial may occur under several capacities. -/
structure Key where
  table : Program
  iv : Half
  n : ℕ

def Key.Checked (k : Key) (E : Edges) (cs : List BClaim) (out : BClaim) : Prop :=
  ∃ (s : Batch k.n) (e : Edge), s.claims = cs ∧ out.1.length = k.n ∧
    Fs.Chain E (List.ofFn k.iv) s.countBlock (s.chunks.reverse.map absStep) e ∧
    Rounds E e (evalUnivariate s.values (challenge e)) out.1
      (out.2 * claimsWeight (challenge e) s.points out.1)

def unitIv : Half := fun i => if i = 0 then 1 else 0

/-- Only rename capacities. This preserves both the observed chunks and
all the verifier's draws, even when some queries were inverse queries. -/
def rename (iv : Half) : Relabel :=
  splitEquiv.trans ((Equiv.prodCongr (Equiv.swap iv unitIv) (Equiv.refl _)).trans splitEquiv.symm)

private def edge (iv : Half) (e : Edge) : Edge := Prod.map (rename iv) (rename iv) e

variable {iv : Half} {E : Edges} {e a : Edge} {x : List F}

private theorem rename_input {c : Half} {z : PoseidonState} (iv : Half)
    (h : z.toList = List.ofFn c ++ x) :
    (rename iv z).toList = List.ofFn (Equiv.swap iv unitIv c) ++ x := by
  obtain ⟨hc, hr⟩ := halves_of_append h (by simp)
  rw [capOf_eq] at hc
  have he : capH z = c := List.ofFn_injective hc
  rw [← List.take_append_drop 8 (rename iv z).toList]
  change capOf (splitEquiv.symm (Equiv.swap iv unitIv (capH z), rateH z)) ++
    rateOf (splitEquiv.symm (Equiv.swap iv unitIv (capH z), rateH z)) = _
  rw [capOf_split, rateOf_split, ← he, ← hr, rateOf_eq]

private theorem Absorbed.rename (iv : Half) (h : Absorbed E e x a) :
    Absorbed (relabel (Reduction.rename iv) E) (edge iv e) x (edge iv a) := by
  refine ⟨List.mem_map_of_mem h.1, ?_⟩
  have hi := h.2
  rw [capY, capOf_eq] at hi
  rw [capY, show (edge iv e).2 = splitEquiv.symm (Equiv.swap iv unitIv (capH e.2), rateH e.2)
    from rfl, capOf_split]
  exact rename_input iv hi

private theorem rename_seed {l : List (List F)} {c : List F}
    (h : Fs.Chain E (List.ofFn iv) c (l.map absStep) e) :
    Fs.Chain (relabel (rename iv) E) (1 :: List.replicate 7 0) c (l.map absStep) (edge iv e) := by
  induction l generalizing e with
  | nil =>
    cases h with
    | first hm hi =>
      refine .first (List.mem_map_of_mem hm) ?_
      have hi' := rename_input iv hi
      rw [Equiv.swap_apply_left] at hi'
      exact hi'
  | cons x l ih =>
    cases h with
    | step h hm hi =>
      have ha : Absorbed E _ x e := ⟨hm, hi⟩
      exact .step (ih h) (ha.rename iv).1 (ha.rename iv).2

private theorem rename_challenge (iv : Half) (e : Edge) :
    challenge (edge iv e) = challenge e := by
  unfold challenge
  rw [show (edge iv e).2 = splitEquiv.symm (Equiv.swap iv unitIv (capH e.2), rateH e.2)
    from rfl, rateH_symm]

/-- Before the first coordinate of the output point is drawn, all input
claims and the first two coefficient chunks have been absorbed. -/
theorem Key.Checked.first {k : Key} {cs : List BClaim} {out : BClaim}
    (hc : k.Checked E cs out) (hn : 0 < k.n) :
    ∃ (b : Edge) (x y : List F) (nonce : Fin 7 → F),
      out.1.headD 0 = challenge b ∧
      Fs.Chain (relabel (rename k.iv) E) (1 :: List.replicate 7 0)
        (natToF cs.length :: List.ofFn nonce)
        (absStep y :: absStep x :: (chunks8 (cs.flatMap flatClaim)).reverse.map absStep) b := by
  obtain ⟨s, e, rfl, hl, hs, hr⟩ := hc
  generalize out.2 * claimsWeight (challenge e) s.points out.1 = final at hr
  generalize evalUnivariate s.values (challenge e) = init at hr
  generalize out.1 = point at hl hr ⊢
  cases hr with
  | done => simp at hl; omega
  | @step _ a b x y _ _ _ _ hx hy _ _ _ =>
    have h : Fs.Chain E (List.ofFn k.iv) s.countBlock
        ((y :: x :: s.chunks.reverse).map absStep) b :=
      .step (.step hs hx.1 hx.2) hy.1 hy.2
    exact ⟨_, x, y, s.nonce, (rename_challenge k.iv b).symm, rename_seed h⟩

private theorem Rounds.rename (iv : Half) {v point final} (h : Rounds E e v point final) :
    Rounds (relabel (Reduction.rename iv) E) (edge iv e) v point final := by
  induction h with
  | done => exact .done
  | step hx hy hb hv _ ih =>
    rw [← rename_challenge iv] at ih ⊢
    exact .step (hx.rename iv) (hy.rename iv) hb hv ih

variable {n : ℕ} {B : List EF} {s : Batch n}

/-- Between messages: the current draw has been read, and there is no
partially absorbed message. -/
private def Active (B : List EF) (s : Batch n) (E : Edges) (e : Edge) (p : VP Bool) : Prop :=
  ∃ st, Role (family B n) E e s st ∧ st.got = [] ∧
    ∃ h v, settle st.h st.p st.v = settle h p v

private theorem sampled {st : MState} {k : EF → VP Bool}
    (hr : Role (family B n) E e s (st.land (rateY e))) (hg : st.got = [])
    (hp : st.p = sampleEFP.bind k) : Active B s E e (k (challenge e)) := by
  refine ⟨_, hr, by rwa [land_got], look st.h (View.permuted (rateY e)),
    ⟨rateY e, true, false⟩, ?_⟩
  rw [land_h, land_p, land_v _ _ hg, hp, rateY, rateOf_eq]
  rfl

private theorem Absorbed.length (h : Absorbed E e x a) : x.length = 8 := by
  have := congrArg List.length h.2
  simp only [Vector.length_toList, List.length_append, capY, capOf_length] at this
  omega

private theorem Active.read {b : Edge} {y block : List F} {k : List F → VP Bool}
    {next : EF → VP Bool} (hr : Active B s E e (.read 15 k)) (hx : Absorbed E e x a)
    (hy : Absorbed E a y b) (hb : x ++ y = block ++ [0]) (hk : k block = sampleEFP.bind next) :
    Active B s E b (next (challenge b)) := by
  obtain ⟨st, hs, hg, h, v, hset⟩ := hr
  let st' : MState := ⟨st.dm, h, .read 15 k, v, x⟩
  have h₁ : Role (family B n) E a s (st'.land (rateY a)) := by
    refine .step hs hx.1 hx.2 ?_
    unfold advance
    rw [hset]
    simp only [settle, hg, List.nil_append, hx.length, show padded 15 = 16 from rfl,
      show 8 < 16 by decide, ↓reduceIte]
    rfl
  have hlen : block.length = 15 := by
    have := congrArg List.length hb
    simp only [List.length_append, hx.length, hy.length, List.length_cons, List.length_nil] at this
    omega
  let h' := h ++ [Ev.read block]
  let st'' : MState := ⟨(family B n).G s h' (k block), h', k block, v, []⟩
  apply sampled (st := st'') _ rfl hk
  refine .step h₁ hy.1 hy.2 ?_
  have hn : x ≠ [] := List.ne_nil_of_length_pos (by rw [hx.length]; decide)
  unfold advance
  rw [show st'.land (rateY a) = st' by simp [MState.land, st', hn]]
  simp only [st', settle, hb, List.length_append, hlen, List.length_cons, List.length_nil,
    show padded 15 = 16 from rfl, lt_self_iff_false, ↓reduceIte, List.drop_left' hlen,
    List.take_left' hlen]
  rfl

private def loop (is : List ℕ) (v : EF) (pre : List EF) (k : List EF × EF → VP Bool) : VP Bool :=
  (forIn is (v, pre) fun _ u => sumcheckStep 2 u).bind fun t => k (t.2, t.1)

private theorem loop_cons (i : ℕ) (is : List ℕ) (v : EF) (pre : List EF)
    (k : List EF × EF → VP Bool) :
    loop (i :: is) v pre k = .read 15 fun block =>
      if (embedEF block).headD 0 + sum (embedEF block) == v then
        sampleEFP.bind fun r => loop is (evalUnivariate (embedEF block) r) (pre ++ [r]) k
      else .fail := by
  rw [loop, List.forIn_cons, VP.bind_eq, VP.bind_assoc]
  unfold sumcheckStep nextEFsP readPaddedP
  simp only [VP.bind_eq, VP.pure_eq, VP.bind]
  congr 1
  funext block
  unfold requireP
  split
  · simp only [checkPowGrindingP, ↓reduceIte, VP.pure_eq, VP.bind, VP.bind_assoc]
    rfl
  · rfl

private theorem Rounds.finish {v point final} (h : Rounds E e v point final)
    {is : List ℕ} (hl : is.length = point.length) {pre : List EF} {k : List EF × EF → VP Bool}
    (hr : Active B s E e (loop is v pre k)) (hk : k (pre ++ point, final) = .ret true)
    (hw : Wrong B s) : Accepts (family B n) E := by
  induction h generalizing is pre with
  | done =>
    obtain rfl : is = [] := List.length_eq_zero_iff.mp hl
    rw [List.append_nil] at hk
    rw [loop, List.forIn_nil, VP.pure_eq, VP.bind, hk] at hr
    obtain ⟨st, hs, _, _, _, hh⟩ := hr
    exact ⟨_, _, _, hs, by rw [hh]; rfl, hw⟩
  | @step e a b _ _ _ _ _ _ hx hy hb hv _ ih =>
    cases is with
    | nil => simp at hl
    | cons i is =>
      rw [loop_cons] at hr
      refine ih (is := is) (pre := pre ++ [challenge b]) (by simpa using hl) ?_ ?_
      · exact hr.read hx hy hb (ite_eq_left (beq_iff_eq.mpr hv))
      · simpa [List.append_assoc] using hk

def Key.Good (k : Key) (E : Edges) : Prop :=
  Reliable (family (progTable k.table) k.n) (relabel (rename k.iv) E)

private theorem accepts {out : BClaim} (hl : out.1.length = n) (htrue : evalMultilinearByEvals B out.1 = out.2)
    (hs : Fs.Chain E (1 :: List.replicate 7 0) s.countBlock (s.chunks.reverse.map absStep) e)
    (hr : Rounds E e (evalUnivariate s.values (challenge e)) out.1
      (out.2 * claimsWeight (challenge e) s.points out.1))
    (hw : Wrong B s) : Accepts (family B n) E := by
  have h : Active B s E e
      ((verifySumcheckP (evalUnivariate s.values (challenge e)) n 2 0).bind fun t =>
        .ret (t.2 == claimsSummand (challenge e) s.points B t.1)) := by
    exact sampled (st := MState.init ((family B n).prog s))
      (k := fun a => (verifySumcheckP (evalUnivariate s.values a) n 2 0).bind fun t =>
        .ret (t.2 == claimsSummand a s.points B t.1)) (.seed hs) rfl rfl
  rw [verifySumcheckP_eq, VP.bind_eq, VP.bind_assoc] at h
  refine hr.finish (is := List.range' 0 n) (pre := [])
    (k := fun t => .ret (t.2 == claimsSummand (challenge e) s.points B t.1))
    (by simp [hl]) h ?_ hw
  simp [claimsSummand, htrue, mul_comm]

theorem Batch.true_of_values {s : Batch n} {P : Program} {out : BClaim}
    (hl : out.1.length = n) (ht : trueOf P out)
    (hval : s.values = s.points.map (evalMultilinearByEvals (progTable P))) :
    ∀ c ∈ s.claims, trueOf P c := by
  rw [Batch.values, Batch.points, List.map_map] at hval
  intro c h
  exact ⟨by rw [s.width c h, ← hl]; exact ht.1, (List.map_inj_left.mp hval c h).symm⟩

/-- No division hypothesis is needed. The checked equation is that the
output times the weight equals the last value, including at weight zero. -/
theorem Key.sound {k : Key} {cs : List BClaim} {out : BClaim} (hg : k.Good E)
    (hc : k.Checked E cs out) (ht : trueOf k.table out) : ∀ c ∈ cs, trueOf k.table c := by
  obtain ⟨s, e, rfl, hl, hs, hr⟩ := hc
  have hr' := hr.rename k.iv
  rw [← rename_challenge k.iv e] at hr'
  have hval : s.values = s.points.map (evalMultilinearByEvals (progTable k.table)) :=
    Classical.byContradiction fun hw => hg.2 (accepts hl ht.2 (rename_seed hs) hr' hw)
  exact s.true_of_values hl ht hval

end ZkLeanVM.Chain.Reduction
