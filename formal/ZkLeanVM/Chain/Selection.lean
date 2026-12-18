module

public import ZkLeanVM.Chain.Drift

@[expose] public section

/-!
# Recursion with chosen executions

A selected family may contain cycles. Ranking the *carried claims*
breaks them on a sound log. Only a missing child needs verifier evidence,
and only a disagreement needs hash evidence. This works for arbitrary
application rules, including those with no zero-child path.
-/

namespace ZkLeanVM.Chain.Protocol

open ZkStatement ZkStatement.Rpm ZkLeanVM.Fs

variable (D : Protocol) (C : Programs BClaim) (E : Edges) (U : Execution → Prop)

def Matched (a b : StepInfo BClaim) : Prop :=
  a = b ∨ ∃ t u d, InfoHash E t a d ∧ InfoHash E u b d

/-- Close only the chosen executions under true reader calls. A child
can be shared by callers. There is no height or acyclicity hypothesis. -/
structure Selection : Prop where
  read : ∀ {e p x c}, U e → (p = C.lift ∨ ∃ i, p = C.step i) →
    C.Verified e (C.capOf p) x c → C.TrueOf p c →
    (∃ e', U e' ∧ Execution.Valid Poseidon.permute p x e') ∨
      ((D.layer C p).Checked E p x ∧ ¬ ValidExecution Poseidon.permute p x)
  reduce : ∀ {e p cs out}, U e → C.Reduced e cs out →
    (p = C.lift ∨ p = C.pair ∨ ∃ i, p = C.step i) → C.TrueOf p out →
    ∃ k ∈ D.keys, k.table = p ∧ k.Checked E cs out
  step : ∀ {e e' a b}, U e → U e' → C.Reads e a → C.Reads e' b →
    C.hashStep a = C.hashStep b → Matched E a b
  leaf : ∀ {e e' a b}, U e → U e' → C.ReadsLeaf e a → C.ReadsLeaf e' b →
    C.hashLeaf a = C.hashLeaf b → Matched E a b

variable {D C E U} {e : Execution} {p : Program} {a b : StepInfo BClaim}
    (sel : D.Selection C E U) (safe : ¬ D.Breach E)

private theorem Matched.eq (h : Matched E a b) (ok : ¬ D.Breach E) : a = b := by
  rcases h with eq | ⟨_, _, _, ha, hb⟩
  · exact eq
  · exact Classical.byContradiction fun ne => ok (.collision ha hb ne)

include sel safe

private theorem Selection.next {x c} (he : U e) (hp : p = C.lift ∨ ∃ i, p = C.step i)
    (call : C.Verified e (C.capOf p) x c) (hc : C.TrueOf p c) :
    ∃ e', U e' ∧ Execution.Valid Poseidon.permute p x e' := by
  refine (sel.read he hp call hc).resolve_right fun h => safe (.reader ?_ h.1 h.2)
  unfold layer
  split
  · exact .inl rfl
  · exact .inr rfl

variable (spec : C.Spec) (table : C.TrueOf = trueOf)
    (width : ∀ i, (C.step i).bytecode.length = 2 ^ 21)

include table in
private theorem Selection.inputs {cs out} (he : U e) (call : C.Reduced e cs out)
    (hp : p = C.lift ∨ p = C.pair ∨ ∃ i, p = C.step i) (ht : C.TrueOf p out) :
    ∀ c ∈ cs, C.TrueOf p c := by
  obtain ⟨k, hk, rfl, log⟩ := sel.reduce he call hp ht
  rw [table] at ht ⊢
  exact Classical.byContradiction fun hw => safe (.reduction hk log ht hw)

include width table in
private theorem Selection.decreases {i cs out c} (he : U e) (call : C.Reduced e cs out)
    (ht : C.TrueOf (C.step i) out) (hc : c ∈ cs) :
    Reduction.rank E c < Reduction.rank E out := by
  obtain ⟨k, hk, _, check⟩ := sel.reduce he call (.inr (.inr ⟨i, rfl⟩)) ht
  have len : out.1.length = k.n := by obtain ⟨_, _, _, h, _⟩ := check; exact h
  rw [table] at ht
  have hn := Nat.pow_right_injective (by decide : 1 < 2) (ht.1.symm.trans (width i))
  have dep : D.Depends E out c := ⟨k, hk, len.symm.trans hn, _, check, hc⟩
  exact dep.decreases (Classical.byContradiction fun h => safe (.order h))

include width table spec

private theorem Selection.derive {i : Fin 2} {c : BClaim} (he : U e) (read : C.Reads e a)
    (cap : a.cap = C.capOf (C.step i)) (call : C.Verified e a.cap (C.hashStep a) c)
    (hc : C.TrueOf (C.step i) c) (ha : C.TrueOf (C.step i) a.claim) :
    Derivable (C.rule i) (C.maxChildren i) a.statement := by
  generalize hr : Reduction.rank E a.claim = n
  induction n using Nat.strong_induction_on generalizing e a c with
  | ind n ih =>
    obtain ⟨e', he', v⟩ := sel.next safe he (.inr ⟨i, rfl⟩) (cap ▸ call) hc
    obtain ⟨b, kids, hash, rb, size, calls, rule, red⟩ := spec.step i e' _ v
    obtain rfl : b = a := (sel.step he' he rb read hash).eq safe
    refine .step (by rw [List.length_map]; exact size) (fun s hs => ?_) rule
    obtain ⟨t, mem, rfl⟩ := List.mem_map.mp hs
    have reduction := red (List.ne_nil_of_mem mem)
    have truth := sel.inputs safe table he' reduction (.inr (.inr ⟨i, rfl⟩)) ha
    have first : t.1.claim ∈ kids.flatMap (fun u => [u.1.claim, u.2]) :=
      List.mem_flatMap.mpr ⟨t, mem, by simp⟩
    have lt := sel.decreases safe table width he' reduction ha first
    obtain ⟨eq, rt, child⟩ := calls t mem
    exact ih _ (lt.trans_eq hr) he' rt (eq.trans cap) (eq.symm ▸ child)
      (truth _ (List.mem_flatMap.mpr ⟨t, mem, by simp⟩)) (truth _ first) rfl

/-- Derivations for both programs with any application rules. All
claimed links are to the same terminal node and the same log. -/
theorem Selection.derived {st : List F} (he : U e) (node : NodeEvidence C e st) (i : Fin 2) :
    Derivable (C.rule i) (C.maxChildren i) st := by
  obtain ⟨l, c, targets, r₁, r₂⟩ := spec.node e st node.valid
  have hc := sel.inputs safe table he r₁ (.inl rfl) node.lift (c i) (by fin_cases i <;> simp)
  have ha := spec.half i _ (sel.inputs safe table he r₂ (.inr (.inl rfl)) node.pair
    (C.half i (l i).claim) (by fin_cases i <;> simp))
  obtain ⟨cap, stEq, read, call⟩ := targets i
  obtain ⟨l', hl, v⟩ := sel.next safe he (.inl rfl) call hc
  obtain ⟨a, child, c', hash, ra, rc, eq, stmt, verified, reduced⟩ := spec.lift l' _ v
  have same : a = l i := (sel.leaf hl he ra read hash).eq safe
  subst a
  have truth := sel.inputs safe table hl reduced (.inr (.inr ⟨i, rfl⟩)) ha
  have h := sel.derive safe spec table width hl rc (eq.trans cap) (eq.symm ▸ verified)
    (truth c' (by simp)) (truth _ (by simp))
  rwa [stmt, stEq] at h

end ZkLeanVM.Chain.Protocol
