module

public import LeanVM.Chain.Size
public import LeanVM.Fs.Seed

@[expose] public section

/-!
# Binding the records and the claims in a recursive proof

Claim encodings end in zero padding, so their injectivity is used only
at a fixed dimension. The public-input hash absorbs chunks in memory
order, unlike a Merkle leaf, which the verifier hashes from the right.
-/

namespace LeanVM.Chain

open LeanVMStatement LeanVMStatement.Rpm LeanVMStatement.Verifier LeanVM.Fs

theorem flatClaim_length {c : BClaim} {n : ℕ} (h : c.1.length = n) :
    (flatClaim c).length = 5 * (n + 1) + (8 - 5 * (n + 1) % 8) % 8 := by
  simp only [flatClaim, List.length_append, List.length_replicate, length_flatMap_toList,
    List.length_cons, List.length_nil, h]

theorem flatClaim_inj {a b : BClaim} (hlen : a.1.length = b.1.length)
    (h : flatClaim a = flatClaim b) : a = b := by
  unfold flatClaim at h
  have hlen' : (a.1 ++ [a.2]).length = (b.1 ++ [b.2]).length := by simp [hlen]
  have he := (List.append_inj h (by rw [length_flatMap_toList, length_flatMap_toList, hlen'])).1
  have hv := Terminal.flatMap_inj_on (n := 5) (f := EF.toList) (fun _ => rfl)
    hlen' (fun _ _ _ _ => Terminal.toList_inj) he
  obtain ⟨hp, hv⟩ := List.append_inj hv hlen
  exact Prod.ext hp (List.cons.inj hv).1

private theorem chunks_length {xs ys : List F} (h : xs.length = ys.length) :
    (chunks8 xs).length = (chunks8 ys).length := by
  induction hl : xs.length using Nat.strong_induction_on generalizing xs ys with
  | _ m ih =>
    rw [chunks8]
    conv => rhs; rw [chunks8]
    rw [h]
    split
    · simp only [List.isEmpty_iff, ← List.length_eq_zero_iff, h]
      split <;> rfl
    · rw [List.length_cons, List.length_cons, ih (ys := ys.drop rate) (xs.drop rate).length
        (by simp [rate] at *; omega) (by simp [h]) rfl]

/-- A fixed-width encoding is identified by the absorption steps after
its first block, even if other messages follow it. -/
theorem encoded_inj {l l' : List (List F)} {xs ys : List F} (hl : xs.length = ys.length)
    (h : l.map absStep ++ (chunks8 xs).reverse.map absStep =
      l'.map absStep ++ (chunks8 ys).reverse.map absStep) : xs = ys := by
  have hs := (List.append_inj' h (by simpa using chunks_length hl)).2
  have ha := congrArg List.flatten (List.reverse_injective
    (List.map_injective_iff.mpr absStep_injective hs))
  rwa [chunks8_flatten, chunks8_flatten] at ha

theorem info_encoded_inj {a b : StepInfo BClaim} (ha : a.claim.1.length = 21)
    (hb : b.claim.1.length = 21) (hc : a.cap.length = b.cap.length)
    (h : flatClaim a.claim ++ a.cap ++ a.statement = flatClaim b.claim ++ b.cap ++ b.statement) :
    a = b := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hclaim, ht⟩ := List.append_inj h (by rw [flatClaim_length ha, flatClaim_length hb])
  obtain ⟨hcap, hst⟩ := List.append_inj ht hc
  have heq := flatClaim_inj (ha.trans hb.symm) hclaim
  cases a; cases b; congr

/-- The node, lift and step programs hash 136 cells, including their eight-cell
header. The remaining 128 cells are the claim, capacity and statement. -/
def InfoHash (E : Edges) (header : List F) (a : StepInfo BClaim) (digest : List F) : Prop :=
  a.claim.1.length = 21 ∧ a.cap.length = 8 ∧ a.statement.length = 8 ∧
    ∃ e, Fs.Chain E [136, 0, 0, 0, 0, 0, 0, 0] header
      ((chunks8 (flatClaim a.claim ++ a.cap ++ a.statement)).reverse.map absStep) e ∧
      rateY e = digest

/-- Two records with the same digest in an accident-free log agree even
on their domain tags. No global injectivity of a compression is needed. -/
theorem InfoHash.inj {E : Edges} {tag tag' : List F} {a b : StepInfo BClaim} {d : List F}
    (hE : NoFail E) (ha : InfoHash E tag a d) (hb : InfoHash E tag' b d) :
    tag = tag' ∧ a = b := by
  obtain ⟨ha, hca, _, e, he, hd⟩ := ha
  obtain ⟨hb, hcb, _, e', he', hd'⟩ := hb
  have hiv : IVform [136, 0, 0, 0, 0, 0, 0, 0] := ⟨_, rfl⟩
  obtain rfl : e = e' := sel_inj hE hiv hiv he he' (s₁ := .rateY) (s₂ := .rateY)
    (hd.trans hd'.symm)
  obtain ⟨_, htag, hs⟩ := chain_det_shape hE hiv hiv he he' (shape_abs _ _)
  have h := congrArg List.flatten (List.reverse_injective
    (List.map_injective_iff.mpr absStep_injective hs))
  rw [chunks8_flatten, chunks8_flatten] at h
  exact ⟨htag, info_encoded_inj ha hb (hca.trans hcb.symm) h⟩

end LeanVM.Chain
